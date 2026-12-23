import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2: hypothesis H2 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3
-- Credit: @Cameron-Lyons
-- H2 := let closes := fun (slots : List (ℕ × ℕ × Bool)) (next upper remaining bound : ℕ) =>     ∀ xs ys : List (ℕ × ℕ),       (upper = 0 ∨ ∀ x ∈ ys.head?, x.1 < upper) →       List.Forall₂ (fun s x =>         x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧       (ys.foldr (fun x rest cutoff =>         cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))         (fun _ : ℕ => True) next) ∧ ys.length = remaining →       ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →       let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod       n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False   closes [(3, 1, true), (5, 1, true), (7, 1, true), (11, 1, true)] 13 0 4 (10 ^ 21)

/-
Write n = 1155 p^a q^b r^c s^d, and represent the excess σ(n)−2n.
The prime p exceeds 384 by deficiency of the proper divisor 1155p.
For p < 1151 one prime gives an interval of subset sums beginning at 3.
Otherwise the abundancy bounds q and r. Two primes give an interval
beginning at 7000 and permit downward rounding with error at most 7.
The size limit allows at most one extra prime factor in this range.
For a gap after adjoining r, a gcd or a linear test rules out the last power.
See Fang, arXiv:2207.12906, Theorem 1.1 and Proposition 3.1, and
doi:10.5281/zenodo.24701743 on the initial interval for 1155.
-/
namespace Four1155
open Finset ArithmeticFunction

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6875b3e9280fde2362b0c43f52dd52f160fd7b21/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H2.R3.H2.R1.H2.R1.H2.R1.H2.R1.H4.lean#L16-L17 (via LTS Wiki)
def Covered (D : Finset ℕ) (a b : ℕ) : Prop :=
  ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ D, ∑ d ∈ t, d = x

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6875b3e9280fde2362b0c43f52dd52f160fd7b21/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H2.R3.H2.R1.H2.R1.H2.R1.H2.R1.H4.lean#L34-L34 (via LTS Wiki)
def bitsStep (bits value : ℕ) : ℕ := bits ||| (bits <<< value)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6875b3e9280fde2362b0c43f52dd52f160fd7b21/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H2.R3.H2.R1.H2.R1.H2.R1.H2.R1.H4.lean#L36-L38 (via LTS Wiki)
def subsetBits : List ℕ → ℕ
  | [] => 1
  | w :: ws => bitsStep (subsetBits ws) w

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6875b3e9280fde2362b0c43f52dd52f160fd7b21/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H2.R3.H2.R1.H2.R1.H2.R1.H2.R1.H4.lean#L40-L63 (via LTS Wiki)
lemma testBit_subsetBits {ds : List ℕ} (hnodup : ds.Nodup) {x : ℕ}
    (h : (subsetBits ds).testBit x = true) :
    ∃ t ⊆ ds.toFinset, ∑ d ∈ t, d = x := by
  induction ds generalizing x with
  | nil =>
    have hx : x = 0 := by
      cases x with
      | zero => rfl
      | succ x =>
        change (1 : ℕ).testBit (x + 1) = true at h
        simp [Nat.testBit_succ] at h
    exact ⟨∅, by simp, by simp [hx]⟩
  | cons w ws ih =>
    obtain ⟨hnmem, hnd⟩ := List.nodup_cons.mp hnodup
    simp only [subsetBits, bitsStep, Nat.testBit_or, Nat.testBit_shiftLeft,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with hl | ⟨hlo, hr⟩
    · obtain ⟨t, ht, hs⟩ := ih hnd hl
      exact ⟨t, ht.trans (by simp), hs⟩
    · obtain ⟨t, ht, hs⟩ := ih hnd hr
      have hnot : w ∉ t := fun hmem => hnmem (List.mem_toFinset.mp (ht hmem))
      refine ⟨insert w t, by simpa using Finset.insert_subset_insert w ht, ?_⟩
      rw [Finset.sum_insert hnot, hs]
      omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6875b3e9280fde2362b0c43f52dd52f160fd7b21/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H2.R3.H2.R1.H2.R1.H2.R1.H2.R1.H4.lean#L65-L67 (via LTS Wiki)
def bitIntervalOk (ds : List ℕ) (a b : ℕ) : Bool :=
  let mask := (1 <<< (b + 1 - a)) - 1
  decide (((subsetBits ds >>> a) &&& mask) = mask)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6875b3e9280fde2362b0c43f52dd52f160fd7b21/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H2.R3.H2.R1.H2.R1.H2.R1.H2.R1.H4.lean#L69-L79 (via LTS Wiki)
lemma cover_of_bitIntervalOk {ds : List ℕ} {a b : ℕ}
    (hnodup : ds.Nodup) (h : bitIntervalOk ds a b = true) :
    Covered ds.toFinset a b := by
  intro x hlo hhi
  simp only [bitIntervalOk, decide_eq_true_eq] at h
  have hb := congrArg (fun k : ℕ => k.testBit (x - a)) h
  have hj : x - a < b + 1 - a := by omega
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one,
    decide_eq_true hj, Bool.and_true] at hb
  rw [show a + (x - a) = x by omega] at hb
  exact testBit_subsetBits hnodup hb

lemma prime_divisor_sum {p : ℕ} (hp : p.Prime) : sigma 1 p = p+1 := by
  simpa [sum_range_succ, add_comm] using sigma_one_apply_prime_pow (i := 1) hp

lemma omit_excess {n d E : ℕ} (hn : 0 < n) (hd : d ∣ n) (hl : E < n)
    (hx : E + 2*n = sigma 1 n) (hs : ∃ s ⊆ d.divisors, ∑ i ∈ s, i = E) :
    n.Pseudoperfect := by
  obtain ⟨s, hsub, hsum⟩ := hs
  have h : s ⊆ n.properDivisors := by
    intro i hi
    have hle : i ≤ ∑ j ∈ s, j := single_le_sum (fun j _ => Nat.zero_le j) hi
    exact Nat.mem_properDivisors.mpr ⟨(Nat.mem_divisors.mp (hsub hi)).1.trans hd,
      hle.trans_lt (hsum ▸ hl)⟩
  refine ⟨hn, n.properDivisors \ s, sdiff_subset, ?_⟩
  have htotal := sum_sdiff (f := fun i : ℕ => i) h
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at hx
  omega

def early : List ℕ := [
  1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237,
  1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327,
  1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453,
  1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553,
  1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637,
  1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 14000 in
lemma early_mem {p : ℕ} (hp : p.Prime) (lo : 1151 ≤ p) (hi : p < 1740) :
    p ∈ early := by
  have sieve : (List.range' 1151 589).filter
      (fun x => decide (x.Coprime (Nat.factorial 50))) = early := by decide +kernel
  rw [← sieve, List.mem_filter, List.mem_range'_1, decide_eq_true_eq]
  refine ⟨⟨lo, hi⟩, ?_⟩
  rw [hp.coprime_iff_not_dvd, hp.dvd_factorial]
  omega

def middle : List ℕ := [
  1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237,
  1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327,
  1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453,
  1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553,
  1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637,
  1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753,
  1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873,
  1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993,
  1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087,
  2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207,
  2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309,
  2311]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 14000 in
lemma middle_mem {p : ℕ} (hp : p.Prime) (lo : 1151 ≤ p) (hi : p < 2320) :
    p ∈ middle := by
  have sieve : (List.range' 1151 1169).filter
      (fun x => decide (x.Coprime (Nat.factorial 50))) = middle := by decide +kernel
  rw [← sieve, List.mem_filter, List.mem_range'_1, decide_eq_true_eq]
  refine ⟨⟨lo, hi⟩, ?_⟩
  rw [hp.coprime_iff_not_dvd, hp.dvd_factorial]
  omega

def base : List ℕ := [1,3,5,7,11,15,21,33,35,55,77,105,165,231,385,1155]

def start (p q : ℕ) : List ℕ := [p,3*p,5*p,7*p,q,3*q,5*q,7*q] ++ base

def more (p q : ℕ) : List ℕ := [
    p*q,1155*q,1155*p,385*q,385*p,231*q,231*p,165*q,165*p,
    105*q,105*p,77*q,77*p,55*q,55*p,35*q,35*p,33*q,33*p,
    21*q,21*p,15*q,15*p,11*q,11*p]

def seed (p q : ℕ) : List ℕ := more p q ++ start p q

/-- Once a short interval is certified, add unused divisors so long as
the original interval and its translate overlap or are adjacent. -/
def stretch (L u : ℕ) : List ℕ → ℕ
  | [] => u
  | x :: xs =>
    let v := stretch L u xs
    if L+x ≤ v+1 then v+x else v

lemma stretch_cover {ds : List ℕ} {L u : ℕ} (xs : List ℕ)
    (nd : (xs ++ ds).Nodup) (h : bitIntervalOk ds L u = true) :
    Covered (xs ++ ds).toFinset L (stretch L u xs) := by
  induction xs with
  | nil => exact cover_of_bitIntervalOk nd h
  | cons x xs ih =>
    obtain ⟨hn, ht⟩ := List.nodup_cons.mp nd
    have cov := ih ht
    intro n low hi
    have sub : (xs ++ ds).toFinset ⊆ (x :: xs ++ ds).toFinset := by simp
    by_cases small : n ≤ stretch L u xs
    · obtain ⟨t, hsub, he⟩ := cov n low small
      exact ⟨t, hsub.trans sub, he⟩
    rw [stretch] at hi
    split at hi <;> rename_i step
    · obtain ⟨t, hsub, he⟩ := cov (n-x) (by omega) (by omega)
      have fresh : x ∉ t := fun hm => hn (List.mem_toFinset.mp (hsub hm))
      refine ⟨insert x t, by simpa using Finset.insert_subset_insert x hsub, ?_⟩
      rw [sum_insert fresh, he]
      omega
    · omega

def spread (n : ℕ) : ℕ := bitsStep (bitsStep (bitsStep n 1) 2) 4

def gate2 (p q : ℕ) : Prop := 2310*(p-1)*(q-1)^3 < 2304*p*q^3
instance (p q : ℕ) : Decidable (gate2 p q) := by unfold gate2; infer_instance

def gate3 (p q r : ℕ) : Prop := 2310*(p-1)*(q-1)*(r-1)^2 < 2304*p*q*r^2
instance (p q r : ℕ) : Decidable (gate3 p q r) := by unfold gate3; infer_instance

def top (p q : ℕ) := 2304+16*(p+q)-7000

def pairTest (p q : ℕ) : Prop :=
  bitIntervalOk (start p q) 7000 (top p q) = true ∧
  (spread (subsetBits (start p q)) &&& (2^7000-1)) = 2^7000-1

instance (p q : ℕ) : Decidable (pairTest p q) := by unfold pairTest; infer_instance

def rest (p : ℕ) := [1155,385,231,165,105,77,55,35,33,21,15,11,7,5,3].map (·*p)
def singleSeed (p : ℕ) := rest p ++ (p :: base)

def singleTest (p : ℕ) : Prop :=
  (singleSeed p).Nodup ∧ (∀ d ∈ singleSeed p, d ∣ 1155*p) ∧
    bitIntervalOk (p :: base) 3 (2301+p) = true ∧
    1100*p ≤ stretch 3 (2301+p) (rest p)

instance (p : ℕ) : Decidable (singleTest p) := by unfold singleTest; infer_instance

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 14000 in
lemma single_check {p : ℕ} (hp : p.Prime) (lo : 385 ≤ p) (hi : p < 1151) :
    singleTest p := by
  have check : ∀ i : Fin 766, (385+i.val).Coprime (Nat.factorial 34) →
      singleTest (385+i.val) := by decide +kernel
  have h := check ⟨p-385, by omega⟩
  simp only [Nat.add_sub_of_le lo] at h
  apply h
  rw [hp.coprime_iff_not_dvd, hp.dvd_factorial]
  omega

/-- An odd product prime to 3 gives E ≡ 6 modulo 12 and 9 ∤ E. -/
def lowMask : ℕ := 0x40040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040040000040

lemma mask_hit {E : ℕ} (e : E%12 = 6) (nd : ¬ 9 ∣ E) (low : E < 7000) :
    lowMask.testBit E = true := by
  have h : ∀ i : Fin 583, ¬ 9 ∣ (6+12*i.val) →
      lowMask.testBit (6+12*i.val) = true := by decide +kernel
  have t := h ⟨E/12, by omega⟩
  change (¬ 9 ∣ (6+12*(E/12))) → lowMask.testBit (6+12*(E/12)) = true at t
  rw [show 6+12*(E/12) = E by omega] at t
  exact t nd

/-- Check the set bits, clearing one at a time. The final test requires
the mask to be empty, so we need no a priori bound on its population. -/
def scan (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, m => m == 0
  | n+1, m => m == 0 || (f m.log2 && scan f n (m ^^^ 2^m.log2))

lemma scan_sound {f : ℕ → Bool} {n m E : ℕ} (check : scan f n m = true)
    (bit : m.testBit E = true) : f E = true := by
  induction n generalizing m with
  | zero =>
    simp only [scan, beq_iff_eq] at check
    simp [check] at bit
  | succ n ih =>
    simp only [scan, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at check
    rcases check with h | ⟨ok, rest⟩
    · simp [h] at bit
    by_cases h : m.log2 = E
    · exact h ▸ ok
    apply ih rest
    simp [Nat.testBit_xor, Nat.testBit_two_pow_of_ne h, bit]

def linear (A B E : ℕ) : Prop := B < A ∧ ¬ (A-B) ∣ (B-E)
instance (A B E : ℕ) : Decidable (linear A B E) := by unfold linear; infer_instance

def lastTest (p q r E : ℕ) : Prop :=
  ¬ Nat.gcd (2310*p*q*r) (2304*(p+1)*(q+1)*(r+1)) ∣ E ∧
  linear (2310*p^2*q*r) (2304*(p^2+p+1)*(q+1)*(r+1)) E ∧
  linear (2310*p*q^2*r) (2304*(p+1)*(q^2+q+1)*(r+1)) E ∧
  linear (2310*p*q*r^2) (2304*(p+1)*(q+1)*(r^2+r+1)) E

instance (p q r E : ℕ) : Decidable (lastTest p q r E) := by unfold lastTest; infer_instance

def shortTest (p q E : ℕ) : Bool :=
  middle.all fun r => decide (r ≤ q) || decide (¬ gate3 p q r) ||
    (subsetBits (r :: start p q)).testBit E || decide (lastTest p q r E)

def missing (ds : List ℕ) := lowMask ^^^ (subsetBits ds &&& lowMask)

def tests (p q : ℕ) : Prop :=
  pairTest p q ∧ scan (shortTest p q) 6 (missing (start p q)) = true

instance (p q : ℕ) : Decidable (tests p q) := by unfold tests; infer_instance

def row (p : ℕ) : Bool :=
  early.all fun q => decide (q ≤ p) || decide (¬ gate2 p q) || decide (tests p q)

lemma pass {p q : ℕ} (ok : row p = true) (mq : q ∈ early)
    (pq : p < q) (g : gate2 p q) : tests p q := by
  have h := List.all_eq_true.mp ok q mq
  simpa only [Bool.or_eq_true, decide_eq_true_eq, not_le.mpr pq, not_not.mpr g,
    false_or] using h

-- Use separate kernel checks for disjoint blocks of rows.
set_option maxRecDepth 20000 in
set_option maxHeartbeats 380000000 in
lemma rows_checked : ∀ p ∈ early, row p = true := by
  rw [show early = [1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201] ++
      ([1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259] ++
      ([1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303] ++
      ([1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381] ++
      ([1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447] ++
      ([1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489] ++
      ([1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553] ++
      ([1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607] ++
      ([1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663] ++
      ([1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723] ++
      ([1733])))))))))) by rfl]
  simp only [List.forall_mem_append]
  repeat' apply And.intro
  all_goals decide +kernel

/-- Index divisors by a divisor of 1155 and a scale chosen from 1,p,q,pq. -/
def codes : List (ℕ × ℕ) := [
  (1,3), (1155,2), (1155,1), (385,2), (385,1), (231,2), (231,1), (165,2),
  (165,1), (105,2), (105,1), (77,2), (77,1), (55,2), (55,1), (35,2),
  (35,1), (33,2), (33,1), (21,2), (21,1), (15,2), (15,1), (11,2),
  (11,1), (1,1), (3,1), (5,1), (7,1), (1,2), (3,2), (5,2),
  (7,2), (1,0), (3,0), (5,0), (7,0), (11,0), (15,0), (21,0),
  (33,0), (35,0), (55,0), (77,0), (105,0), (165,0), (231,0), (385,0),
  (1155,0)]

def scale (p q : ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => p
  | 2 => q
  | _ => p*q

def decode (p q : ℕ) (x : ℕ × ℕ) := x.1 * scale p q x.2

lemma decode_seed (p q : ℕ) : seed p q = codes.map (decode p q) := by
  simp only [seed, more, start, base, codes, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append, decode, scale, mul_one, one_mul, mul_comm]

lemma nd_seed {p q : ℕ} (hp : 1 < p) (pq : p < q)
    (cp : p.Coprime 1155) (cq : q.Coprime 1155) : (seed p q).Nodup := by
  rw [decode_seed]
  have nd : codes.Nodup := by decide +kernel
  have test : ∀ x ∈ codes, x.1 ∣ 1155 ∧ x.2 ≤ 3 := by decide +kernel
  have pq' : q < p*q := by simpa using Nat.mul_lt_mul_of_pos_right hp (by omega : 0 < q)
  have sp : ∀ i ≤ 3, 0 < scale p q i ∧ (scale p q i).Coprime 1155 := by
    intro i hi
    interval_cases i
    · exact ⟨by change 0 < 1; decide, by change Nat.Coprime 1 1155; decide⟩
    · exact ⟨by change 0 < p; omega, cp⟩
    · exact ⟨by change 0 < q; omega, cq⟩
    · exact ⟨by change 0 < p*q; omega, cp.mul_left cq⟩
  apply nd.map_on
  rintro ⟨u,i⟩ hu ⟨v,j⟩ hv h
  obtain ⟨du, hi⟩ : u ∣ 1155 ∧ i ≤ 3 := test _ hu
  obtain ⟨dv, hj⟩ : v ∣ 1155 ∧ j ≤ 3 := test _ hv
  change u*scale p q i = v*scale p q j at h
  have he : scale p q i = scale p q j := by
    apply Nat.dvd_antisymm
    · apply ((sp i hi).2.of_dvd_right dv).dvd_mul_left.mp
      rw [← h]
      exact dvd_mul_left _ _
    · apply ((sp j hj).2.of_dvd_right du).dvd_mul_left.mp
      rw [h]
      exact dvd_mul_left _ _
  have e : i = j := by
    clear h
    interval_cases i <;> interval_cases j <;> simp only [scale] at he <;> omega
  subst j
  rw [Nat.eq_of_mul_eq_mul_right (sp i hi).1 h]

lemma seed_dvd (p q : ℕ) : ∀ x ∈ seed p q, x ∣ 1155*p*q := by
  have test : ∀ x ∈ codes, x.1 ∣ 1155 ∧ x.2 ≤ 3 := by decide +kernel
  rw [decode_seed, mul_assoc]
  intro x hx
  obtain ⟨⟨u,i⟩, hi, rfl⟩ := List.mem_map.mp hx
  obtain ⟨du, hi⟩ : u ∣ 1155 ∧ i ≤ 3 := test _ hi
  change u*scale p q i ∣ 1155*(p*q)
  apply Nat.mul_dvd_mul du
  interval_cases i
  · exact one_dvd _
  · exact dvd_mul_right _ _
  · exact dvd_mul_left _ _
  · exact dvd_refl _

lemma back {b j x : ℕ} (h : (bitsStep b j).testBit x = true) :
    ∃ y, y ≤ x ∧ x ≤ y+j ∧ b.testBit y = true := by
  simp only [bitsStep, Nat.testBit_or, Nat.testBit_shiftLeft,
    Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h|⟨lo,h⟩
  · exact ⟨x, le_rfl, by omega, h⟩
  · exact ⟨x-j, by omega, by omega, h⟩

lemma sub_seed {m : ℕ} {ds : List ℕ} (pm : 0 < m) (hd : ∀ x ∈ ds, x ∣ m) :
    ds.toFinset ⊆ m.divisors := by
  intro x hx
  exact Nat.mem_divisors.mpr ⟨hd _ (List.mem_toFinset.mp hx), pm.ne'⟩

structure Good (p q : ℕ) : Prop where
  nd : (seed p q).Nodup
  test : pairTest p q

lemma starter {p q : ℕ} (h : Good p q) :
    (start p q).Nodup ∧ ∀ x ∈ start p q, x ∣ 1155*p*q :=
  ⟨(List.nodup_append.mp h.nd).2.1, fun x hx => seed_dvd p q x (List.mem_append_right _ hx)⟩

/-- When the current interval and its translate overlap or are adjacent,
we can increase the bound by the translating weight. -/
lemma grow {L u v x : ℕ} {xs : List ℕ} (h : v ≤ stretch L u xs)
    (ok : L+x ≤ v+1) : v+x ≤ stretch L u (x::xs) := by
  rw [stretch, if_pos (show L+x ≤ stretch L u xs+1 by omega)]
  omega

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
lemma triple_width {p q : ℕ} (lo : 1151 ≤ p) (pq : p < q) (pc : p < 1930)
    (qc : q < 2310) : 3*p*q ≤ stretch 7000 (top p q) (more p q) := by
  have b₁ : p*q ≤ 2309*p := by
    rw [mul_comm p q]
    exact Nat.mul_le_mul_right p (by omega)
  have b₂ : p*q ≤ 1929*q := Nat.mul_le_mul_right q (by omega)
  have h : 7000+20*p ≤ stretch 7000 (top p q) [] := by
    exact Nat.le_sub_of_add_le (by omega)
  have h := grow (x := 11*p) h (by omega)
  have h := grow (x := 11*q) h (by omega)
  have h := grow (x := 15*p) h (by omega)
  have h := grow (x := 15*q) h (by omega)
  have h := grow (x := 21*p) h (by omega)
  have h := grow (x := 21*q) h (by omega)
  have h := grow (x := 33*p) h (by omega)
  have h := grow (x := 33*q) h (by omega)
  have h := grow (x := 35*p) h (by omega)
  have h := grow (x := 35*q) h (by omega)
  have h := grow (x := 55*p) h (by omega)
  have h := grow (x := 55*q) h (by omega)
  have h := grow (x := 77*p) h (by omega)
  have h := grow (x := 77*q) h (by omega)
  have h := grow (x := 105*p) h (by omega)
  have h := grow (x := 105*q) h (by omega)
  have h := grow (x := 165*p) h (by omega)
  have h := grow (x := 165*q) h (by omega)
  have h := grow (x := 231*p) h (by omega)
  have h := grow (x := 231*q) h (by omega)
  have h := grow (x := 385*p) h (by omega)
  have h := grow (x := 385*q) h (by omega)
  have h := grow (x := 1155*p) h (by omega)
  have h := grow (x := 1155*q) h (by omega)
  have h := grow (x := p*q) h (by omega)
  apply le_trans _ h
  rw [mul_assoc]
  omega

lemma seed_cover {p q : ℕ} (h : Good p q) (hp : 0 < p) (hq : 0 < q)
    (lo : 1151 ≤ p) (pq : p < q) (pc : p < 1930) (qc : q < 2310) :
    Covered (1155*p*q).divisors 7000 (3*p*q) := by
  intro x hl hu
  obtain ⟨t, ht, he⟩ := stretch_cover (more p q) (ds := start p q) (L := 7000) (u := top p q) h.nd h.test.1
    x hl (hu.trans (triple_width lo pq pc qc))
  exact ⟨t, ht.trans (sub_seed (by positivity) (seed_dvd p q)), he⟩

lemma nearby {p q m x : ℕ} (h : Good p q) (pm : 0 < m)
    (hd : 1155*p*q ∣ m) (low : x < 7000) :
    ∃ t ⊆ m.divisors, (∑ d ∈ t, d) ≤ x ∧ x ≤ (∑ d ∈ t, d)+7 := by
  have hb := congrArg (fun n : ℕ => n.testBit x) h.test.2
  simp only [Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true low, Bool.and_true] at hb
  obtain ⟨a, ax, xa, ba⟩ := back hb
  obtain ⟨b, ab, bb, bc⟩ := back ba
  obtain ⟨c, cc, cb, bit⟩ := back bc
  obtain ⟨t, ht, he⟩ := testBit_subsetBits (starter h).1 bit
  refine ⟨t, ht.trans (sub_seed pm fun i hi => ((starter h).2 i hi).trans hd), ?_, ?_⟩ <;> omega

/-- Downward rounding by at most k on every multiple of D. -/
def Near (D L k : ℕ) : Prop :=
  ∀ {m x : ℕ}, 0 < m → D ∣ m → x < L →
    ∃ t ⊆ m.divisors, (∑ d ∈ t, d) ≤ x ∧ x ≤ (∑ d ∈ t, d)+k

lemma tiny : Near 1 3 2 := by
  intro m x _ _ hx
  refine ⟨∅, empty_subset _, ?_, ?_⟩ <;> simp
  omega

lemma near_pair {p q : ℕ} (good : Good p q) : Near (1155*p*q) 7000 7 :=
  fun pm hd low => nearby good pm hd low

/-- Choose a quotient using the lower layers and round down.
The remainder can then be represented using divisors prime to q. -/
lemma cover_pow {D L k m q U : ℕ} (good : Near D L k) (hm : 0 < m) (hd : D ∣ m) (hq : q.Prime)
    (hc : q.Coprime m) (hw : (k+1)*q+L ≤ U) (h : Covered m.divisors L U) (e : ℕ) :
    Covered (m*q^e).divisors L (U*q^e) := by
  rw [add_mul, one_mul, mul_comm k q] at hw
  induction e with
  | zero => simpa using h
  | succ e ih =>
    rw [pow_succ, ← mul_assoc, ← mul_assoc]
    intro x hl hu
    have pos := hq.pos
    have pm := Nat.mul_pos hm (pow_pos pos e)
    have above := Nat.mul_pos pm pos
    have sub := Nat.divisors_subset_of_dvd above.ne'
      ((dvd_mul_right m (q^e)).trans (dvd_mul_right _ q))
    let b := (x-L) / q
    have up : b ≤ U*q^e := (Nat.div_le_iff_le_mul pos).mpr (by omega)
    obtain ⟨t, ht, tl, tu⟩ :
        ∃ t ⊆ (m*q^e).divisors, (∑ i ∈ t, i) ≤ b ∧ b ≤ (∑ i ∈ t, i)+k := by
      by_cases low : b < L
      · exact good pm (hd.trans (dvd_mul_right m (q^e))) low
      obtain ⟨t, ht, he⟩ := ih b (by omega) up
      exact ⟨t, ht, he.le, by omega⟩
    let a := x-q*(∑ i ∈ t, i)
    have bounds : L ≤ a ∧ a ≤ U ∧ a+q*(∑ i ∈ t, i) = x := by
      have l := Nat.mul_le_mul_left q tl
      have u := Nat.mul_le_mul_left q tu
      rw [mul_add] at u
      have decomp : (x-L)%q + q*b = x-L := Nat.mod_add_div (x-L) q
      have rem := Nat.mod_lt (x-L) pos
      dsimp only [a]
      omega
    obtain ⟨s, hs, se⟩ := h a bounds.1 bounds.2.1
    have disj : Disjoint s (t.image (q*·)) := by
      rw [disjoint_left]
      intro d hd hmem
      obtain ⟨i, _, rfl⟩ := mem_image.mp hmem
      exact hq.coprime_iff_not_dvd.mp hc ((dvd_mul_right q i).trans (Nat.mem_divisors.mp (hs hd)).1)
    refine ⟨s ∪ t.image (q*·), union_subset (hs.trans sub) ?_, ?_⟩
    · intro d hd
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hd
      rw [Nat.mem_divisors, mul_comm q]
      exact ⟨Nat.mul_dvd_mul_right (Nat.mem_divisors.mp (ht hi)).1 q, above.ne'⟩
    · rw [sum_union disj, sum_image (mul_right_injective₀ pos.ne').injOn, se, ← mul_sum]
      exact bounds.2.2

lemma first_cover {p : ℕ} (hp : p.Prime) (lo : 385 ≤ p) (hi : p < 1151) :
    Covered (1155*p).divisors 3 (1100*p) := by
  have test := single_check hp lo hi
  intro x xl xu
  obtain ⟨t, ht, he⟩ := stretch_cover (rest p) (ds := p :: base) (L := 3) (u := 2301+p)
    test.1 test.2.2.1 x xl (xu.trans test.2.2.2)
  exact ⟨t, ht.trans (sub_seed (Nat.mul_pos (by decide) hp.pos) test.2.1), he⟩

lemma widen {m n L U : ℕ} (pn : 0 < n) (dv : m ∣ n) (h : Covered m.divisors L U) :
    Covered n.divisors L U := by
  intro x lo hi
  obtain ⟨v,hv,ev⟩ := h x lo hi
  exact ⟨v, hv.trans (Nat.divisors_subset_of_dvd pn.ne' dv), ev⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3360c7e7a65e92b92666c4a756f54eaea3e24d8e/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H2.R1.H2.R2.H4.R1.H2.R1.H1.lean#L569-L579 (via LTS Wiki)
lemma base_sigma : ArithmeticFunction.sigma 1 1155 = 2304 := by
  have h1 : (1155 : ℕ) = 3 * 5 * 7 * 11 := by norm_num
  rw [h1,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide),
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide),
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide),
    show ArithmeticFunction.sigma 1 3 = 4 by decide,
    show ArithmeticFunction.sigma 1 5 = 6 by decide,
    show ArithmeticFunction.sigma 1 7 = 8 by decide,
    show ArithmeticFunction.sigma 1 11 = 12 by decide]
  rfl

lemma base_coprime {p : ℕ} (hp : p.Prime) (lo : 13 ≤ p) : p.Coprime 1155 := by
  have small : ∀ x : ℕ, 0 < x → x ≤ 11 → p.Coprime x := by
    intro x pos h
    exact hp.coprime_iff_not_dvd.mpr fun dv => by have := Nat.le_of_dvd pos dv; omega
  rw [show (1155:ℕ) = 3*5*7*11 by decide]
  exact (((small 3 (by decide) (by decide)).mul_right (small 5 (by decide) (by decide))).mul_right
    (small 7 (by decide) (by decide))).mul_right (small 11 (by decide) (by decide))

structure Sep (p q r s : ℕ) : Prop where
  cp : p.Coprime 1155
  cq : q.Coprime 1155
  cr : r.Coprime 1155
  cs : s.Coprime 1155
  pq : p.Coprime q
  pr : p.Coprime r
  ps : p.Coprime s
  qr : q.Coprime r
  qs : q.Coprime s
  rs : r.Coprime s

lemma sep {p q r s : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (lo : 13 ≤ p) (pq : p < q) (qr : q < r) (rs : r < s) : Sep p q r s :=
  ⟨base_coprime hp lo, base_coprime hq (by omega), base_coprime hr (by omega),
    base_coprime hs (by omega), (Nat.coprime_primes hp hq).mpr pq.ne,
    (Nat.coprime_primes hp hr).mpr (by omega), (Nat.coprime_primes hp hs).mpr (by omega),
    (Nat.coprime_primes hq hr).mpr qr.ne, (Nat.coprime_primes hq hs).mpr (by omega),
    (Nat.coprime_primes hr hs).mpr rs.ne⟩

lemma factor {p q r s : ℕ} (h : Sep p q r s) (a b c d : ℕ) :
    sigma 1 (1155*p^a*q^b*r^c*s^d) =
      2304*sigma 1 (p^a)*sigma 1 (q^b)*sigma 1 (r^c)*sigma 1 (s^d) := by
  have cq := h.cq.mul_right (h.pq.symm.pow_right a)
  have cr := (h.cr.mul_right (h.pr.symm.pow_right a)).mul_right (h.qr.symm.pow_right b)
  have cs := ((h.cs.mul_right (h.ps.symm.pow_right a)).mul_right
    (h.qs.symm.pow_right b)).mul_right (h.rs.symm.pow_right c)
  rw [isMultiplicative_sigma.map_mul_of_coprime (cs.symm.pow_right d),
    isMultiplicative_sigma.map_mul_of_coprime (cr.symm.pow_right c),
    isMultiplicative_sigma.map_mul_of_coprime (cq.symm.pow_right b),
    isMultiplicative_sigma.map_mul_of_coprime (h.cp.symm.pow_right a), base_sigma]

lemma deficient_part {d n : ℕ} (hd : ∀ x ∈ n.properDivisors, x.Deficient)
    (dvd : d ∣ n) (lt : d < n) : sigma 1 d < 2*d := by
  have h := hd d (Nat.mem_properDivisors.mpr ⟨dvd, lt⟩)
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  unfold Nat.Deficient at h
  omega

lemma pow_dvd {a p : ℕ} (ha : 0 < a) : p ∣ p^a :=
  by simpa only [pow_one] using pow_dvd_pow p (show 1 ≤ a from ha)

lemma pow_lower {p a : ℕ} (pp : 0 < p) (ha : 0 < a) : p ≤ p^a :=
  Nat.le_of_dvd (pow_pos pp _) (pow_dvd ha)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/55881be5430512849883044015b6021ac5f13eb7/reductions/oeis-a047802.R1.lean#L111-L116 (via LTS Wiki)
lemma sigma_prime_pow_succ {p : ℕ} (hp : p.Prime) (a : ℕ) :
    ArithmeticFunction.sigma 1 (p ^ (a + 1)) =
      p * ArithmeticFunction.sigma 1 (p ^ a) + 1 := by
  simp only [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  rw [Finset.sum_range_succ']
  simp [pow_succ', Finset.mul_sum, add_comm]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/55881be5430512849883044015b6021ac5f13eb7/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H1.R1.H2.R1.H3.lean#L128-L158 (via LTS Wiki)
lemma excess_bound_of_prime_pow_dvd {n u p e : ℕ}
    (hp : p.Prime) (hu : 0 < u) (he : 1 ≤ e) (hcop : Nat.Coprime u p)
    (hn : n = u * p ^ e) (hab : 2 * n ≤ sigma 1 n)
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient) :
    sigma 1 n - 2 * n + p ≤ sigma 1 u := by
  set m := u * p ^ (e - 1)
  have hm_pos : 0 < m := Nat.mul_pos hu (pow_pos hp.pos _)
  have hmp : m * p = n := by
    rw [hn]
    dsimp [m]
    rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel he]
  have hm_lt : m < n := by
    rw [← hmp]
    calc m = m * 1 := (mul_one m).symm
      _ < m * p := Nat.mul_lt_mul_of_pos_left hp.one_lt hm_pos
  have hm_def := deficient_part hprim (show m ∣ n from ⟨p, hmp.symm⟩) hm_lt
  have hsig_n : sigma 1 n = sigma 1 u + p * sigma 1 m := by
    rw [hn, isMultiplicative_sigma.map_mul_of_coprime (hcop.pow_right e)]
    have step : sigma 1 (p^e) = p*sigma 1 (p^(e-1))+1 := by
      simpa only [Nat.sub_add_cancel he] using sigma_prime_pow_succ hp (e-1)
    unfold m
    rw [isMultiplicative_sigma.map_mul_of_coprime (hcop.pow_right (e-1)), step]
    ring
  have hp_mul : p * (sigma 1 m + 1) ≤ p * (2 * m) := Nat.mul_le_mul_left p hm_def
  have h2n : p * (2 * m) = 2 * n := by rw [← hmp]; ring
  have hp_mul' : p * sigma 1 m + p ≤ 2 * n := by linarith
  omega

lemma excess_bound {n p e u : ℕ} (hn : n = u*p^e) (hp : p.Prime)
    (hu : 0 < u) (he : 0 < e) (co : p.Coprime u)
    (ab : 2*n < sigma 1 n) (hd : ∀ x ∈ n.properDivisors, x.Deficient) :
    sigma 1 n - 2*n < 2*u := by
  have big : 1 < p^e := hp.one_lt.trans_le (pow_lower hp.pos he)
  have sm : u < n := by rw [hn]; simpa using Nat.mul_lt_mul_of_pos_left big hu
  have h := deficient_part hd (show u ∣ n from ⟨_,hn⟩) sm
  have le := excess_bound_of_prime_pow_dvd hp hu he co.symm hn ab.le hd
  omega

lemma upper {p k : ℕ} (hp : p.Prime) (pos : 1 < k) (lo : k ≤ p) (a : ℕ) :
    (k-1)*sigma 1 (p^a) ≤ k*p^a := by
  rw [sigma_one_apply_prime_pow hp]
  induction a with
  | zero => simp
  | succ a ih =>
    rw [sum_range_succ, mul_add, Nat.sub_mul k 1 (p^(a+1)), one_mul]
    have step : k*p^a ≤ p^(a+1) := by
      rw [pow_succ, mul_comm (p^a)]
      exact Nat.mul_le_mul_right _ lo
    have hl := Nat.le_mul_of_pos_left (p^(a+1)) (by omega : 0 < k)
    omega

lemma upper_step {a b A B k p : ℕ} (prev : b*A ≤ a*B) (hp : p.Prime)
    (pos : 1 < k) (lo : k ≤ p) (e : ℕ) :
    b*(k-1)*(A*sigma 1 (p^e)) ≤ a*k*(B*p^e) := by
  calc
    _ = b*A*((k-1)*sigma 1 (p^e)) := by ac_rfl
    _ ≤ a*B*(k*p^e) := Nat.mul_le_mul prev (upper hp pos lo e)
    _ = _ := by ac_rfl

/-- Necessary abundancy inequality for any lower bounds on the four primes. -/
lemma necessary {a b c d p q r s : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (ab : 2310*p^a*q^b*r^c*s^d <
      2304*sigma 1 (p^a)*sigma 1 (q^b)*sigma 1 (r^c)*sigma 1 (s^d))
    {P Q R S : ℕ} (p₀ : 1 < P) (q₀ : 1 < Q) (r₀ : 1 < R) (s₀ : 1 < S)
    (lp : P ≤ p) (lq : Q ≤ q) (lr : R ≤ r) (ls : S ≤ s) :
    2310*(P-1)*(Q-1)*(R-1)*(S-1) < 2304*P*Q*R*S := by
  have h := upper_step (upper_step (upper_step (upper_step
    (show 2310*2304 ≤ 2304*2310 by decide) hp p₀ lp a) hq q₀ lq b)
      hr r₀ lr c) hs s₀ ls d
  by_contra! bad
  have pos : 0 < 2310*(P-1)*(Q-1)*(R-1)*(S-1) := by
    have : 0 < P-1 := by omega
    have : 0 < Q-1 := by omega
    have : 0 < R-1 := by omega
    have : 0 < S-1 := by omega
    positivity
  exact (not_lt_of_ge (h.trans (Nat.mul_le_mul_right _ bad))) (Nat.mul_lt_mul_of_pos_left ab pos)

structure Gates (p q r : ℕ) : Prop where
  qc : q < 1740
  rc : r < 2320
  mp : p ∈ early
  mq : q ∈ early
  mr : r ∈ middle
  g₂ : gate2 p q
  g₃ : gate3 p q r

lemma gates {p q r s a b c d : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hs : s.Prime) (lo : 1151 ≤ p) (pq : p < q) (qr : q < r) (rs : r < s)
    (ab : 2310*p^a*q^b*r^c*s^d <
      2304*sigma 1 (p^a)*sigma 1 (q^b)*sigma 1 (r^c)*sigma 1 (s^d)) :
    Gates p q r := by
  have h := @necessary a b c d p q r s hp hq hr hs ab
  have qc : q < 1740 := by
    by_contra! hi
    have bad := h (by decide : 1 < 1151) (by decide : 1 < 1740) (by decide : 1 < 1740)
      (by decide : 1 < 1740) lo hi (by omega) (by omega)
    exact absurd bad (by decide)
  have rc : r < 2320 := by
    by_contra! hi
    have bad := h (by decide : 1 < 1151) (by decide : 1 < 1151) (by decide : 1 < 2320)
      (by decide : 1 < 2320) lo (by omega) hi (by omega)
    exact absurd bad (by decide)
  have P : 1 < p := hp.one_lt
  have Q : 1 < q := hq.one_lt
  have R : 1 < r := hr.one_lt
  refine ⟨qc,rc,early_mem hp lo (pq.trans qc), early_mem hq (by omega) qc,
    middle_mem hr (by omega) rc, ?_, ?_⟩
  · simpa only [gate2, pow_succ, pow_zero, one_mul, mul_assoc] using
      h P Q Q Q le_rfl le_rfl qr.le (by omega)
  · simpa only [gate3, sq, mul_assoc] using h P Q R R le_rfl le_rfl le_rfl rs.le

lemma count_bound {p q r s a b c d : ℕ} (lo : 1151 ≤ p)
    (pq : p < q) (qr : q < r) (rs : r < s) (size : 1155*p^a*q^b*r^c*s^d < 10^21) :
    a+b+c+d ≤ 5 := by
  have h : 1155*1151^(a+b+c+d) ≤ 1155*p^a*q^b*r^c*s^d := by
    simp only [pow_add, ← mul_assoc]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left lo a)) (Nat.pow_le_pow_left (by omega) b))
      (Nat.pow_le_pow_left (by omega) c)) (Nat.pow_le_pow_left (by omega) d)
  by_contra! bad
  have e := Nat.mul_le_mul_left 1155 (Nat.pow_le_pow_right (by decide : 0 < 1151) bad)
  exact absurd (e.trans_lt (h.trans_lt size)) (by decide)

lemma residues {p q r s a b c d E S : ℕ} (lo : 13 ≤ p)
    (pq : p < q) (qr : q < r) (rs : r < s)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (eq : E + 2310*p^a*q^b*r^c*s^d = 2304*S) :
    E%12 = 6 ∧ ¬9 ∣ E := by
  obtain ⟨k,hk⟩ := ((hp.odd_of_ne_two (by omega)).pow (n := a)).mul
    (((hq.odd_of_ne_two (by omega)).pow (n := b)).mul
      (((hr.odd_of_ne_two (by omega)).pow (n := c)).mul ((hs.odd_of_ne_two (by omega)).pow (n := d))))
  have cp : (p^a*(q^b*(r^c*s^d))).Coprime 3 :=
    (((Nat.coprime_primes hp Nat.prime_three).mpr (by omega)).pow_left a).mul_left
      ((((Nat.coprime_primes hq Nat.prime_three).mpr (by omega)).pow_left b).mul_left
        ((((Nat.coprime_primes hr Nat.prime_three).mpr (by omega)).pow_left c).mul_left
          (((Nat.coprime_primes hs Nat.prime_three).mpr (by omega)).pow_left d)))
  have nd := Nat.prime_three.coprime_iff_not_dvd.mp cp.symm
  simp only [mul_assoc] at eq
  omega

lemma square_sigma {p : ℕ} (hp : p.Prime) : sigma 1 (p^2) = p^2+p+1 := by
  rw [sigma_one_apply_prime_pow hp, sum_range_succ, sum_range_succ, sum_range_one, pow_zero, pow_one]
  ring

lemma forced_gcd {A B E M N : ℕ} (h : E+A*M = B*N) : Nat.gcd A B ∣ E := by
  apply (Nat.dvd_add_left ((Nat.gcd_dvd_left A B).trans (dvd_mul_right _ M))).mp
  rw [h]
  exact (Nat.gcd_dvd_right A B).trans (dvd_mul_right _ _)

lemma linear_impossible {A B E t : ℕ} (eq : E+A*t = B*(t+1))
    (bad : B < A ∧ ¬ (A-B) ∣ (B-E)) : False := by
  rw [mul_add B, mul_one] at eq
  apply bad.2
  refine ⟨t, ?_⟩
  rw [Nat.sub_mul]
  omega

lemma no_last {p q r s a b c d E : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (count : a+b+c+d ≤ 5)
    (eq : E+2310*p^a*q^b*r^c*s^d =
      2304*sigma 1 (p^a)*sigma 1 (q^b)*sigma 1 (r^c)*sigma 1 (s^d))
    (check : lastTest p q r E) : False := by
  obtain ⟨g, up, uq, ur⟩ := check
  by_cases ap : a = 2
  · have b1 : b = 1 := by omega
    have c1 : c = 1 := by omega
    have d1 : d = 1 := by omega
    rw [ap,b1,c1,d1, pow_one,pow_one,pow_one, square_sigma hp,prime_divisor_sum hq,
      prime_divisor_sum hr,prime_divisor_sum hs] at eq
    exact linear_impossible eq up
  by_cases bq : b = 2
  · have a1 : a = 1 := by omega
    have c1 : c = 1 := by omega
    have d1 : d = 1 := by omega
    rw [a1,bq,c1,d1, pow_one,pow_one,pow_one, prime_divisor_sum hp,square_sigma hq,
      prime_divisor_sum hr,prime_divisor_sum hs] at eq
    exact linear_impossible eq uq
  by_cases cr : c = 2
  · have a1 : a = 1 := by omega
    have b1 : b = 1 := by omega
    have d1 : d = 1 := by omega
    rw [a1,b1,cr,d1, pow_one,pow_one,pow_one, prime_divisor_sum hp,prime_divisor_sum hq,
      square_sigma hr,prime_divisor_sum hs] at eq
    exact linear_impossible eq ur
  rw [show a = 1 by omega,show b = 1 by omega,show c = 1 by omega,
    pow_one,pow_one,pow_one,prime_divisor_sum hp,prime_divisor_sum hq,prime_divisor_sum hr] at eq
  exact g (forced_gcd eq)

lemma missing_bit {ds : List ℕ} {E : ℕ} (he : E%12 = 6) (nd : ¬ 9 ∣ E) (low : E < 7000)
    (h : (subsetBits ds).testBit E ≠ true) : (missing ds).testBit E = true := by
  simp [missing, Nat.testBit_xor, Nat.testBit_and, mask_hit he nd low, Bool.eq_false_iff.mpr h]

lemma small_cover {p q r E : ℕ} (lo : 1151 ≤ p) (pq : p < q) (qr : q < r)
    (hr : r.Prime) (g : Gates p q r) (good : Good p q) (tested : tests p q)
    (cop : r.Coprime (1155*p*q)) (he : E%12 = 6) (h9 : ¬9 ∣ E) (low : E < 7000)
    (last : lastTest p q r E → False) :
    ∃ v ⊆ (1155*p*q*r).divisors, ∑ i ∈ v, i = E := by
  have hd : ∀ x ∈ r :: start p q, x ∣ 1155*p*q*r := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact dvd_mul_left _ _
    exact ((starter good).2 x hx).trans (dvd_mul_right _ _)
  have nd : (r :: start p q).Nodup := List.nodup_cons.mpr
    ⟨fun h => hr.coprime_iff_not_dvd.mp cop ((starter good).2 r h), (starter good).1⟩
  have bit : (subsetBits (r :: start p q)).testBit E = true := by
    by_contra no
    have no' : (subsetBits (start p q)).testBit E ≠ true := by
      intro yes
      apply no
      simp [subsetBits, bitsStep, Nat.testBit_or, yes]

    have hit := scan_sound tested.2 (missing_bit he h9 low no')
    simp only [shortTest, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true] at hit
    rcases hit r g.mr with ((bad | bad) | yes) | h
    · exact qr.not_ge bad
    · exact bad g.g₃
    · exact no yes
    exact last h
  obtain ⟨v,hv,eqv⟩ := testBit_subsetBits nd bit
  have pp : 0 < p := by omega
  have qp : 0 < q := by omega
  have rp : 0 < r := hr.pos
  exact ⟨v, hv.trans (sub_seed (by positivity) hd), eqv⟩

/-- The first prime can be used just once in the divisor set. Even if
it repeats in n, deleting its entire power bounds the excess. -/
lemma early_cover {p q r s b c d : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hs : s.Prime) (h : Sep p q r s)
    (lo : 385 ≤ p) (hi : p < 1151) (pq : p < q) (qr : q < r) (rs : r < s)
    (hb : 0 < b) (hc : 0 < c)
    (size : 1155*p*q*r*s < 10^21) :
    Covered (1155*p*q^b*r^c*s^d).divisors 3 (1100*p*q^b*r^c*s^d) := by
  have lq := lo.trans pq.le
  have lr := lq.trans qr.le
  have qc : q < 132000 := by
    by_contra! bad
    have t := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 lo) bad)
      (show 132000 ≤ r by omega)) (show 132000 ≤ s by omega)
    exact absurd (t.trans_lt size) (by decide)
  have rc : r < 2500000 := by
    by_contra! bad
    have t := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 lo) lq) bad)
      (show 2500000 ≤ s by omega)
    exact absurd (t.trans_lt size) (by decide)
  have sc : s < 16000000000 := by
    by_contra! bad
    have t := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 lo) lq) lr) bad
    exact absurd (t.trans_lt size) (by decide)
  have cq := h.cq.mul_right h.pq.symm
  have cr := (h.cr.mul_right h.pr.symm).mul_right (h.qr.symm.pow_right b)
  have cs := ((h.cs.mul_right h.ps.symm).mul_right
    (h.qs.symm.pow_right b)).mul_right (h.rs.symm.pow_right c)
  have pm := Nat.mul_pos (by decide : 0 < 1155) hp.pos
  have pmq := Nat.mul_pos pm (pow_pos hq.pos b)
  have pmr := Nat.mul_pos pmq (pow_pos hr.pos c)
  have width := Nat.mul_le_mul (Nat.mul_le_mul_left 1100 lo) (lq.trans (pow_lower hq.pos hb))
  have width' := Nat.mul_le_mul width (lr.trans (pow_lower hr.pos hc))
  have stepQ := cover_pow tiny pm (one_dvd _) hq cq (by omega) (first_cover hp lo hi) b
  have stepR := cover_pow tiny pmq (one_dvd _) hr cr (by omega) stepQ c
  exact cover_pow tiny pmr (one_dvd _) hs cs (by omega) stepR d

lemma late_cover {p q r s c d : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hs : s.Prime) (h : Sep p q r s)
    (lo : 1151 ≤ p) (pq : p < q) (qr : q < r) (hc : 0 < c)
    (size : 1155*p*q*r*s < 10^21) (g : Gates p q r) (good : Good p q) :
    Covered (1155*p*q*r^c*s^d).divisors 7000 (3*p*q*r^c*s^d) := by
  have lq := lo.trans pq.le
  have lr := lq.trans qr.le
  have sc : s < 568000000 := by
    by_contra! bad
    have t := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 lo) lq) lr) bad
    exact absurd (t.trans_lt size) (by decide)
  have qc := g.qc
  have rc := g.rc
  have cr := (h.cr.mul_right h.pr.symm).mul_right h.qr.symm
  have cs := ((h.cs.mul_right h.ps.symm).mul_right h.qs.symm).mul_right (h.rs.symm.pow_right c)
  have pmq := Nat.mul_pos (Nat.mul_pos (by decide : 0 < 1155) hp.pos) hq.pos
  have pmr := Nat.mul_pos pmq (pow_pos hr.pos c)
  have width := Nat.mul_le_mul (Nat.mul_le_mul_left 3 lo) lq
  have width' := Nat.mul_le_mul width (lr.trans (pow_lower hr.pos hc))
  have stepQ := seed_cover good hp.pos hq.pos lo pq (by omega) (by omega)
  have stepR := cover_pow (near_pair good) pmq (dvd_refl _) hr cr (by omega) stepQ c
  exact cover_pow (near_pair good) pmr (dvd_mul_right _ _) hs cs (by omega) stepR d

lemma all_sums {p q r s a b c d E : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hs : s.Prime) (h : Sep p q r s)
    (lo : 385 ≤ p) (pq : p < q) (qr : q < r) (rs : r < s)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (size : 1155*p^a*q^b*r^c*s^d < 10^21) (sr : 1155*p*q*r*s < 10^21)
    (eq : E+2310*p^a*q^b*r^c*s^d =
      2304*sigma 1 (p^a)*sigma 1 (q^b)*sigma 1 (r^c)*sigma 1 (s^d))
    (m : E%12 = 6) (n : ¬9 ∣ E) (u : E < 2310*q^b*r^c*s^d)
    (v : E < 2310*p^a*r^c*s^d) (checked : ∀ p ∈ early, row p = true) :
    ∃ t ⊆ (1155*p^a*q^b*r^c*s^d).divisors, ∑ i ∈ t, i = E := by
  have pp := hp.pos
  have qp := hq.pos
  have rp := hr.pos
  have sp := hs.pos
  have pn : 0 < 1155*p^a*q^b*r^c*s^d := by positivity
  have dv := Nat.mul_dvd_mul_left 1155 (pow_dvd (p := p) ha)
  by_cases small : p < 1151
  · have cv := early_cover (d := d) hp hq hr hs h lo small pq qr rs hb hc sr
    apply widen pn (Nat.mul_dvd_mul_right (Nat.mul_dvd_mul_right
      (Nat.mul_dvd_mul_right dv _) _) _) cv E (by omega)
    exact u.le.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (by omega))))
  have lp : 1151 ≤ p := by omega
  have g := gates (a := a) (b := b) (c := c) (d := d) hp hq hr hs lp pq qr rs (by omega)
  have tested := pass (checked p g.mp) g.mq pq g.g₂
  have good : Good p q := ⟨nd_seed hp.one_lt pq h.cp h.cq, tested.1⟩
  have count := count_bound lp pq qr rs size
  have dvq := Nat.mul_dvd_mul dv (pow_dvd (p := q) hb)
  by_cases low : E < 7000
  · have cr := (h.cr.mul_right h.pr.symm).mul_right h.qr.symm
    obtain ⟨t, ht, et⟩ := small_cover lp pq qr hr g good tested cr m n low
      (no_last hp hq hr hs ha hb hc hd count eq)
    have dv' := dvd_mul_of_dvd_left (Nat.mul_dvd_mul dvq (pow_dvd (p := r) hc)) (s^d)
    exact ⟨t, ht.trans (Nat.divisors_subset_of_dvd pn.ne' dv'), et⟩
  have cv := late_cover (d := d) hp hq hr hs h lp pq qr hc sr g good
  apply widen pn (Nat.mul_dvd_mul_right (Nat.mul_dvd_mul_right dvq _) _) cv E (by omega)
  rcases (show b = 1 ∨ a = 1 by omega) with one|one
  · rw [one, pow_one] at u
    exact u.le.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (by omega))))
  · rw [one, pow_one] at v
    rw [mul_right_comm 3 p q]
    exact v.le.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (by omega))))

lemma four (checked : ∀ p ∈ early, row p = true) {p q r s a b c d : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hs : s.Prime) (lo : 13 ≤ p) (pq : p < q) (qr : q < r) (rs : r < s)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (size : 1155*p^a*q^b*r^c*s^d < 10^21)
    (hw : (1155*p^a*q^b*r^c*s^d).Weird)
    (hdef : ∀ x ∈ (1155*p^a*q^b*r^c*s^d).properDivisors, x.Deficient) : False := by
  let n := 1155*p^a*q^b*r^c*s^d
  have pp := hp.pos
  have qp := hq.pos
  have rp := hr.pos
  have sp := hs.pos
  have pn : 0 < n := by unfold n; positivity
  have ab : 2*n < sigma 1 n := by
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    have hab : n.Abundant := hw.1
    unfold Nat.Abundant at hab
    omega
  let E := sigma 1 n - 2*n
  have eq : E+2*n = sigma 1 n := Nat.sub_add_cancel ab.le
  have h := sep hp hq hr hs lo pq qr rs
  have eq' := eq
  rw [show sigma 1 n = _ from factor h a b c d,
    show 2*n = 2310*p^a*q^b*r^c*s^d by unfold n; ring] at eq'
  have dv : 1155*p*q*r*s ∣ n :=
    Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul_left 1155
      (pow_dvd ha)) (pow_dvd hb)) (pow_dvd hc)) (pow_dvd hd)
  have sr := (Nat.le_of_dvd pn dv).trans_lt size
  have big : 1 < q*(r*s) := by
    exact hq.one_lt.trans_le (Nat.le_mul_of_pos_right _ (Nat.mul_pos rp sp))
  have lt₁ : 1155*p < 1155*p*q*r*s := by
    rw [mul_assoc (1155*p*q), mul_assoc (1155*p)]
    simpa using Nat.mul_lt_mul_of_pos_left big (by positivity : 0 < 1155*p)
  have dv₁ : 1155*p ∣ n :=
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ q) r) s).trans dv
  have first := deficient_part hdef dv₁ (lt₁.trans_le (Nat.le_of_dvd pn dv))
  rw [isMultiplicative_sigma.map_mul_of_coprime h.cp.symm, base_sigma,
    prime_divisor_sum hp, mul_add, mul_one, ← mul_assoc] at first
  have lower : 385 ≤ p := by omega
  have u : E < 2310*q^b*r^c*s^d := by
    have co := ((h.cp.mul_right (h.pq.pow_right b)).mul_right
      (h.pr.pow_right c)).mul_right (h.ps.pow_right d)
    rw [show 2310*q^b*r^c*s^d = 2*(1155*q^b*r^c*s^d) by ring]
    exact excess_bound (by unfold n; ring) hp (by positivity) ha co ab hdef
  have v : E < 2310*p^a*r^c*s^d := by
    have co := ((h.cq.mul_right (h.pq.symm.pow_right a)).mul_right
      (h.qr.pow_right c)).mul_right (h.qs.pow_right d)
    rw [show 2310*p^a*r^c*s^d = 2*(1155*p^a*r^c*s^d) by ring]
    exact excess_bound (by unfold n; ring) hq (by positivity) hb co ab hdef
  have below : E < n := by
    refine u.trans_le ?_
    have hp' := pow_lower hp.pos ha
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
  have res := residues (a := a) (b := b) (c := c) (d := d) (E := E)
    (S := sigma 1 (p^a)*(sigma 1 (q^b)*(sigma 1 (r^c)*sigma 1 (s^d)))) lo pq qr rs
    hp hq hr hs (by simpa only [mul_assoc] using eq')
  have cv := all_sums hp hq hr hs h lower pq qr rs ha hb hc hd size sr eq' res.1 res.2 u v checked
  exact hw.2 (omit_excess pn (dvd_refl _) below eq cv)

end Four1155

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3.H2 := by
  intro xs ys _ hslots _
  obtain ⟨hx, hy, len⟩ := hslots
  obtain ⟨⟨u, i⟩, x₁, hi, hxs1, rfl⟩ := List.forall₂_cons_left_iff.mp hx
  obtain ⟨⟨v, j⟩, x₂, hj, hxs2, rfl⟩ := List.forall₂_cons_left_iff.mp hxs1
  obtain ⟨⟨w, k⟩, x₃, hk, hxs3, rfl⟩ := List.forall₂_cons_left_iff.mp hxs2
  obtain ⟨⟨z, l⟩, x₄, hl, hxs4, rfl⟩ := List.forall₂_cons_left_iff.mp hxs3
  obtain rfl := List.forall₂_nil_left_iff.mp hxs4
  obtain ⟨⟨p, c⟩, ⟨q, d⟩, ⟨r, e⟩, ⟨s, f⟩, rfl⟩ := List.length_eq_four.mp len
  dsimp only at hi hj hk hl
  obtain ⟨_, rfl, _, ei⟩ := hi
  obtain ⟨_, rfl, _, ej⟩ := hj
  obtain ⟨_, rfl, _, ek⟩ := hk
  obtain ⟨_, rfl, _, el⟩ := hl
  dsimp only [List.foldr] at hy
  obtain ⟨lo, _, hp, _, hc, pq, _, hq, _, hd, qr, _, hr, _, he, rs, _, hs, _, hf, _⟩ := hy
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, ← ei rfl, ← ej rfl, ← ek rfl, ← el rfl, pow_one, ← mul_assoc,
    show (3:ℕ)*5*7*11 = 1155 by decide]
  exact Four1155.four Four1155.rows_checked hp hq hr hs lo (by omega) (by omega) (by omega) hc hd he hf
