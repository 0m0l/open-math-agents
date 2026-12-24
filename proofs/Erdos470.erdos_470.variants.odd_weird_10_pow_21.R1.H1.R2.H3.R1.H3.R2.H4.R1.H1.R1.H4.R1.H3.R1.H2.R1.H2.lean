import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H1.R1.H4.R1.H3.R1.H2.R1.H2: hypothesis H2 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H1.R1.H4.R1.H3.R1.H2.R1
-- Credit: @Cameron-Lyons
-- H2 := let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>     ∀ xs ys : List (ℕ × ℕ),       List.Forall₂ (fun s x =>         x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧       (ys.foldr (fun x rest cutoff =>         cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))         (fun _ : ℕ => True) next) ∧ ys.length = remaining →       ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →       let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod       n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False   closes [(3, 2, true), (5, 1, true), (7, 1, true)] 309 5 (10 ^ 21)

/-!
The first two large primes p and q give an interval of subset sums.
We extend it three times, allowing small gaps when rounding each quotient.
Deficiency of every proper divisor and the multiplicative mean bound leave
at most one repeated prime. Small excesses are congruent to 6 modulo 12.
For those that escape the divisor subsets, use the exact divisor sum
equation to recover the last prime by division.
-/
namespace Five309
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
  311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401,
  409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499,
  503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607,
  613, 617, 619, 631, 641, 643, 647]

def thirds : List ℕ := [
  311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401,
  409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499,
  503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607,
  613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709,
  719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823,
  827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937,
  941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039,
  1049]

def fourths : List ℕ := [
  311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401,
  409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499,
  503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607,
  613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709,
  719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823,
  827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937,
  941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039,
  1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153,
  1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279,
  1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409,
  1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499,
  1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613,
  1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741,
  1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873,
  1877, 1879, 1889]


def lowSeed (p q : ℕ) : List ℕ :=
  [p,3*p,5*p,q,3*q,5*q,1,3,5,7,9,15,21,35,45,63,105,315]

def start (p q : ℕ) : List ℕ := 7*p :: 7*q :: lowSeed p q

def more (p q : ℕ) : List ℕ :=
  [p*q,315*q,315*p,105*q,105*p,63*q,63*p,45*q,45*p,35*q,35*p,
   21*q,21*p,15*q,15*p,9*q,9*p]

def seed (p q : ℕ) : List ℕ := more p q ++ start p q

/-- Once a short interval is certified, add unused divisors so long as
the original interval and its translate overlap or are adjacent. -/
def stretch (u : ℕ) : List ℕ → ℕ
  | [] => u
  | x :: xs =>
    let v := stretch u xs
    if 2000+x ≤ v+1 then v+x else v

lemma stretch_cover {ds : List ℕ} {u : ℕ} (xs : List ℕ)
    (nd : (xs ++ ds).Nodup) (h : bitIntervalOk ds 2000 u = true) :
    Covered (xs ++ ds).toFinset 2000 (stretch u xs) := by
  induction xs with
  | nil => exact cover_of_bitIntervalOk nd h
  | cons x xs ih =>
    obtain ⟨hn, ht⟩ := List.nodup_cons.mp nd
    have cov := ih ht
    intro n low hi
    have sub : (xs ++ ds).toFinset ⊆ (x :: xs ++ ds).toFinset := by simp
    by_cases small : n ≤ stretch u xs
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

def PairGood (p q : ℕ) : Prop :=
  (seed p q).Nodup ∧ (∀ x ∈ seed p q, x ∣ 315*p*q) ∧
    (bitIntervalOk (start p q) 2000 (2000+9*q) = true ∧
      3*p*q ≤ stretch (2000+9*q) (more p q)) ∧
    (lowSeed p q).Nodup ∧ (∀ x ∈ lowSeed p q, x ∣ 315*p*q) ∧
    (spread (subsetBits (lowSeed p q)) &&& (2^2000-1)) = 2^2000-1

instance (p q : ℕ) : Decidable (PairGood p q) := by unfold PairGood; infer_instance

def gate2 (p q : ℕ) : Prop := 630*(p-1)*(q-1)^4 < 624*p*q^4
instance (p q : ℕ) : Decidable (gate2 p q) := by unfold gate2; infer_instance

def gate3 (p q r : ℕ) : Prop := 630*(p-1)*(q-1)*(r-1)^3 < 624*p*q*r^3
instance (p q r : ℕ) : Decidable (gate3 p q r) := by unfold gate3; infer_instance

def gate4 (p q r s : ℕ) : Prop := 630*(p-1)*(q-1)*(r-1)*(s-1)^2 < 624*p*q*r*s^2
instance (p q r s : ℕ) : Decidable (gate4 p q r s) := by unfold gate4; infer_instance

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 12000 in
lemma early_mem {p : ℕ} (hp : p.Prime) (lo : 309 ≤ p) (hi : p < 650) :
    p ∈ early := by
  have check : ∀ i : Fin 341, (309+i.val).Coprime (Nat.factorial 44) →
      309+i.val ∈ early := by decide +kernel
  have h := check ⟨p-309, by omega⟩
  simp only [Nat.add_sub_of_le lo] at h
  apply h
  rw [hp.coprime_iff_not_dvd, hp.dvd_factorial]
  omega

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 12000 in
lemma thirds_mem {p : ℕ} (hp : p.Prime) (lo : 309 ≤ p) (hi : p < 1050) :
    p ∈ thirds := by
  have check : ∀ i : Fin 741, (309+i.val).Coprime (Nat.factorial 44) →
      309+i.val ∈ thirds := by decide +kernel
  have h := check ⟨p-309, by omega⟩
  simp only [Nat.add_sub_of_le lo] at h
  apply h
  rw [hp.coprime_iff_not_dvd, hp.dvd_factorial]
  omega

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 12000 in
lemma fourths_mem {p : ℕ} (hp : p.Prime) (lo : 309 ≤ p) (hi : p < 1900) :
    p ∈ fourths := by
  have check : ∀ i : Fin 1591, (309+i.val).Coprime (Nat.factorial 44) →
      309+i.val ∈ fourths := by decide +kernel
  have h := check ⟨p-309, by omega⟩
  simp only [Nat.add_sub_of_le lo] at h
  apply h
  rw [hp.coprime_iff_not_dvd, hp.dvd_factorial]
  omega


/-- Small independent checks keep the memory used by kernel reduction bounded. -/
def row (p : ℕ) : Prop := ∀ q ∈ early, p < q → gate2 p q → PairGood p q

instance (p : ℕ) : Decidable (row p) := by unfold row; infer_instance

set_option maxRecDepth 12000 in
set_option maxHeartbeats 24000000 in
private lemma rows0 : ∀ p ∈ [311, 313, 317], row p := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 24000000 in
private lemma rows1 : ∀ p ∈ [331, 337, 347], row p := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 24000000 in
private lemma rows2 : ∀ p ∈ [349, 353, 359], row p := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 24000000 in
private lemma rows3 : ∀ p ∈ [367, 373, 379], row p := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 24000000 in
private lemma rows4 : ∀ p ∈ [383, 389, 397, 401], row p := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 24000000 in
private lemma rows5 : ∀ p ∈ [409, 419, 421, 431], row p := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 24000000 in
private lemma rows6 : ∀ p ∈ [433, 439, 443, 449, 457], row p := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 24000000 in
private lemma rows7 : ∀ p ∈ [461, 463, 467, 479, 487, 491, 499], row p := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 24000000 in
private lemma rows8 : ∀ p ∈ [503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647], row p := by
  decide +kernel

lemma pair_check : ∀ p ∈ early, ∀ q ∈ early, p < q → gate2 p q → PairGood p q := by
  change ∀ p ∈ early, row p
  rw [show early = [311, 313, 317] ++
       ([331, 337, 347] ++
       ([349, 353, 359] ++
       ([367, 373, 379] ++
       ([383, 389, 397, 401] ++
       ([409, 419, 421, 431] ++
       ([433, 439, 443, 449, 457] ++
       ([461, 463, 467, 479, 487, 491, 499] ++
       ([503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647])))))))) by rfl]
  simp only [List.forall_mem_append]
  exact ⟨rows0, rows1, rows2, rows3, rows4, rows5, rows6, rows7, rows8⟩


/-- The low excesses we need to test have the form 6 + 12i. -/
def lowMask : ℕ := 0x40040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040
lemma mask_hit {E : ℕ} (e : E%12 = 6) (low : E < 2000) :
    lowMask.testBit E = true := by
  have h : ∀ i : Fin 167, lowMask.testBit (6+12*i.val) = true := by decide +kernel
  convert h ⟨E/12, by omega⟩ using 2
  dsimp
  omega

def fullMask (ds : List ℕ) : Prop :=
  (subsetBits ds &&& lowMask) = lowMask

instance (ds : List ℕ) : Decidable (fullMask ds) := by unfold fullMask; infer_instance

lemma mask_cover {E : ℕ} {ds : List ℕ} (e : E%12 = 6) (low : E < 2000)
    (h : fullMask ds) : (subsetBits ds).testBit E = true := by
  have eq := congrArg (fun b : ℕ => b.testBit E) h
  simpa only [Nat.testBit_and, mask_hit e low, Bool.and_true] using eq

/-- In the linear case (A-B)t = B-E. -/
def linear (A B E : ℕ) : Prop := B < A → ¬(A-B) ∣ B-E
instance (A B E : ℕ) : Decidable (linear A B E) := by unfold linear; infer_instance

/-- In the quadratic case (A-B)t² = B(t+1)-E, so t = ⌊B/(A-B)⌋+1. -/
def quadratic (A B E : ℕ) : Prop :=
  let t := B/(A-B)+1
  B < A → (A-B)*t^2+E ≠ B*(t+1)
instance (A B E : ℕ) : Decidable (quadratic A B E) := by unfold quadratic; infer_instance

def lastTests (p q r s E : ℕ) : Prop :=
  let A := 630*p*q*r*s
  let B := 624*(p+1)*(q+1)*(r+1)*(s+1)
  linear A B E ∧
  linear (630*p^2*q*r*s) (624*(p^2+p+1)*(q+1)*(r+1)*(s+1)) E ∧
  linear (630*p*q^2*r*s) (624*(p+1)*(q^2+q+1)*(r+1)*(s+1)) E ∧
  linear (630*p*q*r^2*s) (624*(p+1)*(q+1)*(r^2+r+1)*(s+1)) E ∧
  linear (630*p*q*r*s^2) (624*(p+1)*(q+1)*(r+1)*(s^2+s+1)) E ∧
  quadratic A B E

instance (p q r s E : ℕ) : Decidable (lastTests p q r s E) := by
  unfold lastTests
  infer_instance

def exclude (p q r E : ℕ) : Prop :=
  ¬gate4 p q r 1900 ∧
    ∀ s ∈ fourths, r < s → gate4 p q r s → lastTests p q r s E

instance (p q r E : ℕ) : Decidable (exclude p q r E) := by unfold exclude; infer_instance

def testR (p q r : ℕ) : Prop :=
  let ds := r :: lowSeed p q
  fullMask ds ∨ ∀ i : Fin 167, (subsetBits ds).testBit (6+12*i.val) = false →
    exclude p q r (6+12*i.val)

instance (p q r : ℕ) : Decidable (testR p q r) := by unfold testR; infer_instance

def lowTests (p q : ℕ) : Prop :=
  fullMask (lowSeed p q) ∨
    ∀ r ∈ thirds, q < r → gate3 p q r → testR p q r

instance (p q : ℕ) : Decidable (lowTests p q) := by unfold lowTests; infer_instance

set_option maxRecDepth 15000 in
set_option maxHeartbeats 160000000 in
lemma low_check : ∀ p ∈ early, ∀ q ∈ early, p < q → gate2 p q → lowTests p q := by
  decide +kernel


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

lemma seed_cover {p q : ℕ} (h : PairGood p q) (hp : 0 < p) (hq : 0 < q) :
    Covered (315*p*q).divisors 2000 (3*p*q) := by
  intro x hl hu
  obtain ⟨t, ht, he⟩ := stretch_cover (more p q) (ds := start p q) h.1 h.2.2.1.1 x hl (hu.trans h.2.2.1.2)
  exact ⟨t, ht.trans (sub_seed (by positivity) h.2.1), he⟩

lemma nearby {p q m x : ℕ} (h : PairGood p q) (pm : 0 < m)
    (hd : 315*p*q ∣ m) (low : x < 2000) :
    ∃ t ⊆ m.divisors, (∑ d ∈ t, d) ≤ x ∧ x ≤ (∑ d ∈ t, d)+7 := by
  have hb := congrArg (fun n : ℕ => n.testBit x) h.2.2.2.2.2
  simp only [Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true low, Bool.and_true] at hb
  obtain ⟨a, ax, xa, ba⟩ := back hb
  obtain ⟨b, ab, bb, bc⟩ := back ba
  obtain ⟨c, cc, cb, bit⟩ := back bc
  obtain ⟨t, ht, he⟩ := testBit_subsetBits h.2.2.2.1 bit
  refine ⟨t, ht.trans (sub_seed pm fun i hi => (h.2.2.2.2.1 i hi).trans hd), ?_, ?_⟩ <;> omega

/-- Round the quotient down by at most seven, so a remainder in the
base interval can be chosen using divisors not divisible by r. -/
lemma extend {p q m r U : ℕ} (good : PairGood p q) (pm : 0 < m)
    (hd : 315*p*q ∣ m) (hr : r.Prime) (hc : r.Coprime m)
    (room : 8*r+2000 ≤ U) (cov : Covered m.divisors 2000 U) :
    Covered (m*r).divisors 2000 (U*r) := by
  intro x hl hu
  have pos := hr.pos
  have above := Nat.mul_pos pm pos
  let b := (x-2000) / r
  have up : b ≤ U := (Nat.div_le_iff_le_mul pos).mpr (by omega)
  obtain ⟨t, ht, tl, tu⟩ : ∃ t ⊆ m.divisors, (∑ i ∈ t, i) ≤ b ∧ b ≤ (∑ i ∈ t, i)+7 := by
    by_cases low : b < 2000
    · exact nearby good pm hd low
    obtain ⟨t, ht, he⟩ := cov b (by omega) up
    exact ⟨t, ht, he.le, by omega⟩
  let a := x-r*(∑ i ∈ t, i)
  have bounds : 2000 ≤ a ∧ a ≤ U ∧ a+r*(∑ i ∈ t, i) = x := by
    have l := Nat.mul_le_mul_left r tl
    have u := Nat.mul_le_mul_left r tu
    rw [mul_add, mul_comm r 7] at u
    have decomp : (x-2000)%r + r*b = x-2000 := Nat.mod_add_div (x-2000) r
    have rem := Nat.mod_lt (x-2000) pos
    dsimp only [a]
    omega
  obtain ⟨s, hs, se⟩ := cov a bounds.1 bounds.2.1
  have disj : Disjoint s (t.image (r*·)) := by
    rw [disjoint_left]
    intro d hd hmem
    obtain ⟨i, _, rfl⟩ := mem_image.mp hmem
    exact hr.coprime_iff_not_dvd.mp hc ((dvd_mul_right r i).trans (Nat.mem_divisors.mp (hs hd)).1)
  have sub := Nat.divisors_subset_of_dvd above.ne' (dvd_mul_right m r)
  refine ⟨s ∪ t.image (r*·), union_subset (hs.trans sub) ?_, ?_⟩
  · intro d hd
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hd
    rw [Nat.mem_divisors, mul_comm r]
    exact ⟨Nat.mul_dvd_mul_right (Nat.mem_divisors.mp (ht hi)).1 r, above.ne'⟩
  · rw [sum_union disj, sum_image (mul_right_injective₀ pos.ne').injOn, se, ← mul_sum]
    exact bounds.2.2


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

/-- Necessary abundancy inequality for any lower bounds on the five primes. -/
lemma necessary {a b c d e p q r s t : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (ht : t.Prime)
    (ab : 630*p^a*q^b*r^c*s^d*t^e <
      624*sigma 1 (p^a)*sigma 1 (q^b)*sigma 1 (r^c)*sigma 1 (s^d)*sigma 1 (t^e))
    {P Q R S T : ℕ} (p₀ : 1 < P) (q₀ : 1 < Q) (r₀ : 1 < R) (s₀ : 1 < S) (t₀ : 1 < T)
    (lp : P ≤ p) (lq : Q ≤ q) (lr : R ≤ r) (ls : S ≤ s) (lt : T ≤ t) :
    630*(P-1)*(Q-1)*(R-1)*(S-1)*(T-1) < 624*P*Q*R*S*T := by
  have h := upper_step (upper_step (upper_step (upper_step (upper_step
    (show 630*624 ≤ 624*630 by decide) hp p₀ lp a) hq q₀ lq b)
      hr r₀ lr c) hs s₀ ls d) ht t₀ lt e
  by_contra! bad
  have pos : 0 < 630*(P-1)*(Q-1)*(R-1)*(S-1)*(T-1) := by
    have : 0 < P-1 := by omega
    have : 0 < Q-1 := by omega
    have : 0 < R-1 := by omega
    have : 0 < S-1 := by omega
    have : 0 < T-1 := by omega
    positivity
  exact (not_lt_of_ge (h.trans (Nat.mul_le_mul_right _ bad))) (Nat.mul_lt_mul_of_pos_left ab pos)

structure Gates (p q r s : ℕ) : Prop where
  mq : q ∈ early
  mp : p ∈ early
  mr : r ∈ thirds
  rq : r < 1050
  g₂ : gate2 p q
  g₃ : gate3 p q r
  g₄ : gate4 p q r s
  cap : ¬gate4 p q r 1900 → s < 1900

set_option maxHeartbeats 1000000 in
lemma gates {a b c d e p q r s t : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (ht : t.Prime)
    (lo : 309 ≤ p) (pq : p < q) (qr : q < r) (rs : r < s) (st : s < t)
    (ab : 630*p^a*q^b*r^c*s^d*t^e <
      624*sigma 1 (p^a)*sigma 1 (q^b)*sigma 1 (r^c)*sigma 1 (s^d)*sigma 1 (t^e)) :
    Gates p q r s := by
  have h := @necessary a b c d e p q r s t hp hq hr hs ht ab
  have qc : q < 650 := by
    by_contra! hi
    have bad := h (by decide : 1 < 309) (by decide : 1 < 650) (by decide : 1 < 650)
      (by decide : 1 < 650) (by decide : 1 < 650) lo hi (by omega) (by omega) (by omega)
    exact absurd bad (by decide)
  have rc : r < 1050 := by
    by_contra! hi
    have bad := h (by decide : 1 < 309) (by decide : 1 < 309) (by decide : 1 < 1050)
      (by decide : 1 < 1050) (by decide : 1 < 1050) lo (by omega) hi (by omega) (by omega)
    exact absurd bad (by decide)
  have P : 1 < p := by omega
  have Q : 1 < q := by omega
  have R : 1 < r := by omega
  have S : 1 < s := by omega
  refine ⟨early_mem hq (by omega) qc, early_mem hp lo (pq.trans qc),
    thirds_mem hr (by omega) rc, rc, ?_, ?_, ?_, ?_⟩
  · simpa only [gate2, pow_succ, pow_zero, one_mul, mul_assoc] using
      h P Q Q Q Q le_rfl le_rfl qr.le (by omega) (by omega)
  · simpa only [gate3, pow_succ, pow_zero, one_mul, mul_assoc] using
      h P Q R R R le_rfl le_rfl le_rfl rs.le (by omega)
  · simpa only [gate4, sq, mul_assoc] using h P Q R S S le_rfl le_rfl le_rfl le_rfl st.le
  · intro no
    by_contra! large
    apply no
    simpa only [gate4, sq, mul_assoc] using h P Q R (by decide : 1 < 1900)
      (by decide : 1 < 1900) le_rfl le_rfl le_rfl large (by omega)


lemma lin_done {A B E t : ℕ} (stop : linear A B E) (eb : E < B)
    (eq : E+A*t = B*(t+1)) : False := by
  rw [mul_add B, mul_one] at eq
  have lt : B < A := by
    by_contra! bad
    have := Nat.mul_le_mul_right t bad
    omega
  apply stop lt
  refine ⟨t, ?_⟩
  rw [Nat.sub_mul]
  omega

lemma quad_done {A B E t : ℕ} (stop : quadratic A B E) (eb : E < B)
    (pt : 0 < t) (eq : E+A*t^2 = B*(t^2+t+1)) : False := by
  rw [mul_add B, mul_one, mul_add B] at eq
  have lt : B < A := by
    by_contra! bad
    have := Nat.mul_le_mul_right (t^2) bad
    omega
  let C := A-B
  have pc : 0 < C := by unfold C; omega
  have eq' : C*t^2+E = B*(t+1) := by
    rw [mul_add B, mul_one]
    unfold C
    rw [Nat.sub_mul]
    omega
  have upper : B/C < t := by
    rw [Nat.div_lt_iff_lt_mul pc, mul_comm t]
    by_contra! bad
    have h := Nat.mul_le_mul_right t bad
    rw [mul_assoc, ← sq] at h
    rw [mul_add B, mul_one] at eq'
    omega
  have lower : t-1 ≤ B/C := by
    rw [Nat.le_div_iff_mul_le pc, mul_comm (t-1)]
    by_contra! bad
    have h := Nat.mul_le_mul_right (t+1) bad.le
    have id : C*((t-1)*(t+1))+C = C*t^2 := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero pt.ne'
      simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
      ring
    rw [mul_assoc] at h
    omega
  have id : B/(A-B)+1 = t := by change B/C+1 = t; omega
  have no := stop lt
  rw [id] at no
  exact no eq'

lemma last_of_gap {p q r s E : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hs : s.Prime) (lo : 309 ≤ p)
    (pq : p < q) (qr : q < r) (rs : r < s)
    (g : Gates p q r s) (co : r.Coprime (315*p*q))
    (res : E%12 = 6) (hl : E < 2000)
    (gap : ¬∃ t ⊆ (315*p*q*r).divisors, ∑ i ∈ t, i = E) :
    lastTests p q r s E := by
  have good := pair_check p g.mp q g.mq pq g.g₂
  have pm : 0 < 315*p*q*r := by have := hp.pos; have := hq.pos; have := hr.pos; positivity
  have miss : (subsetBits (r :: lowSeed p q)).testBit E = false := by
    by_contra! ok
    have mem : ∀ x ∈ r :: lowSeed p q, x ∣ 315*p*q*r := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact dvd_mul_left _ _
      · exact dvd_mul_of_dvd_left (good.2.2.2.2.1 x hx) r
    have nd : (r :: lowSeed p q).Nodup := List.nodup_cons.mpr
      ⟨fun h => hr.coprime_iff_not_dvd.mp co (good.2.2.2.2.1 r h), good.2.2.2.1⟩
    obtain ⟨t, ht, he⟩ := testBit_subsetBits nd (by simpa using ok : (subsetBits _).testBit E = true)
    exact gap ⟨t, ht.trans (sub_seed pm mem), he⟩
  rcases low_check p g.mp q g.mq pq g.g₂ with h|h
  · have hb := mask_cover res hl h
    simp only [subsetBits, bitsStep, Nat.testBit_or, hb, Bool.true_or] at miss
    contradiction
  rcases h r g.mr qr g.g₃ with h|h
  · exact absurd (mask_cover res hl h) (by simp [miss])
  have he : 6+12*(E/12) = E := by omega
  have ex := h ⟨E/12, by omega⟩
  change (subsetBits (r :: lowSeed p q)).testBit (6+12*(E/12)) = false →
    exclude p q r (6+12*(E/12)) at ex
  rw [he] at ex
  obtain ⟨no, test⟩ := ex miss
  exact test s (fourths_mem hs (by omega) (g.cap no)) rs g.g₄


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ddb0321148634374c494f66833d2d20180d58347/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H3.R1.H1.lean#L9297-L9375 (via LTS Wiki)
theorem fang_multiplicative_mean {qs : List ℕ} {z : ℕ}
    (hprod : qs.prod ≤ z ^ qs.length) :
    (z + 1) ^ qs.length * qs.prod ≤ z ^ qs.length * (qs.map (· + 1)).prod := by
  by_cases hn : qs.length = 0
  · simp [List.length_eq_zero_iff.mp hn]
  let q (i : Fin qs.length) : ℝ := qs[i.val]
  let P : ℝ := ∏ i : Fin qs.length, q i
  let D : ℝ := ∏ i : Fin qs.length, (q i + 1)
  let w : ℝ := (qs.length : ℝ)⁻¹
  let p : ℝ := P ^ w
  let d : ℝ := D ^ w
  have hq (i : Fin qs.length) : 0 ≤ q i := Nat.cast_nonneg _
  have hq1 (i : Fin qs.length) : 0 < q i + 1 :=
    add_pos_of_nonneg_of_pos (hq i) zero_lt_one
  have hP0 : 0 ≤ P := Finset.prod_nonneg fun i _ => hq i
  have hD0 : 0 < D := Finset.prod_pos fun i _ => hq1 i
  have hd0 : 0 < d := Real.rpow_pos_of_pos hD0 w
  have hw0 : 0 ≤ w := inv_nonneg.mpr (Nat.cast_nonneg _)
  have hw : (∑ _i : Fin qs.length, w) = 1 := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, w]
      using mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn : (qs.length : ℝ) ≠ 0)
  have mean_le (f : Fin qs.length → ℝ) (hf : ∀ i, 0 ≤ f i) :
      (∏ i, f i) ^ w ≤ ∑ i, w * f i := by
    rw [← Real.finsetProd_rpow Finset.univ f (fun i _ => hf i)]
    exact Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ => w) f
      (fun _ _ => hw0) hw (fun i _ => hf i)
  have hratio := mean_le (fun i => q i / (q i + 1))
    (fun i => div_nonneg (hq i) (hq1 i).le)
  have hcomplement := mean_le (fun i => 1 / (q i + 1))
    (fun i => div_nonneg zero_le_one (hq1 i).le)
  rw [Finset.prod_div_distrib, Real.div_rpow hP0 hD0.le] at hratio
  rw [Finset.prod_div_distrib, Finset.prod_const_one, Real.div_rpow zero_le_one hD0.le,
    Real.one_rpow] at hcomplement
  have hsum :
      (∑ i : Fin qs.length, w * (q i / (q i + 1))) +
        (∑ i : Fin qs.length, w * (1 / (q i + 1))) = 1 := by
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _i : Fin qs.length, w := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← mul_add, ← add_div, div_self (hq1 i).ne', mul_one]
      _ = 1 := hw
  have hmean : p + 1 ≤ d := by
    rw [← one_mul d, ← div_le_iff₀ hd0, add_div]
    exact (add_le_add hratio hcomplement).trans_eq hsum
  have hP : P = (qs.prod : ℝ) := by
    change (∏ i : Fin qs.length, (qs[i.val] : ℝ)) = _
    rw [← Nat.cast_prod (fun i : Fin qs.length => qs[i.val]) Finset.univ,
      Fin.prod_univ_getElem]
  have hD : D = ((qs.map Nat.succ).prod : ℝ) := by
    let shifted (i : Fin qs.length) : ℕ := qs[i.val].succ
    have hshifted : (∏ i, shifted i) = (qs.map Nat.succ).prod :=
      Fin.prod_univ_fun_getElem qs Nat.succ
    calc
      D = ∏ i, (shifted i : ℝ) := by simp only [D, shifted, q, Nat.cast_succ]
      _ = ((∏ i, shifted i) : ℕ) := (Nat.cast_prod shifted Finset.univ).symm
      _ = ((qs.map Nat.succ).prod : ℝ) := congrArg (fun x : ℕ => (x : ℝ)) hshifted
  have hz0 : 0 ≤ (z : ℝ) := Nat.cast_nonneg _
  have hPz : P ≤ (z : ℝ) ^ qs.length := by
    rw [hP]
    exact_mod_cast hprod
  have hpz : p ≤ (z : ℝ) := by
    calc
      p ≤ ((z : ℝ) ^ qs.length) ^ w := Real.rpow_le_rpow hP0 hPz hw0
      _ = (z : ℝ) := Real.pow_rpow_inv_natCast hz0 hn
  have hlinear : ((z : ℝ) + 1) * p ≤ (z : ℝ) * d := by
    calc
      ((z : ℝ) + 1) * p = (z : ℝ) * p + p := by rw [add_mul, one_mul]
      _ ≤ (z : ℝ) * p + z := add_le_add_right hpz _
      _ = (z : ℝ) * (p + 1) := by rw [mul_add, mul_one]
      _ ≤ (z : ℝ) * d := mul_le_mul_of_nonneg_left hmean hz0
  have hpowered := pow_le_pow_left₀
    (mul_nonneg (add_nonneg hz0 zero_le_one) (Real.rpow_nonneg hP0 w)) hlinear qs.length
  change (((z : ℝ) + 1) * (P ^ (qs.length : ℝ)⁻¹)) ^ qs.length ≤
    ((z : ℝ) * (D ^ (qs.length : ℝ)⁻¹)) ^ qs.length at hpowered
  rw [mul_pow, mul_pow, Real.rpow_inv_natCast_pow hP0 hn,
    Real.rpow_inv_natCast_pow hD0.le hn, hP, hD] at hpowered
  exact_mod_cast hpowered


lemma square_sigma {p : ℕ} (hp : p.Prime) : sigma 1 (p^2) = p^2+p+1 := by
  rw [sigma_one_apply_prime_pow hp, sum_range_succ, sum_range_succ, sum_range_one, pow_zero, pow_one]
  ring


lemma base_sigma : sigma 1 315 = 624 := by
  rw [show (315:ℕ) = 3^2*5*7 by decide,
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^2*5) 7),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^2) 5),
    sigma_one_apply_prime_pow Nat.prime_three, prime_divisor_sum Nat.prime_five,
    prime_divisor_sum (by decide : Nat.Prime 7)]
  decide

lemma base_coprime {p : ℕ} (hp : p.Prime) (lo : 309 ≤ p) : p.Coprime 315 := by
  rw [show (315:ℕ) = 15*21 by decide, Nat.coprime_mul_iff_right]
  exact ⟨hp.coprime_iff_not_dvd.mpr fun h => by have := Nat.le_of_dvd (by decide) h; omega,
    hp.coprime_iff_not_dvd.mpr fun h => by have := Nat.le_of_dvd (by decide) h; omega⟩

lemma factor {p q r s t : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (ht : t.Prime)
    (lo : 309 ≤ p) (pq : p < q) (qr : q < r) (rs : r < s) (st : s < t)
    (a b c d e : ℕ) :
    sigma 1 (315*p^a*q^b*r^c*s^d*t^e) =
      624*sigma 1 (p^a)*sigma 1 (q^b)*sigma 1 (r^c)*sigma 1 (s^d)*sigma 1 (t^e) := by
  have cp : p.Coprime (315) := by
    exact base_coprime hp (by omega)
  have cq : q.Coprime (315*p^a) := by
    exact base_coprime hq (by omega)
      |>.mul_right (((Nat.coprime_primes hq hp).mpr (by omega)).pow_right a)
  have cr : r.Coprime (315*p^a*q^b) := by
    exact base_coprime hr (by omega)
      |>.mul_right (((Nat.coprime_primes hr hp).mpr (by omega)).pow_right a)
      |>.mul_right (((Nat.coprime_primes hr hq).mpr (by omega)).pow_right b)
  have cs : s.Coprime (315*p^a*q^b*r^c) := by
    exact base_coprime hs (by omega)
      |>.mul_right (((Nat.coprime_primes hs hp).mpr (by omega)).pow_right a)
      |>.mul_right (((Nat.coprime_primes hs hq).mpr (by omega)).pow_right b)
      |>.mul_right (((Nat.coprime_primes hs hr).mpr (by omega)).pow_right c)
  have ct : t.Coprime (315*p^a*q^b*r^c*s^d) := by
    exact base_coprime ht (by omega)
      |>.mul_right (((Nat.coprime_primes ht hp).mpr (by omega)).pow_right a)
      |>.mul_right (((Nat.coprime_primes ht hq).mpr (by omega)).pow_right b)
      |>.mul_right (((Nat.coprime_primes ht hr).mpr (by omega)).pow_right c)
      |>.mul_right (((Nat.coprime_primes ht hs).mpr (by omega)).pow_right d)
  rw [isMultiplicative_sigma.map_mul_of_coprime (ct.symm.pow_right e),
    isMultiplicative_sigma.map_mul_of_coprime (cs.symm.pow_right d),
    isMultiplicative_sigma.map_mul_of_coprime (cr.symm.pow_right c),
    isMultiplicative_sigma.map_mul_of_coprime (cq.symm.pow_right b),
    isMultiplicative_sigma.map_mul_of_coprime (cp.symm.pow_right a), base_sigma]

lemma deficient_part {d n : ℕ} (hd : ∀ x ∈ n.properDivisors, x.Deficient)
    (dvd : d ∣ n) (lt : d < n) : sigma 1 d < 2*d := by
  have h := hd d (Nat.mem_properDivisors.mpr ⟨dvd, lt⟩)
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  unfold Nat.Deficient at h
  omega

/-- Two extra prime copies would force the squarefree tail to have
geometric mean at most 510, making the corresponding divisor abundant. -/
lemma at_most_one {p q r s t a b c d e : ℕ}
    (lo : 309 ≤ p) (pq : p < q) (qr : q < r) (rs : r < s) (st : s < t)
    (size : 315*p^(1+a)*q^(1+b)*r^(1+c)*s^(1+d)*t^(1+e) < 10^21)
    (defic : 315*p*q*r*s*t < 315*p^(1+a)*q^(1+b)*r^(1+c)*s^(1+d)*t^(1+e) →
      624*(p+1)*(q+1)*(r+1)*(s+1)*(t+1) < 630*p*q*r*s*t) :
    a+b+c+d+e ≤ 1 := by
  by_contra! bad
  let K := p^a*q^b*r^c*s^d*t^e
  have step : 309^(a+b+c+d+e) ≤ K := by
    simp only [pow_add, K]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.pow_le_pow_left lo a) (Nat.pow_le_pow_left (by omega) b))
      (Nat.pow_le_pow_left (by omega) c)) (Nat.pow_le_pow_left (by omega) d))
      (Nat.pow_le_pow_left (by omega) e)
  have lower : 309^2 ≤ K := (Nat.pow_le_pow_right (by decide : 0 < 309) bad).trans step
  let qs := [p,q,r,s,t]
  have id : 315*p^(1+a)*q^(1+b)*r^(1+c)*s^(1+d)*t^(1+e) = 315*(K*qs.prod) := by
    simp only [K, qs, List.prod_cons, List.prod_nil, pow_add, pow_one]
    ring
  rw [id] at size defic
  have bound := Nat.mul_le_mul_right qs.prod lower
  have low : 0 < qs.prod := by
    simp only [qs, List.prod_cons, List.prod_nil]
    have : 0 < p := by omega
    have : 0 < q := by omega
    have : 0 < r := by omega
    have : 0 < s := by omega
    have : 0 < t := by omega
    positivity
  have mh := fang_multiplicative_mean (qs := qs) (z := 510)
    (by change qs.prod ≤ 510^5; omega)
  have high : 315*p*q*r*s*t < 315*(K*qs.prod) := by
    rw [show 315*p*q*r*s*t = 315*qs.prod by simp [qs, mul_assoc]]
    omega
  have h := defic high
  change 511^5*qs.prod ≤ 510^5*(qs.map (·+1)).prod at mh
  have dlt : 624*(qs.map (·+1)).prod < 630*qs.prod := by
    simpa [qs, mul_assoc] using h
  omega

lemma sq_upper {u P V E : ℕ} (lo : 309 ≤ u)
    (defic : V*(u+1) < 630*P) (eq : E+630*P*u = V*(u^2+u+1)) :
    E ≤ 3*P := by
  have h := Nat.mul_le_mul_right u defic.le
  rw [show V*(u^2+u+1) = V*(u+1)*u+V by ring] at eq
  have low : V*310 ≤ V*(u+1) := Nat.mul_le_mul_left V (by omega)
  omega


lemma large_sum {u v w x E : ℕ} (hu : 309 ≤ u) (hv : 0 < v) (hw : 0 < w)
    (hx : 0 < x) (e : E < 2000) : E < 624*u*v*w*x :=
  lt_of_lt_of_le (by omega : E < 624*u)
    ((Nat.le_mul_of_pos_right _ hv).trans
      ((Nat.le_mul_of_pos_right _ hw).trans (Nat.le_mul_of_pos_right _ hx)))

lemma singles_upper {X V t E : ℕ} (lo : 309 ≤ t)
    (small : V < 630*X) (eq : E+630*X*t = V*(t+1)) : E ≤ 3*X*t := by
  have bound := Nat.mul_le_mul_right t small.le
  rw [mul_add V, mul_one] at eq
  have h := Nat.mul_le_mul_left (3*X) lo
  rw [mul_comm (3*X) 309] at h
  omega

set_option maxHeartbeats 3200000 in
lemma cases_tail {p q r s t a b c d e E : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (ht : t.Prime)
    (lo : 309 ≤ p) (pq : p < q) (qr : q < r) (rs : r < s) (st : s < t)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e)
    (size : 315*p^a*q^b*r^c*s^d*t^e < 10^21)
    (defic : 315*p*q*r*s*t < 315*p^a*q^b*r^c*s^d*t^e →
      624*(p+1)*(q+1)*(r+1)*(s+1)*(t+1) < 630*p*q*r*s*t)
    (small : 624*(p+1)*(q+1)*(r+1)*(s+1) < 630*p*q*r*s)
    (eq : E+630*p^a*q^b*r^c*s^d*t^e =
      624*sigma 1 (p^a)*sigma 1 (q^b)*sigma 1 (r^c)*sigma 1 (s^d)*sigma 1 (t^e))
    (finish : E ≤ 3*p*q*r*s*t → (E < 2000 → lastTests p q r s E → False) → False) :
    False := by
  have pp := hp.pos
  have qp := hq.pos
  have rp := hr.pos
  have sp := hs.pos
  have tp := ht.pos
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ a from ha)
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ b from hb)
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ c from hc)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ d from hd)
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ e from he)
  have count := at_most_one lo pq qr rs st size defic
  by_cases ha : a = 1
  · simp only [ha, show b = 0 by omega, show c = 0 by omega, show d = 0 by omega, show e = 0 by omega,
      show (1:ℕ)+1 = 2 by decide, add_zero, pow_one, square_sigma hp,
      prime_divisor_sum hq, prime_divisor_sum hr, prime_divisor_sum hs, prime_divisor_sum ht] at eq defic
    have dlt := defic (by
      have h := Nat.mul_lt_mul_of_pos_left hp.one_lt (by positivity : 0 < 315*p*q*r*s*t)
      rw [mul_one] at h
      simpa only [sq, mul_assoc, mul_comm, mul_left_comm] using h)
    apply finish
    · have step := sq_upper (P := p*q*r*s*t) (V := 624*(q+1)*(r+1)*(s+1)*(t+1))
        (E := E) (by omega : 309 ≤ p)
        (by simpa only [mul_assoc, mul_comm, mul_left_comm] using dlt)
        (by simpa only [sq, mul_assoc, mul_comm, mul_left_comm] using eq)
      simpa only [mul_assoc] using step
    intro hl test
    exact lin_done test.2.1 (large_sum (by omega) (by positivity) (by positivity) (by positivity) hl) eq
  by_cases hb : b = 1
  · simp only [show a = 0 by omega, hb, show c = 0 by omega, show d = 0 by omega, show e = 0 by omega,
      show (1:ℕ)+1 = 2 by decide, add_zero, pow_one, square_sigma hq,
      prime_divisor_sum hp, prime_divisor_sum hr, prime_divisor_sum hs, prime_divisor_sum ht] at eq defic
    have dlt := defic (by
      have h := Nat.mul_lt_mul_of_pos_left hq.one_lt (by positivity : 0 < 315*p*q*r*s*t)
      rw [mul_one] at h
      simpa only [sq, mul_assoc, mul_comm, mul_left_comm] using h)
    apply finish
    · have step := sq_upper (P := p*q*r*s*t) (V := 624*(p+1)*(r+1)*(s+1)*(t+1))
        (E := E) (by omega : 309 ≤ q)
        (by simpa only [mul_assoc, mul_comm, mul_left_comm] using dlt)
        (by simpa only [sq, mul_assoc, mul_comm, mul_left_comm] using eq)
      simpa only [mul_assoc] using step
    intro hl test
    exact lin_done test.2.2.1 (large_sum (by omega) (by positivity) (by positivity) (by positivity) hl) eq
  by_cases hc : c = 1
  · simp only [show a = 0 by omega, show b = 0 by omega, hc, show d = 0 by omega, show e = 0 by omega,
      show (1:ℕ)+1 = 2 by decide, add_zero, pow_one, square_sigma hr,
      prime_divisor_sum hp, prime_divisor_sum hq, prime_divisor_sum hs, prime_divisor_sum ht] at eq defic
    have dlt := defic (by
      have h := Nat.mul_lt_mul_of_pos_left hr.one_lt (by positivity : 0 < 315*p*q*r*s*t)
      rw [mul_one] at h
      simpa only [sq, mul_assoc, mul_comm, mul_left_comm] using h)
    apply finish
    · have step := sq_upper (P := p*q*r*s*t) (V := 624*(p+1)*(q+1)*(s+1)*(t+1))
        (E := E) (by omega : 309 ≤ r)
        (by simpa only [mul_assoc, mul_comm, mul_left_comm] using dlt)
        (by simpa only [sq, mul_assoc, mul_comm, mul_left_comm] using eq)
      simpa only [mul_assoc] using step
    intro hl test
    exact lin_done test.2.2.2.1 (large_sum (by omega) (by positivity) (by positivity) (by positivity) hl) eq
  by_cases hd : d = 1
  · simp only [show a = 0 by omega, show b = 0 by omega, show c = 0 by omega, hd, show e = 0 by omega,
      show (1:ℕ)+1 = 2 by decide, add_zero, pow_one, square_sigma hs,
      prime_divisor_sum hp, prime_divisor_sum hq, prime_divisor_sum hr, prime_divisor_sum ht] at eq defic
    have dlt := defic (by
      have h := Nat.mul_lt_mul_of_pos_left hs.one_lt (by positivity : 0 < 315*p*q*r*s*t)
      rw [mul_one] at h
      simpa only [sq, mul_assoc, mul_comm, mul_left_comm] using h)
    apply finish
    · have step := sq_upper (P := p*q*r*s*t) (V := 624*(p+1)*(q+1)*(r+1)*(t+1))
        (E := E) (by omega : 309 ≤ s)
        (by simpa only [mul_assoc, mul_comm, mul_left_comm] using dlt)
        (by simpa only [sq, mul_assoc, mul_comm, mul_left_comm] using eq)
      simpa only [mul_assoc] using step
    intro hl test
    exact lin_done test.2.2.2.2.1 (large_sum (by omega) (by positivity) (by positivity) (by positivity) hl) eq
  by_cases he : e = 1
  · simp only [show a = 0 by omega, show b = 0 by omega, show c = 0 by omega, show d = 0 by omega, he,
      show (1:ℕ)+1 = 2 by decide, add_zero, pow_one, square_sigma ht,
      prime_divisor_sum hp, prime_divisor_sum hq, prime_divisor_sum hr, prime_divisor_sum hs] at eq defic
    have dlt := defic (by
      have h := Nat.mul_lt_mul_of_pos_left ht.one_lt (by positivity : 0 < 315*p*q*r*s*t)
      rw [mul_one] at h
      simpa only [sq, mul_assoc, mul_comm, mul_left_comm] using h)
    apply finish
    · have step := sq_upper (P := p*q*r*s*t) (V := 624*(p+1)*(q+1)*(r+1)*(s+1))
        (E := E) (by omega : 309 ≤ t)
        (by simpa only [mul_assoc, mul_comm, mul_left_comm] using dlt)
        (by simpa only [sq, mul_assoc, mul_comm, mul_left_comm] using eq)
      simpa only [mul_assoc] using step
    intro hl test
    exact quad_done test.2.2.2.2.2 (large_sum (by omega) (by positivity) (by positivity) (by positivity) hl) tp eq

  simp only [show a = 0 by omega, show b = 0 by omega, show c = 0 by omega,
    show d = 0 by omega, show e = 0 by omega, add_zero, pow_one,
    prime_divisor_sum hp, prime_divisor_sum hq, prime_divisor_sum hr, prime_divisor_sum hs,
    prime_divisor_sum ht] at eq
  apply finish
  · have h := singles_upper (X := p*q*r*s) (V := 624*(p+1)*(q+1)*(r+1)*(s+1))
      (E := E) (by omega : 309 ≤ t) (by simpa only [mul_assoc] using small)
      (by simpa only [mul_assoc] using eq)
    simpa only [mul_assoc] using h
  intro hl test
  exact lin_done test.1 (large_sum (by omega) (by positivity) (by positivity) (by positivity) hl) eq


lemma finish {p q r s t E n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (ht : t.Prime)
    (lo : 309 ≤ p) (pq : p < q) (qr : q < r) (rs : r < s) (st : s < t)
    (g : Gates p q r s) (pn : 0 < n) (size : n < 10^21)
    (dv : 315*p*q*r*s*t ∣ n) (hw : n.Weird)
    (eq : E+2*n = sigma 1 n) (res : E%12 = 6)
    (up : E ≤ 3*p*q*r*s*t) (stop : E < 2000 → lastTests p q r s E → False) :
    False := by
  have good := pair_check p g.mp q g.mq pq g.g₂
  have cr := (base_coprime hr (by omega)).mul_right ((Nat.coprime_primes hr hp).mpr (by omega))
    |>.mul_right ((Nat.coprime_primes hr hq).mpr (by omega))
  have cs := (base_coprime hs (by omega)).mul_right ((Nat.coprime_primes hs hp).mpr (by omega))
    |>.mul_right ((Nat.coprime_primes hs hq).mpr (by omega))
    |>.mul_right ((Nat.coprime_primes hs hr).mpr (by omega))
  have ct := (base_coprime ht (by omega)).mul_right ((Nat.coprime_primes ht hp).mpr (by omega))
    |>.mul_right ((Nat.coprime_primes ht hq).mpr (by omega))
    |>.mul_right ((Nat.coprime_primes ht hr).mpr (by omega))
    |>.mul_right ((Nat.coprime_primes ht hs).mpr (by omega))
  have below := Nat.le_of_dvd pn dv
  have pp := hp.pos
  have qp := hq.pos
  have rp := hr.pos
  have sp := hs.pos
  have tp := ht.pos
  have small : E < n := by
    have h := Nat.mul_lt_mul_of_pos_right (by decide : 3 < 315) (by positivity : 0 < p*q*r*s*t)
    apply up.trans_lt
    exact lt_of_lt_of_le (by simpa only [mul_assoc] using h) below
  by_cases low : E < 2000
  · apply stop low
    apply last_of_gap hp hq hr hs lo pq qr rs g cr res low
    intro rep
    have dvd : 315*p*q*r ∣ n := (dvd_mul_right _ s).trans ((dvd_mul_right _ t).trans dv)
    exact hw.2 (omit_excess pn dvd small eq rep)
  have b := below.trans_lt size
  have lp : 309*309 ≤ p*q := Nat.mul_le_mul lo (lo.trans pq.le)
  have lq := Nat.mul_le_mul lp (by omega : 309 ≤ r)
  have lr := Nat.mul_le_mul lq (by omega : 309 ≤ s)
  have sc : s < 400000 := by
    by_contra! h
    have h₁ : 315*(309*309*309)*400000*400000 ≤ 315*p*q*r*s*t := by
      simpa only [mul_assoc] using Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 315 lq) h)
        (h.trans st.le)
    exact absurd (h₁.trans_lt b) (by decide)
  have tc : t < 400000000 := by
    by_contra! h
    have h₁ : 315*(309*309*309*309)*400000000 ≤ 315*p*q*r*s*t := by
      simpa only [mul_assoc] using Nat.mul_le_mul (Nat.mul_le_mul_left 315 lr) h
    exact absurd (h₁.trans_lt b) (by decide)
  have wr : 8*r+2000 ≤ 3*p*q := by
    rw [mul_assoc]
    have := g.rq
    omega
  have ws : 8*s+2000 ≤ 3*p*q*r := by
    rw [mul_assoc 3, mul_assoc 3]
    omega
  have wt : 8*t+2000 ≤ 3*p*q*r*s := by
    rw [mul_assoc 3, mul_assoc 3, mul_assoc 3]
    omega
  have c₁ := extend good (by positivity) (dvd_refl _) hr cr wr (seed_cover good pp qp)
  have c₂ := extend good (by positivity) (dvd_mul_right _ r) hs cs ws c₁
  have c₃ := extend good (by positivity) ((dvd_mul_right _ r).trans (dvd_mul_right _ s))
    ht ct wt c₂
  exact hw.2 (omit_excess pn dv small eq (c₃ E (by omega) up))

lemma pow_dvd {a p : ℕ} (ha : 0 < a) : p ∣ p^a :=
  by simpa only [pow_one] using pow_dvd_pow p (show 1 ≤ a from ha)

set_option maxHeartbeats 1200000 in
lemma five {p q r s t a b c d e : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (ht : t.Prime)
    (lo : 309 ≤ p) (pq : p < q) (qr : q < r) (rs : r < s) (st : s < t)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e)
    (size : 315*p^a*q^b*r^c*s^d*t^e < 10^21)
    (hw : (315*p^a*q^b*r^c*s^d*t^e).Weird)
    (hdef : ∀ x ∈ (315*p^a*q^b*r^c*s^d*t^e).properDivisors, x.Deficient) :
    False := by
  let n := 315*p^a*q^b*r^c*s^d*t^e
  have ha' := hw.1
  have ab : 2*n < sigma 1 n := by
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    change n.Abundant at ha'
    unfold Nat.Abundant at ha'
    omega
  let E := sigma 1 n - 2*n
  have eq : E+2*n = sigma 1 n := Nat.sub_add_cancel ab.le
  have two : 2*n = 630*p^a*q^b*r^c*s^d*t^e := by unfold n; ring
  have fac := factor hp hq hr hs ht lo pq qr rs st
  have f : sigma 1 n = _ := fac a b c d e
  have e' := eq
  rw [f, two] at e' ab
  have g := gates hp hq hr hs ht lo pq qr rs st ab
  have dv : 315*p*q*r*s*t ∣ n :=
    Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul
      (Nat.mul_dvd_mul_left 315 (pow_dvd ha)) (pow_dvd hb)) (pow_dvd hc)) (pow_dvd hd)) (pow_dvd he)
  have pp := hp.pos
  have qp := hq.pos
  have rp := hr.pos
  have sp := hs.pos
  have tp := ht.pos
  have pn : 0 < n := by unfold n; positivity
  have h4 : 315*p*q*r*s < n :=
    lt_of_lt_of_le (by simpa using Nat.mul_lt_mul_of_pos_left ht.one_lt (by positivity : 0 < 315*p*q*r*s))
      (Nat.le_of_dvd pn dv)
  have small := deficient_part hdef ((dvd_mul_right _ t).trans dv) h4
  have f₄ : sigma 1 (315*p*q*r*s) = 624*(p+1)*(q+1)*(r+1)*(s+1) := by
    simpa [prime_divisor_sum hp, prime_divisor_sum hq, prime_divisor_sum hr, prime_divisor_sum hs]
      using fac 1 1 1 1 0
  rw [f₄, show 2*(315*p*q*r*s) = 630*p*q*r*s by ring] at small
  have defic : 315*p*q*r*s*t < n → 624*(p+1)*(q+1)*(r+1)*(s+1)*(t+1) < 630*p*q*r*s*t := by
    intro strict
    have h := deficient_part hdef dv strict
    have f₅ := fac 1 1 1 1 1
    simp only [pow_one, prime_divisor_sum hp, prime_divisor_sum hq, prime_divisor_sum hr,
      prime_divisor_sum hs, prime_divisor_sum ht] at f₅
    rwa [f₅, show 2*(315*p*q*r*s*t) = 630*p*q*r*s*t by ring] at h
  have res : E%12 = 6 := by
    obtain ⟨k,hk⟩ := ((hp.odd_of_ne_two (by omega)).pow (n := a)).mul
      (((hq.odd_of_ne_two (by omega)).pow (n := b)).mul
        (((hr.odd_of_ne_two (by omega)).pow (n := c)).mul
          (((hs.odd_of_ne_two (by omega)).pow (n := d)).mul
            ((ht.odd_of_ne_two (by omega)).pow (n := e)))))
    simp only [mul_assoc] at e'
    omega
  exact cases_tail hp hq hr hs ht lo pq qr rs st ha hb hc hd he size defic small e'
    (finish hp hq hr hs ht lo pq qr rs st g pn size dv hw eq res)

end Five309

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1.H2 := by
  intro xs ys hslots _
  obtain ⟨hx, hy, len⟩ := hslots
  obtain ⟨⟨u, i⟩, x₁, hi, hxs1, rfl⟩ := List.forall₂_cons_left_iff.mp hx
  obtain ⟨⟨v, j⟩, x₂, hj, hxs2, rfl⟩ := List.forall₂_cons_left_iff.mp hxs1
  obtain ⟨⟨w, k⟩, x₃, hk, hxs3, rfl⟩ := List.forall₂_cons_left_iff.mp hxs2
  obtain rfl := List.forall₂_nil_left_iff.mp hxs3
  obtain ⟨⟨p, b⟩, rest, rfl⟩ := List.exists_cons_of_ne_nil (show ys ≠ [] by
    intro h; simp [h] at len)
  have hlen : rest.length = 4 := by simpa using len
  obtain ⟨⟨q, c⟩, ⟨r, d⟩, ⟨s, e⟩, ⟨t, f⟩, rfl⟩ := List.length_eq_four.mp hlen
  dsimp only at hi hj hk
  obtain ⟨_, rfl, _, ei⟩ := hi
  obtain ⟨_, rfl, _, ej⟩ := hj
  obtain ⟨_, rfl, _, ek⟩ := hk
  dsimp only [List.foldr] at hy
  obtain ⟨lo, _, hp, _, hb, pq, _, hq, _, hc, qr, _, hr, _, hd, rs, _, hs, _, he, st, _, ht, _, hf, _⟩ := hy
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, ← ei rfl, ← ej rfl, ← ek rfl, pow_one, ← mul_assoc,
    show (3:ℕ)^2*5*7 = 315 by decide]
  exact Five309.five hp hq hr hs ht lo (by omega) (by omega) (by omega) (by omega)
    hb hc hd he hf
