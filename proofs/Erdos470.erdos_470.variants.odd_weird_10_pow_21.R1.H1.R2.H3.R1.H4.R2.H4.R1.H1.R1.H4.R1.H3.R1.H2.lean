import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H3_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1.H3.R1.H2: hypothesis H2 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1.H3.R1
-- Credit: @Cameron-Lyons
/-
In the six-prime tail after 315, a repeated prime forces the corresponding
squarefree tail to have geometric mean at most 600. This contradicts
deficiency. For the squarefree case, extend intervals of subset sums
from one or two primes. For small excess E we test the residue of the
product of the last two primes, using the divisor equation and size bound.
-/
namespace Six105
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
  613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709,
  719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 12000 in
lemma early_mem {p : ℕ} (hp : p.Prime) (lo : 309 ≤ p) (hi : p < 800) :
    p ∈ early := by
  have check : ∀ i : Fin 491, (309+i.val).Coprime (Nat.factorial 38) →
      309+i.val ∈ early := by decide +kernel
  have h := check ⟨p-309, by omega⟩
  simp only [Nat.add_sub_of_le lo] at h
  apply h
  rw [hp.coprime_iff_not_dvd, hp.dvd_factorial]
  omega

def later : List ℕ := [
  311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401,
  409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499,
  503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607,
  613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709,
  719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823,
  827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937,
  941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039,
  1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153,
  1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279,
  1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 12000 in
lemma later_mem {p : ℕ} (hp : p.Prime) (lo : 309 ≤ p) (hi : p < 1400) :
    p ∈ later := by
  have check : ∀ i : Fin 1091, (309+i.val).Coprime (Nat.factorial 38) →
      309+i.val ∈ later := by decide +kernel
  have h := check ⟨p-309, by omega⟩
  simp only [Nat.add_sub_of_le lo] at h
  apply h
  rw [hp.coprime_iff_not_dvd, hp.dvd_factorial]
  omega

def lowSeed (p q : ℕ) : List ℕ :=
  [p,3*p,5*p,q,3*q,5*q,1,3,5,7,9,15,21,35,45,63,105,315]

def start (p q : ℕ) : List ℕ := 9*q :: 9*p :: 7*p :: 7*q :: lowSeed p q

def more (p q : ℕ) : List ℕ :=
  [p*q,315*q,315*p,105*q,105*p,63*q,63*p,45*q,45*p,35*q,35*p,
   21*q,21*p,15*q,15*p]

def seed (p q : ℕ) : List ℕ := more p q ++ start p q

/-- Once a short interval is certified, add unused divisors so long as
the original interval and its translate overlap or are adjacent. -/
def stretch (u : ℕ) : List ℕ → ℕ
  | [] => u
  | x :: xs =>
    let v := stretch u xs
    if 4000+x ≤ v+1 then v+x else v

lemma stretch_cover {ds : List ℕ} {u : ℕ} (xs : List ℕ)
    (nd : (xs ++ ds).Nodup) (h : bitIntervalOk ds 4000 u = true) :
    Covered (xs ++ ds).toFinset 4000 (stretch u xs) := by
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

def gate2 (p q : ℕ) : Prop := 630*p*q^5 < 624*(p+1)*(q+1)^5
instance (p q : ℕ) : Decidable (gate2 p q) := by unfold gate2; infer_instance

def gate3 (p q r : ℕ) : Prop := 630*p*q*r^4 < 624*(p+1)*(q+1)*(r+1)^4
instance (p q r : ℕ) : Decidable (gate3 p q r) := by unfold gate3; infer_instance

def gate4 (p q r s : ℕ) : Prop :=
  630*p*q*r*s^3 < 624*(p+1)*(q+1)*(r+1)*(s+1)^3
instance (p q r s : ℕ) : Decidable (gate4 p q r s) := by unfold gate4; infer_instance

def top (p q : ℕ) := 624+25*(p+q)-4000

def pairTest (p q : ℕ) : Prop :=
  bitIntervalOk (start p q) 4000 (top p q) = true ∧
  3*p*q ≤ stretch (top p q) (more p q) ∧
  (spread (subsetBits (start p q)) &&& (2^4000-1)) = 2^4000-1

instance (p q : ℕ) : Decidable (pairTest p q) := by unfold pairTest; infer_instance

set_option maxRecDepth 16000 in
set_option maxHeartbeats 42000000 in
lemma pair_check : ∀ p ∈ early, ∀ q ∈ early, p < q → gate2 p q → pairTest p q := by
  decide +kernel

def singleSeed (p : ℕ) : List ℕ :=
  let ds := [1,3,5,7,9,15,21,35,45,63,105,315]
  ds ++ ds.map (p*·)

def singleTest (p : ℕ) : Prop :=
  (singleSeed p).Nodup ∧ (∀ d ∈ singleSeed p, d ∣ 315*p) ∧
    bitIntervalOk (singleSeed p) 3 (300*p) = true

instance (p : ℕ) : Decidable (singleTest p) := by unfold singleTest; infer_instance

set_option maxHeartbeats 12000000 in
lemma single_check {p : ℕ} (hp : p.Prime) (lo : 105 ≤ p) (hi : p < 309) :
    singleTest p := by
  have check : ∀ i : Fin 204, (105+i.val).Coprime (Nat.factorial 18) →
      singleTest (105+i.val) := by decide +kernel
  have h := check ⟨p-105, by omega⟩
  simp only [Nat.add_sub_of_le lo] at h
  apply h
  rw [hp.coprime_iff_not_dvd, hp.dvd_factorial]
  omega

/-- A mask for possible excesses below the interval. -/
def lowMask : ℕ := 0x40040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040

lemma mask_hit {E : ℕ} (e : E%12 = 6) (low : E < 4000) :
    lowMask.testBit E = true := by
  have h : ∀ i : Fin 333, lowMask.testBit (6+12*i.val) = true := by decide +kernel
  convert h ⟨E/12, by omega⟩ using 2
  dsimp
  omega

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

/-- Find a useful multiplier by Euclidean division. Its only purpose
is to supply a witness, whose two residues are checked directly. -/
def coeff (B : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, x, _ => x
  | n+1, a, b, x, y =>
    if b = 0 then x else coeff B n b (a%b) y ((x+B-(a/b*y)%B)%B)

/-- If E+A*M is divisible by B and A*M is small, the residues of
z*E and z*A times M must add to a multiple of B. -/
def residue (A B E : ℕ) : Prop :=
  let z := coeff B 90 B A 0 1
  0 < z*E%B ∧ z*E%B + z*A%B * (2*10^21/A) < B

instance (A B E : ℕ) : Decidable (residue A B E) := by unfold residue; infer_instance

def lastTest (p q r E : ℕ) : Prop :=
  let A := 630*p*q*r
  let B := 624*(p+1)*(q+1)*(r+1)
  ¬ Nat.gcd A B ∣ E ∨
    (¬ gate4 p q r 1400 ∧ ∀ s ∈ later, r < s → gate4 p q r s →
      ¬ Nat.gcd (A*s) (B*(s+1)) ∣ E ∨ residue (A*s) (B*(s+1)) E)

instance (p q r E : ℕ) : Decidable (lastTest p q r E) := by unfold lastTest; infer_instance

def missing (ds : List ℕ) := lowMask ^^^ (subsetBits ds &&& lowMask)

def lowTests (p q : ℕ) : Prop :=
  missing (start p q) = 0 ∨
    (¬ gate3 p q 1400 ∧ ∀ r ∈ later, q < r → gate3 p q r →
      scan (fun E => decide (lastTest p q r E)) 6 (missing (r :: start p q)) = true)

instance (p q : ℕ) : Decidable (lowTests p q) := by unfold lowTests; infer_instance

def row (p : ℕ) := ∀ q ∈ early, p < q → gate2 p q → lowTests p q
instance (p : ℕ) : Decidable (row p) := by unfold row; infer_instance

-- Separate the longest finite checks to limit peak kernel memory.
set_option maxRecDepth 16000 in
set_option maxHeartbeats 130000000 in
private lemma part313_0 : ∀ q ∈ [311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641], 313 < q → gate2 313 q → lowTests 313 q := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 130000000 in
private lemma part313_1 : ∀ q ∈ [643, 647], 313 < q → gate2 313 q → lowTests 313 q := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 130000000 in
private lemma part313_2 : ∀ q ∈ [653, 659, 661], 313 < q → gate2 313 q → lowTests 313 q := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 130000000 in
private lemma part313_3 : ∀ q ∈ [673, 677, 683, 691], 313 < q → gate2 313 q → lowTests 313 q := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 130000000 in
private lemma part313_4 : ∀ q ∈ [701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797], 313 < q → gate2 313 q → lowTests 313 q := by
  decide +kernel

private lemma row313 : row 313 := by
  unfold row
  rw [show early = [311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641] ++
      ([643, 647] ++
      ([653, 659, 661] ++
      ([673, 677, 683, 691] ++
      ([701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797])))) by rfl]
  simp only [List.forall_mem_append]
  exact ⟨part313_0, part313_1, part313_2, part313_3, part313_4⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 130000000 in
private lemma part317_0 : ∀ q ∈ [311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641], 317 < q → gate2 317 q → lowTests 317 q := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 130000000 in
private lemma part317_1 : ∀ q ∈ [643, 647], 317 < q → gate2 317 q → lowTests 317 q := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 130000000 in
private lemma part317_2 : ∀ q ∈ [653, 659, 661], 317 < q → gate2 317 q → lowTests 317 q := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 130000000 in
private lemma part317_3 : ∀ q ∈ [673, 677, 683, 691], 317 < q → gate2 317 q → lowTests 317 q := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 130000000 in
private lemma part317_4 : ∀ q ∈ [701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797], 317 < q → gate2 317 q → lowTests 317 q := by
  decide +kernel

private lemma row317 : row 317 := by
  unfold row
  rw [show early = [311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641] ++
      ([643, 647] ++
      ([653, 659, 661] ++
      ([673, 677, 683, 691] ++
      ([701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797])))) by rfl]
  simp only [List.forall_mem_append]
  exact ⟨part317_0, part317_1, part317_2, part317_3, part317_4⟩

private lemma firstRows : ∀ p ∈ [311, 313, 317], row p := by
  have a : row 311 := by decide +kernel
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true]
  exact ⟨a, row313, row317⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 130000000 in
private lemma rows0 : ∀ p ∈ [331, 337], row p := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 130000000 in
private lemma rows1 : ∀ p ∈ [347, 349, 353, 359, 367], row p := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 130000000 in
private lemma rows2 : ∀ p ∈ [373, 379, 383, 389], row p := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 130000000 in
private lemma rows3 : ∀ p ∈ [397, 401, 409, 419, 421, 431], row p := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 130000000 in
private lemma rows4 : ∀ p ∈ [433, 439, 443, 449, 457, 461, 463, 467, 479], row p := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 130000000 in
private lemma rows5 : ∀ p ∈ [487, 491, 499, 503, 509, 521, 523], row p := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 130000000 in
private lemma rows6 : ∀ p ∈ [541, 547, 557, 563, 569, 571], row p := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 130000000 in
private lemma rows7 : ∀ p ∈ [577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797], row p := by
  decide +kernel

lemma low_check : ∀ p ∈ early, row p := by
  rw [show early = [311, 313, 317] ++
      ([331, 337] ++
      ([347, 349, 353, 359, 367] ++
      ([373, 379, 383, 389] ++
      ([397, 401, 409, 419, 421, 431] ++
      ([433, 439, 443, 449, 457, 461, 463, 467, 479] ++
      ([487, 491, 499, 503, 509, 521, 523] ++
      ([541, 547, 557, 563, 569, 571] ++
      ([577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797])))))))) by rfl]
  simp only [List.forall_mem_append]
  exact ⟨firstRows, rows0, rows1, rows2, rows3, rows4, rows5, rows6, rows7⟩

/-- Index divisors by a divisor of 315 and a scale chosen from 1,p,q,pq. -/
def codes : List (ℕ × ℕ) := [
    (1,3),(315,2),(315,1),(105,2),(105,1),(63,2),
    (63,1),(45,2),(45,1),(35,2),(35,1),(21,2),(21,1),(15,2),
    (15,1),(9,2),(9,1),(7,1),(7,2),(1,1),(3,1),(5,1),
    (1,2),(3,2),(5,2),(1,0),(3,0),(5,0),(7,0),(9,0),
    (15,0),(21,0),(35,0),(45,0),(63,0),(105,0),(315,0)]
def scale (p q : ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => p
  | 2 => q
  | _ => p*q

def decode (p q : ℕ) (x : ℕ × ℕ) := x.1 * scale p q x.2

lemma decode_seed (p q : ℕ) : seed p q = codes.map (decode p q) := by
  simp only [seed, more, start, lowSeed, codes, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append, decode, scale, mul_one, one_mul, mul_comm]

lemma nd_seed {p q : ℕ} (hp : 1 < p) (pq : p < q)
    (cp : p.Coprime 315) (cq : q.Coprime 315) : (seed p q).Nodup := by
  rw [decode_seed]
  have nd : codes.Nodup := by decide +kernel
  have test : ∀ x ∈ codes, x.1 ∣ 315 ∧ x.2 ≤ 3 := by decide +kernel
  have pq' : q < p*q := by simpa using Nat.mul_lt_mul_of_pos_right hp (by omega : 0 < q)
  have sp : ∀ i ≤ 3, 0 < scale p q i ∧ (scale p q i).Coprime 315 := by
    intro i hi
    interval_cases i
    · exact ⟨by change 0 < 1; decide, by change Nat.Coprime 1 315; decide⟩
    · exact ⟨by change 0 < p; omega, cp⟩
    · exact ⟨by change 0 < q; omega, cq⟩
    · exact ⟨by change 0 < p*q; omega, cp.mul_left cq⟩
  apply nd.map_on
  rintro ⟨u,i⟩ hu ⟨v,j⟩ hv h
  obtain ⟨du, hi⟩ : u ∣ 315 ∧ i ≤ 3 := test _ hu
  obtain ⟨dv, hj⟩ : v ∣ 315 ∧ j ≤ 3 := test _ hv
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

lemma seed_dvd (p q : ℕ) : ∀ x ∈ seed p q, x ∣ 315*p*q := by
  have test : ∀ x ∈ codes, x.1 ∣ 315 ∧ x.2 ≤ 3 := by decide +kernel
  rw [decode_seed, mul_assoc]
  intro x hx
  obtain ⟨⟨u,i⟩, hi, rfl⟩ := List.mem_map.mp hx
  obtain ⟨du, hi⟩ : u ∣ 315 ∧ i ≤ 3 := test _ hi
  change u*scale p q i ∣ 315*(p*q)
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
    (start p q).Nodup ∧ ∀ x ∈ start p q, x ∣ 315*p*q :=
  ⟨(List.nodup_append.mp h.nd).2.1, fun x hx => seed_dvd p q x (List.mem_append_right _ hx)⟩

lemma seed_cover {p q : ℕ} (h : Good p q) (hp : 0 < p) (hq : 0 < q) :
    Covered (315*p*q).divisors 4000 (3*p*q) := by
  intro x hl hu
  obtain ⟨t, ht, he⟩ := stretch_cover (more p q) (ds := start p q) h.nd h.test.1
    x hl (hu.trans h.test.2.1)
  exact ⟨t, ht.trans (sub_seed (by positivity) (seed_dvd p q)), he⟩

lemma nearby {p q m x : ℕ} (h : Good p q) (pm : 0 < m)
    (hd : 315*p*q ∣ m) (low : x < 4000) :
    ∃ t ⊆ m.divisors, (∑ d ∈ t, d) ≤ x ∧ x ≤ (∑ d ∈ t, d)+7 := by
  have hb := congrArg (fun n : ℕ => n.testBit x) h.test.2.2
  simp only [Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true low, Bool.and_true] at hb
  obtain ⟨a, ax, xa, ba⟩ := back hb
  obtain ⟨b, ab, bb, bc⟩ := back ba
  obtain ⟨c, cc, cb, bit⟩ := back bc
  obtain ⟨t, ht, he⟩ := testBit_subsetBits (starter h).1 bit
  refine ⟨t, ht.trans (sub_seed pm fun i hi => ((starter h).2 i hi).trans hd), ?_, ?_⟩ <;> omega

/-- Round the quotient down by at most seven. The remainder then belongs to
[4000,4000+8q), where it can be represented using only divisors prime to q. -/
lemma cover_pow {p z m q U : ℕ} (good : Good p z) (hm : 0 < m) (hd : 315*p*z ∣ m) (hq : q.Prime)
    (hc : q.Coprime m) (hw : 8*q+4000 ≤ U) (h : Covered m.divisors 4000 U) (e : ℕ) :
    Covered (m*q^e).divisors 4000 (U*q^e) := by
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
    let b := (x-4000) / q
    have up : b ≤ U*q^e := (Nat.div_le_iff_le_mul pos).mpr (by omega)
    obtain ⟨t, ht, tl, tu⟩ :
        ∃ t ⊆ (m*q^e).divisors, (∑ i ∈ t, i) ≤ b ∧ b ≤ (∑ i ∈ t, i)+7 := by
      by_cases low : b < 4000
      · exact nearby good pm (hd.trans (dvd_mul_right m (q^e))) low
      obtain ⟨t, ht, he⟩ := ih b (by omega) up
      exact ⟨t, ht, he.le, by omega⟩
    let a := x-q*(∑ i ∈ t, i)
    have bounds : 4000 ≤ a ∧ a ≤ U ∧ a+q*(∑ i ∈ t, i) = x := by
      have l := Nat.mul_le_mul_left q tl
      have u := Nat.mul_le_mul_left q tu
      rw [mul_add, mul_comm q 7] at u
      have decomp : (x-4000)%q + q*b = x-4000 := Nat.mod_add_div (x-4000) q
      have rem := Nat.mod_lt (x-4000) pos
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

lemma extend {m q L U : ℕ} (hm : 0 < m) (hq : q.Prime) (hc : q.Coprime m)
    (hL : 0 < L) (hw : (q+1)*L ≤ U) (h : Covered m.divisors L U) :
    Covered (m*q).divisors L (U*q) := by
  intro x hl hu
  have pos := hq.pos
  have sub := Nat.divisors_subset_of_dvd (Nat.mul_pos hm pos).ne' (dvd_mul_right m q)
  by_cases small : x ≤ U
  · obtain ⟨s, hs, he⟩ := h x hl small
    exact ⟨s, hs.trans sub, he⟩
  let a := (x-L) % q + L
  let b := (x-L) / q
  have high : q+L ≤ U := by
    rw [add_mul, one_mul] at hw
    exact (Nat.add_le_add_right (Nat.le_mul_of_pos_right _ hL) _).trans hw
  obtain ⟨s, hs, se⟩ := h a (Nat.le_add_left ..)
    (by dsimp [a]; have := Nat.mod_lt (x-L) pos; omega)
  have low : L ≤ b := by
    apply (Nat.le_div_iff_mul_le pos).mpr
    rw [mul_comm]
    rw [add_mul, one_mul] at hw
    omega
  have up : b ≤ U := by
    apply (Nat.div_le_iff_le_mul pos).mpr
    omega
  obtain ⟨t, ht, te⟩ := h b low up
  have disj : Disjoint s (t.image (q*·)) := by
    rw [disjoint_left]
    intro d hd hmem
    obtain ⟨i, _, rfl⟩ := mem_image.mp hmem
    exact hq.coprime_iff_not_dvd.mp hc ((dvd_mul_right q i).trans (Nat.mem_divisors.mp (hs hd)).1)
  refine ⟨s ∪ t.image (q*·), union_subset (hs.trans sub) ?_, ?_⟩
  · intro d hd
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hd
    rw [Nat.mem_divisors, mul_comm q]
    exact ⟨Nat.mul_dvd_mul_right (Nat.mem_divisors.mp (ht hi)).1 q, (Nat.mul_pos hm pos).ne'⟩
  · rw [sum_union disj, sum_image (mul_right_injective₀ pos.ne').injOn, se,
      ← mul_sum, te]
    dsimp [a,b]
    have := Nat.mod_add_div (x-L) q
    omega

lemma first_cover {p : ℕ} (hp : p.Prime) (lo : 105 ≤ p) (hi : p < 309) :
    Covered (315*p).divisors 3 (300*p) := by
  have test := single_check hp lo hi
  intro x xl xu
  obtain ⟨t, ht, he⟩ := cover_of_bitIntervalOk test.1 test.2.2 x xl xu
  exact ⟨t, ht.trans (sub_seed (Nat.mul_pos (by decide) hp.pos) test.2.1), he⟩

/-- Replace a prime by a lower bound in an upper estimate of the abundancy. -/
lemma ratio {A B a b p t : ℕ} (h : A*b ≤ B*a) (ht : t ≤ p) :
    A*(p+1)*(b*t) ≤ B*p*(a*(t+1)) := by
  calc
    _ = A*b*((p+1)*t) := by ac_rfl
    _ ≤ B*a*(p*(t+1)) := Nat.mul_le_mul h (by rw [add_mul, mul_add, one_mul, mul_one]; omega)
    _ = _ := by ac_rfl

lemma necessary {p q r s t u : ℕ}
    (ab : 630*p*q*r*s*t*u < 624*(p+1)*(q+1)*(r+1)*(s+1)*(t+1)*(u+1))
    {P Q R S T U : ℕ} (lp : P ≤ p) (lq : Q ≤ q) (lr : R ≤ r)
    (ls : S ≤ s) (lt : T ≤ t) (lu : U ≤ u)
    (pos : 0 < 630*P*Q*R*S*T*U) :
    630*P*Q*R*S*T*U < 624*(P+1)*(Q+1)*(R+1)*(S+1)*(T+1)*(U+1) := by
  have h := ratio (ratio (ratio (ratio (ratio (ratio
    (show 624*630 ≤ 630*624 by decide) lp) lq) lr) ls) lt) lu
  by_contra! bad
  exact (not_lt_of_ge (h.trans (Nat.mul_le_mul_left _ bad))) (Nat.mul_lt_mul_of_pos_right ab pos)

structure Gates (p q r s : ℕ) : Prop where
  mp : p ∈ early
  mq : q ∈ early
  g₂ : gate2 p q
  g₃ : gate3 p q r
  g₄ : gate4 p q r s
  capR : ¬gate3 p q 1400 → r < 1400
  capS : ¬gate4 p q r 1400 → s < 1400

lemma gates {p q r s t u : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lo : 309 ≤ p) (pq : p < q) (qr : q < r) (rs : r < s) (st : s < t) (tu : t < u)
    (ab : 630*p*q*r*s*t*u < 624*(p+1)*(q+1)*(r+1)*(s+1)*(t+1)*(u+1)) :
    Gates p q r s := by
  have h := @necessary p q r s t u ab
  have qc : q < 800 := by
    by_contra! hi
    have bad := h lo hi (show 800 ≤ r by omega) (show 800 ≤ s by omega)
      (show 800 ≤ t by omega) (show 800 ≤ u by omega) (by decide)
    exact absurd bad (by decide)
  have P : 0 < p := hp.pos
  have Q : 0 < q := hq.pos
  have R : 0 < r := by omega
  have S : 0 < s := by omega
  refine ⟨early_mem hp lo (pq.trans qc), early_mem hq (by omega) qc, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [gate2, pow_succ, pow_zero, one_mul, mul_assoc] using
      h le_rfl le_rfl qr.le (show q ≤ s by omega) (show q ≤ t by omega)
        (show q ≤ u by omega) (by positivity)
  · simpa only [gate3, pow_succ, pow_zero, one_mul, mul_assoc] using
      h le_rfl le_rfl le_rfl rs.le (show r ≤ t by omega)
        (show r ≤ u by omega) (by positivity)
  · simpa only [gate4, pow_succ, pow_zero, one_mul, mul_assoc] using
      h le_rfl le_rfl le_rfl le_rfl st.le (show s ≤ u by omega) (by positivity)
  · intro no
    by_contra! large
    apply no
    simpa only [gate3, pow_succ, pow_zero, one_mul, mul_assoc] using
      h le_rfl le_rfl large (show 1400 ≤ s by omega) (show 1400 ≤ t by omega)
        (show 1400 ≤ u by omega) (by positivity)
  · intro no
    by_contra! large
    apply no
    simpa only [gate4, pow_succ, pow_zero, one_mul, mul_assoc] using
      h le_rfl le_rfl le_rfl large (show 1400 ≤ t by omega)
        (show 1400 ≤ u by omega) (by positivity)

structure Limits (r s t u : ℕ) : Prop where
  capR : r < 5000
  capS : s < 15000
  capT : t < 200000
  capU : u < 250000000

lemma limits {p q r s t u : ℕ} (lo : 105 ≤ p) (pq : p < q) (qr : q < r)
    (rs : r < s) (st : s < t) (tu : t < u) (size : 315*p*q*r*s*t*u < 10^21) :
    Limits r s t u := by
  have lower := Nat.mul_le_mul (Nat.mul_le_mul_left 315 lo) (lo.trans pq.le)
  have lower3 := Nat.mul_le_mul lower (show 105 ≤ r by omega)
  have lower4 := Nat.mul_le_mul lower3 (show 105 ≤ s by omega)
  have lower5 := Nat.mul_le_mul lower4 (show 105 ≤ t by omega)
  constructor
  · by_contra! h
    have h' := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul lower h)
      (show 5000 ≤ s by omega)) (show 5000 ≤ t by omega)) (show 5000 ≤ u by omega)
    exact absurd (h'.trans_lt size) (by decide)
  · by_contra! h
    have h' := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul lower3 h)
      (show 15000 ≤ t by omega)) (show 15000 ≤ u by omega)
    exact absurd (h'.trans_lt size) (by decide)
  · by_contra! h
    have h' := Nat.mul_le_mul (Nat.mul_le_mul lower4 h) (show 200000 ≤ u by omega)
    exact absurd (h'.trans_lt size) (by decide)
  · by_contra! h
    exact absurd ((Nat.mul_le_mul lower5 h).trans_lt size) (by decide)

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

lemma base_sigma : sigma 1 315 = 624 := by
  rw [show (315:ℕ) = 3^2*5*7 by decide,
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^2*5) 7),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^2) 5),
    sigma_one_apply_prime_pow Nat.prime_three, prime_divisor_sum Nat.prime_five,
    prime_divisor_sum (by decide : Nat.Prime 7)]
  decide

lemma base_coprime {p : ℕ} (hp : p.Prime) (lo : 105 ≤ p) : p.Coprime 315 := by
  rw [show (315:ℕ) = 15*21 by decide, Nat.coprime_mul_iff_right]
  exact ⟨hp.coprime_iff_not_dvd.mpr fun h => by have := Nat.le_of_dvd (by decide) h; omega,
    hp.coprime_iff_not_dvd.mpr fun h => by have := Nat.le_of_dvd (by decide) h; omega⟩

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

structure Factors (p q r s t u : ℕ) : Prop where
  cp : p.Coprime 315
  cq : q.Coprime (315*p)
  cr : r.Coprime (315*p*q)
  cs : s.Coprime (315*p*q*r)
  ct : t.Coprime (315*p*q*r*s)
  cu : u.Coprime (315*p*q*r*s*t)

lemma factors {p q r s t u : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (ht : t.Prime) (hu : u.Prime)
    (lo : 105 ≤ p) (pq : p < q) (qr : q < r) (rs : r < s) (st : s < t) (tu : t < u) :
    Factors p q r s t u := by
  constructor
  · exact base_coprime hp (by omega)
  · exact base_coprime hq (by omega)
      |>.mul_right ((Nat.coprime_primes hq hp).mpr (by omega))
  · exact base_coprime hr (by omega)
      |>.mul_right ((Nat.coprime_primes hr hp).mpr (by omega))
      |>.mul_right ((Nat.coprime_primes hr hq).mpr (by omega))
  · exact base_coprime hs (by omega)
      |>.mul_right ((Nat.coprime_primes hs hp).mpr (by omega))
      |>.mul_right ((Nat.coprime_primes hs hq).mpr (by omega))
      |>.mul_right ((Nat.coprime_primes hs hr).mpr (by omega))
  · exact base_coprime ht (by omega)
      |>.mul_right ((Nat.coprime_primes ht hp).mpr (by omega))
      |>.mul_right ((Nat.coprime_primes ht hq).mpr (by omega))
      |>.mul_right ((Nat.coprime_primes ht hr).mpr (by omega))
      |>.mul_right ((Nat.coprime_primes ht hs).mpr (by omega))
  · exact base_coprime hu (by omega)
      |>.mul_right ((Nat.coprime_primes hu hp).mpr (by omega))
      |>.mul_right ((Nat.coprime_primes hu hq).mpr (by omega))
      |>.mul_right ((Nat.coprime_primes hu hr).mpr (by omega))
      |>.mul_right ((Nat.coprime_primes hu hs).mpr (by omega))
      |>.mul_right ((Nat.coprime_primes hu ht).mpr (by omega))

lemma sigma_eq {p q r s t u : ℕ} (c : Factors p q r s t u)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (ht : t.Prime) (hu : u.Prime) :
    sigma 1 (315*p*q*r*s*t*u) = 624*(p+1)*(q+1)*(r+1)*(s+1)*(t+1)*(u+1) := by
  rw [isMultiplicative_sigma.map_mul_of_coprime c.cu.symm,
    isMultiplicative_sigma.map_mul_of_coprime c.ct.symm,
    isMultiplicative_sigma.map_mul_of_coprime c.cs.symm,
    isMultiplicative_sigma.map_mul_of_coprime c.cr.symm,
    isMultiplicative_sigma.map_mul_of_coprime c.cq.symm,
    isMultiplicative_sigma.map_mul_of_coprime c.cp.symm, base_sigma,
    prime_divisor_sum hp, prime_divisor_sum hq, prime_divisor_sum hr,
    prime_divisor_sum hs, prime_divisor_sum ht, prime_divisor_sum hu]

lemma minimum {p q r s t u : ℕ}
    (small : 624*(p+1)*(q+1)*(r+1)*(s+1)*(t+1)*(u+1) < 630*p*q*r*s*t*u) :
    600^6 ≤ p*q*r*s*t*u := by
  by_contra! bad
  have h := fang_multiplicative_mean (qs := [p,q,r,s,t,u]) (z := 600)
    (by simpa only [List.prod_cons, List.prod_nil, mul_one, List.length_cons, List.length_nil,
      mul_assoc] using bad.le)
  simp only [List.prod_cons, List.prod_nil, mul_one, List.map_cons, List.map_nil,
    List.length_cons, List.length_nil] at h
  change 601^6*(p*(q*(r*(s*(t*u))))) ≤
    600^6*((p+1)*((q+1)*((r+1)*((s+1)*((t+1)*(u+1)))))) at h
  simp only [mul_assoc] at small
  omega

/-- The squarefree tail must be the full tail. If any exponent were
larger, dropping the extras would yield a deficient proper divisor.
The mean bound on that divisor leaves no room for another factor. -/
lemma no_extra {p q r s t u a b c d e f : ℕ}
    (lo : 105 ≤ p) (pq : p < q) (qr : q < r) (rs : r < s) (st : s < t) (tu : t < u)
    (sig : sigma 1 (315*p*q*r*s*t*u) = 624*(p+1)*(q+1)*(r+1)*(s+1)*(t+1)*(u+1))
    (size : 315*p^(1+a)*q^(1+b)*r^(1+c)*s^(1+d)*t^(1+e)*u^(1+f) < 10^21)
    (hd : ∀ x ∈ (315*p^(1+a)*q^(1+b)*r^(1+c)*s^(1+d)*t^(1+e)*u^(1+f)).properDivisors,
      x.Deficient) : 315*p^(1+a)*q^(1+b)*r^(1+c)*s^(1+d)*t^(1+e)*u^(1+f) = 315*p*q*r*s*t*u := by
  let K := p^a*q^b*r^c*s^d*t^e*u^f
  have eq : 315*p^(1+a)*q^(1+b)*r^(1+c)*s^(1+d)*t^(1+e)*u^(1+f) =
      315*p*q*r*s*t*u * K := by
    unfold K
    simp only [pow_add, pow_one]
    ac_rfl
  rw [eq] at size hd ⊢
  by_cases h : a+b+c+d+e+f = 0
  · simp [K, show a = 0 by omega, show b = 0 by omega, show c = 0 by omega,
      show d = 0 by omega, show e = 0 by omega, show f = 0 by omega]
  have step : 105^(a+b+c+d+e+f) ≤ K := by
    simp only [K, pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.pow_le_pow_left lo a) (Nat.pow_le_pow_left (by omega) b))
      (Nat.pow_le_pow_left (by omega) c)) (Nat.pow_le_pow_left (by omega) d))
      (Nat.pow_le_pow_left (by omega) e)) (Nat.pow_le_pow_left (by omega) f)
  have big : 105 ≤ K := (pow_lower (by decide) (by omega)).trans step
  have pos : 0 < 315*p*q*r*s*t*u := by
    have : 0 < p := by omega
    have : 0 < q := by omega
    have : 0 < r := by omega
    have : 0 < s := by omega
    have : 0 < t := by omega
    have : 0 < u := by omega
    positivity
  have small := deficient_part hd (dvd_mul_right _ K)
    (by simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left (show 1 < K by omega) pos)
  rw [sig] at small
  simp only [← mul_assoc, show (2:ℕ)*315 = 630 by decide] at small
  have floor := Nat.mul_le_mul (Nat.mul_le_mul_left 315 (minimum small)) big
  simp only [← mul_assoc] at floor
  exact absurd (floor.trans_lt size) (by decide)

lemma residue_sound {A B E M : ℕ} (check : residue A B E) (pa : 0 < A)
    (size : A*M < 2*10^21) (dv : B ∣ E + A*M) : False := by
  let z := coeff B 90 B A 0 1
  obtain ⟨pos, cap⟩ : 0 < z*E%B ∧ z*E%B + z*A%B * (2*10^21/A) < B := check
  have upper : M ≤ 2*10^21/A := (Nat.le_div_iff_mul_le pa).mpr (by rw [mul_comm]; exact size.le)
  have lt : z*E%B + z*A%B*M < B :=
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ upper) _).trans_lt cap
  have eq : z*E%B + z*A%B*M ≡ 0 [MOD B] := by
    apply ((Nat.mod_modEq (z*E) B).add ((Nat.mod_modEq (z*A) B).mul_right M)).trans
    rw [mul_assoc, ← mul_add]
    exact (dv.trans (dvd_mul_left _ z)).modEq_zero_nat
  exact lt.not_ge (Nat.le_of_dvd (by omega) (Nat.modEq_zero_iff_dvd.mp eq))

lemma forced_gcd {A B E M N : ℕ} (h : E+A*M = B*N) : Nat.gcd A B ∣ E := by
  apply (Nat.dvd_add_left ((Nat.gcd_dvd_left A B).trans (dvd_mul_right _ M))).mp
  rw [h]
  exact (Nat.gcd_dvd_right A B).trans (dvd_mul_right _ _)

lemma exclude_last {p q r s t u E : ℕ} (lo : 309 ≤ p) (pq : p < q)
    (qr : q < r) (rs : r < s) (hs : s.Prime) (g : Gates p q r s)
    (size : 315*p*q*r*s*t*u < 10^21)
    (eq : E + 630*p*q*r*s*t*u = 624*(p+1)*(q+1)*(r+1)*(s+1)*(t+1)*(u+1))
    (h : lastTest p q r E) : False := by
  have eq3 : E+630*p*q*r*(s*(t*u)) = 624*(p+1)*(q+1)*(r+1)*((s+1)*((t+1)*(u+1))) := by
    simpa only [mul_assoc] using eq
  have eq4 : E+630*p*q*r*s*(t*u) = 624*(p+1)*(q+1)*(r+1)*(s+1)*((t+1)*(u+1)) := by
    simpa only [mul_assoc] using eq
  rcases h with no | ⟨cap, test⟩
  · exact no (forced_gcd eq3)
  rcases test s (later_mem hs (by omega) (g.capS cap)) rs g.g₄ with no | ok
  · exact no (forced_gcd eq4)
  have pp : 0 < p := by omega
  have qp : 0 < q := by omega
  have rp : 0 < r := by omega
  have sp : 0 < s := by omega
  apply residue_sound (M := t*u) ok (by positivity)
  · simpa only [← mul_assoc, show (2:ℕ)*315=630 by decide] using
      Nat.mul_lt_mul_of_pos_left size (by decide : 0 < 2)
  · rw [eq4]
    exact dvd_mul_right _ _

lemma missing_bit {ds : List ℕ} {E : ℕ} (he : E%12 = 6) (low : E < 4000)
    (h : (subsetBits ds).testBit E ≠ true) : (missing ds).testBit E = true := by
  simp [missing, Nat.testBit_xor, Nat.testBit_and, mask_hit he low, Bool.eq_false_iff.mpr h]

lemma small_cover {p q r s t u E : ℕ} (lo : 309 ≤ p) (pq : p < q) (qr : q < r)
    (rs : r < s) (hr : r.Prime) (hs : s.Prime) (g : Gates p q r s) (good : Good p q)
    (c : Factors p q r s t u) (size : 315*p*q*r*s*t*u < 10^21)
    (eq : E + 630*p*q*r*s*t*u = 624*(p+1)*(q+1)*(r+1)*(s+1)*(t+1)*(u+1))
    (he : E%12 = 6) (low : E < 4000) :
    ∃ v ⊆ (315*p*q*r).divisors, ∑ i ∈ v, i = E := by
  have hd : ∀ x ∈ r :: start p q, x ∣ 315*p*q*r := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact dvd_mul_left _ _
    exact ((starter good).2 x hx).trans (dvd_mul_right _ _)
  have nd : (r :: start p q).Nodup := List.nodup_cons.mpr
    ⟨fun h => hr.coprime_iff_not_dvd.mp c.cr ((starter good).2 r h), (starter good).1⟩
  have bit : (subsetBits (r :: start p q)).testBit E = true := by
    by_contra no
    have no' : (subsetBits (start p q)).testBit E ≠ true := by
      intro yes
      apply no
      simp [subsetBits, bitsStep, Nat.testBit_or, yes]
    rcases low_check p g.mp q g.mq pq g.g₂ with full | ⟨cap,test⟩
    · have h := missing_bit he low no'
      simp [full] at h
    have hit := scan_sound (test r (later_mem hr (by omega) (g.capR cap)) qr g.g₃)
      (missing_bit he low no)
    exact exclude_last lo pq qr rs hs g size eq (of_decide_eq_true hit)
  obtain ⟨v,hv,eqv⟩ := testBit_subsetBits nd bit
  have pp : 0 < p := by omega
  have qp : 0 < q := by omega
  have rp : 0 < r := hr.pos
  exact ⟨v, hv.trans (sub_seed (by positivity) hd), eqv⟩

lemma widen {m n L U : ℕ} (pn : 0 < n) (dv : m ∣ n) (h : Covered m.divisors L U) :
    Covered n.divisors L U := by
  intro x lo hi
  obtain ⟨v,hv,ev⟩ := h x lo hi
  exact ⟨v, hv.trans (Nat.divisors_subset_of_dvd pn.ne' dv), ev⟩

/-- Once the first three primes have been used, the interval is
long enough to carry all the remaining primes without any gaps. -/
lemma carry {p q r s t u E U : ℕ} (hs : s.Prime) (ht : t.Prime) (hu : u.Prime)
    (cs : 108 ≤ s) (st : s < t)
    (c : Factors p q r s t u) (bounds : Limits r s t u) (pm : 0 < 315*p*q*r)
    (lo : 4000 ≤ E) (hi : E < 630*p*q*r*s*t)
    (startU : 87500000 ≤ U) (topU : 630*p*q*r ≤ U*u)
    (cov : Covered (315*p*q*r).divisors 4000 U) :
    ∃ v ⊆ (315*p*q*r*s*t*u).divisors, ∑ i ∈ v, i = E := by
  have roomS : (s+1)*4000 ≤ U :=
    (Nat.mul_le_mul_right 4000 bounds.capS).trans (by omega)
  have roomT : (t+1)*4000 ≤ U*s :=
    (Nat.mul_le_mul_right 4000 bounds.capT).trans
      (le_trans (by decide) (Nat.mul_le_mul startU cs))
  have roomU : (u+1)*4000 ≤ U*s*t :=
    (Nat.mul_le_mul_right 4000 bounds.capU).trans
      (le_trans (by decide) (Nat.mul_le_mul (Nat.mul_le_mul startU cs) (show 109 ≤ t by omega)))
  have cm := extend pm hs c.cs (by decide) roomS cov
  have cn := extend (Nat.mul_pos pm hs.pos) ht c.ct (by decide) roomT cm
  have last := extend (Nat.mul_pos (Nat.mul_pos pm hs.pos) ht.pos) hu c.cu (by decide) roomU cn
  apply last E lo
  exact hi.le.trans ((Nat.mul_le_mul_right t (Nat.mul_le_mul_right s topU)).trans
    (le_of_eq (by ac_rfl)))

lemma cover_all {p q r s t u E : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (ht : t.Prime) (hu : u.Prime)
    (lo : 105 ≤ p) (pq : p < q) (qr : q < r) (rs : r < s) (st : s < t) (tu : t < u)
    (c : Factors p q r s t u) (size : 315*p*q*r*s*t*u < 10^21)
    (eq : E + 630*p*q*r*s*t*u = 624*(p+1)*(q+1)*(r+1)*(s+1)*(t+1)*(u+1))
    (ab : 630*p*q*r*s*t*u < 624*(p+1)*(q+1)*(r+1)*(s+1)*(t+1)*(u+1))
    (he : E%12 = 6) (hi : E < 630*p*q*r*s*t) :
    ∃ v ⊆ (315*p*q*r*s*t*u).divisors, ∑ i ∈ v, i = E := by
  have bd := limits lo pq qr rs st tu size
  have pm := Nat.mul_pos (by decide : 0 < 315) hp.pos
  have pmq := Nat.mul_pos pm hq.pos
  have pmr := Nat.mul_pos pmq hr.pos
  have pn := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos pmr hs.pos) ht.pos) hu.pos
  have dv : 315*p*q*r ∣ 315*p*q*r*s*t*u :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ s) t) u
  by_cases single : p < 309
  · have cv := first_cover hp lo single
    have roomQ : (q+1)*3 ≤ 300*p :=
      (Nat.mul_le_mul_right 3 (qr.trans bd.capR)).trans (by omega)
    have roomR : (r+1)*3 ≤ 300*p*q :=
      (Nat.mul_le_mul_right 3 bd.capR).trans
        (le_trans (by decide) (Nat.mul_le_mul (Nat.mul_le_mul_left 300 lo) (lo.trans pq.le)))
    have cv' := extend pmq hr c.cr (by decide) roomR (extend pm hq c.cq (by decide) roomQ cv)
    have width : 87500000 ≤ 300*p*q*r :=
      le_trans (by decide) (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 300 lo)
        (lo.trans pq.le)) (show 105 ≤ r by omega))
    by_cases small : E < 4000
    · exact widen pn dv cv' E (by omega) (by omega)
    have topU : 630*p*q*r ≤ 300*p*q*r*u := by
      apply (Nat.mul_le_mul_right r (Nat.mul_le_mul_right q
        (Nat.mul_le_mul_right p (show 630 ≤ 300*u by omega)))).trans
      exact le_of_eq (by ac_rfl)
    exact carry hs ht hu (by omega) st c bd pmr (by omega) hi width topU
      (fun x l h => cv' x (by omega) h)
  have lp : 309 ≤ p := by omega
  have g := gates hp hq lp pq qr rs st tu ab
  have good : Good p q :=
    ⟨nd_seed hp.one_lt pq c.cp (base_coprime hq (by omega)), pair_check p g.mp q g.mq pq g.g₂⟩
  by_cases small : E < 4000
  · obtain ⟨v,hv,ev⟩ := small_cover lp pq qr rs hr hs g good c size eq he small
    exact ⟨v, hv.trans (Nat.divisors_subset_of_dvd pn.ne' dv), ev⟩
  have room : 8*r+4000 ≤ 3*p*q := by
    have h := Nat.mul_le_mul (Nat.mul_le_mul_left 3 lp) (lp.trans pq.le)
    have := bd.capR
    omega
  have cv := cover_pow good pmq (dvd_refl _) hr c.cr room (seed_cover good hp.pos hq.pos) 1
  simp only [pow_one] at cv
  have width : 87500000 ≤ 3*p*q*r :=
    le_trans (by decide) (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 3 lp)
      (lp.trans pq.le)) (show 309 ≤ r by omega))
  have topU : 630*p*q*r ≤ 3*p*q*r*u := by
    apply (Nat.mul_le_mul_right r (Nat.mul_le_mul_right q
      (Nat.mul_le_mul_right p (show 630 ≤ 3*u by omega)))).trans
    exact le_of_eq (by ac_rfl)
  exact carry hs ht hu (by omega) st c bd pmr (by omega) hi width topU cv

lemma six {p q r s t u a b c d e f : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (ht : t.Prime) (hu : u.Prime)
    (lo : 105 ≤ p) (pq : p < q) (qr : q < r) (rs : r < s) (st : s < t) (tu : t < u)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) (hf : 0 < f)
    (size : 315*p^a*q^b*r^c*s^d*t^e*u^f < 10^21)
    (hw : (315*p^a*q^b*r^c*s^d*t^e*u^f).Weird)
    (hdef : ∀ x ∈ (315*p^a*q^b*r^c*s^d*t^e*u^f).properDivisors, x.Deficient) : False := by
  have fac := factors hp hq hr hs ht hu lo pq qr rs st tu
  have sig := sigma_eq fac hp hq hr hs ht hu
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ a from ha)
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ b from hb)
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ c from hc)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ d from hd)
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ e from he)
  obtain ⟨f, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ f from hf)
  have simple := no_extra lo pq qr rs st tu sig size hdef
  rw [simple] at size hw hdef
  have pm := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
    (Nat.mul_pos (by decide : 0 < 315) hp.pos) hq.pos) hr.pos) hs.pos) ht.pos
  have pn := Nat.mul_pos pm hu.pos
  have small := deficient_part hdef (dvd_mul_right _ u)
    (by simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hu.one_lt pm)
  have ab : 2*(315*p*q*r*s*t*u) < sigma 1 (315*p*q*r*s*t*u) := by
    have h := hw.1
    unfold Nat.Abundant at h
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega
  let E := sigma 1 (315*p*q*r*s*t*u) - 2*(315*p*q*r*s*t*u)
  have eq : E+2*(315*p*q*r*s*t*u) = sigma 1 (315*p*q*r*s*t*u) := Nat.sub_add_cancel ab.le
  have hi : E < 2*(315*p*q*r*s*t) := by
    have z := Nat.mul_le_mul_right u small.le
    have h := eq
    rw [isMultiplicative_sigma.map_mul_of_coprime fac.cu.symm, prime_divisor_sum hu,
      mul_add, mul_one, ← mul_assoc] at h
    omega
  have below : E < 315*p*q*r*s*t*u :=
    hi.trans_le (by rw [mul_comm 2]; exact Nat.mul_le_mul_left _ hu.two_le)
  apply hw.2
  apply omit_excess pn (dvd_refl _) below eq
  rw [sig] at ab eq
  simp only [← mul_assoc, show (2:ℕ)*315 = 630 by decide] at ab eq hi
  have res : E % 12 = 6 := by
    obtain ⟨k,hk⟩ := (hp.odd_of_ne_two (by omega)).mul ((hq.odd_of_ne_two (by omega)).mul
      ((hr.odd_of_ne_two (by omega)).mul ((hs.odd_of_ne_two (by omega)).mul
        ((ht.odd_of_ne_two (by omega)).mul (hu.odd_of_ne_two (by omega))))))
    simp only [mul_assoc] at eq
    omega
  exact cover_all hp hq hr hs ht hu lo pq qr rs st tu fac size eq ab res hi

end Six105

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H3_R1.H2 := by
  intro xs ys hslots _
  obtain ⟨hx, hy, len⟩ := hslots
  obtain ⟨⟨u, i⟩, x₁, hi, hxs1, rfl⟩ := List.forall₂_cons_left_iff.mp hx
  obtain ⟨⟨v, j⟩, x₂, hj, hxs2, rfl⟩ := List.forall₂_cons_left_iff.mp hxs1
  obtain ⟨⟨w, k⟩, x₃, hk, hxs3, rfl⟩ := List.forall₂_cons_left_iff.mp hxs2
  obtain rfl := List.forall₂_nil_left_iff.mp hxs3
  obtain ⟨⟨p, a⟩, ys', rfl⟩ := List.exists_cons_of_ne_nil (show ys ≠ [] by
    intro h; simp [h] at len)
  obtain ⟨⟨q, b⟩, ys'', rfl⟩ := List.exists_cons_of_ne_nil (show ys' ≠ [] by
    intro h; simp [h] at len)
  have len' : ys''.length = 4 := by simpa using len
  obtain ⟨⟨r, c⟩, ⟨s, d⟩, ⟨t, e⟩, ⟨z, f⟩, rfl⟩ := List.length_eq_four.mp len'
  dsimp only at hi hj hk
  obtain ⟨_, rfl, _, ei⟩ := hi
  obtain ⟨_, rfl, _, ej⟩ := hj
  obtain ⟨_, rfl, _, ek⟩ := hk
  dsimp only [List.foldr] at hy
  obtain ⟨lo, _, hp, _, ha, pq, _, hq, _, hb, qr, _, hr, _, hc, rs, _, hs, _, hd,
    st, _, ht, _, he, tz, _, hz, _, hf, _⟩ := hy
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, ← ei rfl, ← ej rfl, ← ek rfl, pow_one, ← mul_assoc,
    show (3:ℕ)^2*5*7 = 315 by decide]
  exact Six105.six hp hq hr hs ht hz lo (by omega) (by omega) (by omega) (by omega) (by omega)
    ha hb hc hd he hf
