import OMAReductions.R_oeis_a254576_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Step H2 (rigid tail, omega(p-2) >= 97) of oeis-a254576.R1.H1.R1.H2.R1.H2.R1

Credit: @El-Mallakh

DRAFT (building blocks; main assembly in progress). Set n = p - 2. The
hypotheses (p prime, p % 96 = 1, Squarefree n, 3 and 5 do not divide n) force every
prime factor of n to be >= 7, and n + 1 = 3 * phi(n) is equivalent to the
exact Diophantine equation 3 * prod_{p | n} (p - 1) - prod_{p | n} p = 1.

Results banked in this file (all kernel-checked, sorry-free):

* E-1 SMOOTHNESS (omega(n) = 97 case, `smooth_le_3507`): every prime factor r
  of n satisfies r <= 3507. Route: core split (r*(3M-R) = 3M+1, D := 3M-R >= 1,
  (r-1)*D = R+1), M/R >= m96 via W's `min_at_96_smallest` cross-multiplied
  (`min_at_96_smallest_cross`), R >= 7^96, and the exact integer certificate
  `e1_cert : R96 < 7^96 * (10521*M96 - 3508*R96)`. Consequence: omega = 97
  solutions are 3507-smooth (485 admissible primes <= 3507), so any finite
  Giuga-style search is bounded.
* `f1_cert`: (3*M96 - R96) does not divide (3*M96 + 1) - the canonical
  96-smallest base admits no completion (r = 3507.946... is not an integer).
* PAIRWISE GIUGA (`pairwise_no_dvd_pred`): for p != q in n.primeFactors,
  p does not divide q - 1. (A factor q-1 = 0 mod p in the Giuga product
  would force p to divide 1.)
* INTEGRALITY (`dvd_pred_erase`): (r-1) / prod(primeFactors.erase r) + 1.
* F3 STRUCTURE (omega(n) >= 98, `two_large_factors`): n has two distinct prime
  factors > 541. Otherwise n.primeFactors = (97 smallest primes >= 7) U {ell}
  and the certificate `c97 : 3*M97 < R97` kills the equation by size.
* L1 2-ADIC RIGIDITY (`rigid_two_adic`): 3 * 2^97 divides n + 1.
* L3 PER-PRIME GIUGA SYSTEM (`giuga_dvd`): r / 3 * prod_{p != r}(p-1) + 1.
* WITNESS RIGIDITY (T62, omega = 97 branch): the small support A of a solution is
  independent in the witness graph (q -- w iff q | w - 1), by `pairwise_no_dvd_pred`
  reduced mod q. 7, 11, 13 have >= 3 witnesses in smallPrimes97 => b <= 2 impossible
  (`f3kill0/1/2`, exhaustive over all omission sets of size <= 2). A 27-edge disjoint
  matching certificate forces |A| <= 70 => b >= 27 (`matchPairs_*`); an explicit
  70-element independent set (`maxISset`) shows the bound is sharp.
* WINDOW-KILL (T63): the omega = 97 branch is DEAD. With S = A u L (A = factors
  <= 541, L = factors > 541) and O' = smallPrimes97 \ A a vertex cover (pairwise
  rigidity), the (7,11) witness case analysis gives boost(O') >= B = 1.231486...,
  hence P(S) >= m97 * B * PminU(97) = 0.36411506... > 1/3 + 1/(3*R97) while the
  equation forces P(S) = 1/3 + 1/(3*n) (`omega97_window_kill_cert`). For omega >= 98
  the same machinery caps P(L) and yields |L| >= 248 (pair bound,
  `omega98_large_cap_cert`) resp. |L| >= 845 (refined 14-clause bound B14 = 1.4127...,
  `omega98_large_cap_cert_B14`), so omega(n) >= 845; density is saturated (B* <= 1.4245
  caps any such bound at 909) and the remaining core is equation-level (Giuga system +
  exact equation on the constrained family).

Status of the final contradiction (next): omega = 97 branch: E-1 smoothness +
witness rigidity (T62) reduce to b in [27, 97] with A witness-independent and
|A| <= 70; omega >= 98 branch has F3 (>= 2 factors > 541) and the E-1-type
computation forcing those factors >= 3508; the closing step (integrality +
Giuga congruences / large-prime congruence filters / dichotomy on the
large-prime count) is being designed.

PURITY/DELETE RULE: draft of proofs/oeis-a254576.R1.H1.R1.H2.R1.H2.R1.H2.lean;
compile-iterate here with `lake env lean`; delete once the finished file is
pushed through the forkgit kit (or when superseded).
-/

namespace OMA.A254576E97

open Finset

-- ===================== base data (copied from the merged W file) =====================

/-- The 96 smallest primes >= 7; the largest is 523. -/
def smallPrimes : List ℕ :=
  [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83,
   89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167,
   173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257,
   263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353,
   359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449,
   457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523]

/-- Bset is the finset of those 96 primes. -/
def Bset : Finset ℕ := smallPrimes.toFinset

lemma nodup96 : smallPrimes.Nodup := by
  set_option maxRecDepth 8000 in
  decide +kernel

lemma card96 : Bset.card = 96 := by
  set_option maxRecDepth 8000 in
  decide +kernel

lemma bounds96 : ∀ q ∈ Bset, 7 ≤ q ∧ q ≤ 523 := by
  set_option maxRecDepth 8000 in
  decide +kernel

lemma covers96 : ∀ q < 541, 7 ≤ q → q ∉ Bset → ¬ q.Prime := by
  set_option maxRecDepth 8000 in
  decide +kernel

/-- R96 = product of the 96 smallest primes >= 7 (216 digits). -/
def R96 : ℕ := smallPrimes.prod

/-- M96 = phi(R96) = product of (p - 1) over the same 96 primes. -/
def M96 : ℕ := (smallPrimes.map (· - 1)).prod

lemma prod_Bset_id : ∏ q ∈ Bset, q = R96 := by
  rw [Bset, List.prod_toFinset _ nodup96, List.map_id']
  rfl

lemma prod_Bset_pred : ∏ q ∈ Bset, (q - 1) = M96 := by
  rw [Bset, List.prod_toFinset _ nodup96]
  rfl

lemma R96_pos : 0 < R96 := by
  have h : 0 < ∏ q ∈ Bset, q :=
    Finset.prod_pos fun q hq => by have := bounds96 q hq; omega
  rwa [prod_Bset_id] at h

/-- m96 = M96 / R96 > 1/3, cross-multiplied: R96 < 3 * M96. -/
lemma three_M96_gt_R96 : R96 < 3 * M96 := by
  set_option maxRecDepth 8000 in
  decide +kernel

/-- E-1 core certificate (all-integer form): with gap := 10521*M96 - 3508*R96 > 0,
    R96 < 7^96 * gap. This is exactly the contradiction obtained from a hypothetical
    prime factor r >= 3508 via r*(3M-R) = 3M+1, M/R >= m96 and R >= 7^96. -/
lemma e1_cert : R96 < 7 ^ 96 * (10521 * M96 - 3508 * R96) := by
  set_option maxRecDepth 8000 in
  decide +kernel

/-- F1-family kill: for q = R96 * r with r a prime outside Bset, the equation
    q + 1 = 3*phi(q) forces r * (3*M96 - R96) = 3*M96 + 1, i.e.
    r = (3*M96+1)/(3*M96-R96) ~ 3507.946..., which is not an integer. -/
lemma f1_cert : ¬ (3 * M96 - R96) ∣ (3 * M96 + 1) := by
  set_option maxRecDepth 8000 in
  decide +kernel

-- ===================== 97-base (new) =====================

/-- The 97 smallest primes >= 7; the largest is 541. -/
def smallPrimes97 : List ℕ := smallPrimes ++ [541]

def Bset97 : Finset ℕ := smallPrimes97.toFinset

lemma nodup97 : smallPrimes97.Nodup := by
  set_option maxRecDepth 8000 in
  decide +kernel

lemma card97 : Bset97.card = 97 := by
  set_option maxRecDepth 8000 in
  decide +kernel

lemma bounds97 : ∀ q ∈ Bset97, 7 ≤ q ∧ q ≤ 541 := by
  set_option maxRecDepth 8000 in
  decide +kernel

/-- Every q < 547 that is >= 7 and prime lies in Bset97 (contrapositive form). -/
lemma covers97 : ∀ q < 547, 7 ≤ q → q ∉ Bset97 → ¬ q.Prime := by
  set_option maxRecDepth 8000 in
  decide +kernel

def R97 : ℕ := smallPrimes97.prod

def M97 : ℕ := (smallPrimes97.map (· - 1)).prod

lemma prod_Bset97_id : ∏ q ∈ Bset97, q = R97 := by
  rw [Bset97, List.prod_toFinset _ nodup97, List.map_id']
  rfl

lemma prod_Bset97_pred : ∏ q ∈ Bset97, (q - 1) = M97 := by
  rw [Bset97, List.prod_toFinset _ nodup97]
  rfl

lemma R97_pos : 0 < R97 := by
  have h : 0 < ∏ q ∈ Bset97, q :=
    Finset.prod_pos fun q hq => by have := bounds97 q hq; omega
  rwa [prod_Bset97_id] at h

/-- The density cut at 97: 3 * m97 < 1 (exact integer certificate). -/
lemma c97 : 3 * M97 < R97 := by
  set_option maxRecDepth 8000 in
  decide +kernel

-- ===================== W machinery (copied from the merged file) =====================

/-- Euler product over a finset, as an exact rational. -/
lemma prod_one_sub_inv (S : Finset ℕ) (h7 : ∀ q ∈ S, 7 ≤ q) :
    ∏ q ∈ S, (1 - (q : ℚ)⁻¹) = ((∏ q ∈ S, (q - 1) : ℕ) : ℚ) / ((∏ q ∈ S, q : ℕ) : ℚ) := by
  rw [Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun q hq => ?_
  have h7 := h7 q hq
  have : (q : ℚ) ≠ 0 := by positivity
  rw [Nat.cast_sub (by omega), Nat.cast_one]
  field_simp

/-- Minimality: among all finsets T of primes >= 7 with at most 96 elements, the
    product ∏ (1 - 1/q) is smallest at Bset (the 96 smallest such primes). -/
lemma min_at_96_smallest (T : Finset ℕ) (hT : ∀ q ∈ T, q.Prime ∧ 7 ≤ q) (hc : T.card ≤ 96) :
    ∏ q ∈ Bset, (1 - (q : ℚ)⁻¹) ≤ ∏ q ∈ T, (1 - (q : ℚ)⁻¹) := by
  have g0 : ∀ q : ℕ, 7 ≤ q → (0 : ℚ) ≤ 1 - (q : ℚ)⁻¹ := fun q hq => by
    have : (q : ℚ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ q))
    linarith
  have hB : ∏ q ∈ Bset \ T, (1 - (q : ℚ)⁻¹) ≤ (1 - (541 : ℚ)⁻¹) ^ (Bset \ T).card := by
    rw [← Finset.prod_const]
    refine Finset.prod_le_prod (fun q hq => g0 q (bounds96 q (mem_sdiff.1 hq).1).1) fun q hq => ?_
    have h := bounds96 q (mem_sdiff.1 hq).1
    have : (541 : ℚ)⁻¹ ≤ (q : ℚ)⁻¹ :=
      inv_anti₀ (by exact_mod_cast (by omega : 0 < q)) (by exact_mod_cast (by omega : q ≤ 541))
    linarith
  have hTB : (1 - (541 : ℚ)⁻¹) ^ (T \ Bset).card ≤ ∏ q ∈ T \ Bset, (1 - (q : ℚ)⁻¹) := by
    rw [← Finset.prod_const]
    refine Finset.prod_le_prod (fun _ _ => by norm_num) fun q hq => ?_
    obtain ⟨hqT, hqB⟩ := mem_sdiff.1 hq
    have h541 : 541 ≤ q := by
      by_contra hlt
      exact covers96 q (by omega) (hT q hqT).2 hqB (hT q hqT).1
    have : (q : ℚ)⁻¹ ≤ (541 : ℚ)⁻¹ :=
      inv_anti₀ (by norm_num) (by exact_mod_cast h541)
    linarith
  have hcard : (T \ Bset).card ≤ (Bset \ T).card := by
    have h1 := Finset.card_sdiff_add_card_inter T Bset
    have h2 := Finset.card_sdiff_add_card_inter Bset T
    rw [Finset.inter_comm] at h2
    have := card96
    omega
  have hpow : (1 - (541 : ℚ)⁻¹) ^ (Bset \ T).card ≤ (1 - (541 : ℚ)⁻¹) ^ (T \ Bset).card :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hcard
  have hI : (0 : ℚ) ≤ ∏ q ∈ Bset ∩ T, (1 - (q : ℚ)⁻¹) :=
    Finset.prod_nonneg fun q hq => g0 q (bounds96 q (mem_inter.1 hq).1).1
  rw [← Finset.prod_inter_mul_prod_sdiff Bset T, ← Finset.prod_inter_mul_prod_sdiff T Bset,
    Finset.inter_comm T Bset]
  exact mul_le_mul_of_nonneg_left (hB.trans (hpow.trans hTB)) hI

/-- Cross-multiplied (natural-number) form of `min_at_96_smallest`:
    M96 * ∏ T q ≤ R96 * ∏ T (q - 1) for any T of primes >= 7 with card <= 96. -/
lemma min_at_96_smallest_cross (T : Finset ℕ) (hT : ∀ q ∈ T, q.Prime ∧ 7 ≤ q)
    (hc : T.card ≤ 96) :
    M96 * ∏ q ∈ T, q ≤ R96 * ∏ q ∈ T, (q - 1) := by
  have hq := min_at_96_smallest T hT hc
  have hB1 : ∏ q ∈ Bset, (1 - (q : ℚ)⁻¹) = (M96 : ℚ) / (R96 : ℚ) := by
    rw [prod_one_sub_inv Bset (fun q h => (bounds96 q h).1), prod_Bset_pred, prod_Bset_id]
  rw [hB1, prod_one_sub_inv T (fun q h => (hT q h).2)] at hq
  have hR96 : (0 : ℚ) < (R96 : ℚ) := by exact_mod_cast R96_pos
  have hprodT : (0 : ℕ) < ∏ q ∈ T, q :=
    Finset.prod_pos fun q hq => by have := (hT q hq).2; omega
  have hRT : (0 : ℚ) < ((∏ q ∈ T, q : ℕ) : ℚ) := Nat.cast_pos.mpr hprodT
  rw [div_le_div_iff₀ hR96 hRT] at hq
  have hq2 : (M96 : ℚ) * ((∏ q ∈ T, q : ℕ) : ℚ)
      ≤ (R96 : ℚ) * ((∏ q ∈ T, (q - 1) : ℕ) : ℚ) := by
    rw [mul_comm ((∏ q ∈ T, (q - 1) : ℕ) : ℚ)] at hq
    exact hq
  exact_mod_cast hq2

-- ===================== banked lemmas (kernel-checked last turn) =====================

/-- Building block: 2^card divides any product whose factors are all even. -/
lemma two_pow_dvd_prod (s : Finset ℕ) (f : ℕ → ℕ) (h : ∀ x ∈ s, 2 ∣ f x) :
    2 ^ s.card ∣ ∏ x ∈ s, f x := by
  classical
  revert h
  refine Finset.induction_on s ?base ?step
  · intro _; simp
  · intro a s ha ih h
    rw [Finset.card_insert_of_notMem ha, Finset.prod_insert ha, pow_succ]
    have h2 : 2 ∣ f a := h a (Finset.mem_insert_self a s)
    have hrest : 2 ^ s.card ∣ ∏ x ∈ s, f x :=
      ih (fun x hx => h x (Finset.mem_insert_of_mem hx))
    obtain ⟨j, hj⟩ := h2
    obtain ⟨k, hk⟩ := hrest
    use j * k
    rw [hj, hk]
    ring

/-- Bridge: for squarefree q != 0, phi(q) = prod over prime factors of (p - 1). -/
lemma phi_eq_prod_pred (q : ℕ) (hq0 : q ≠ 0) (hsq : Squarefree q) :
    q.totient = ∏ p ∈ q.primeFactors, (p - 1) := by
  have h1 := Nat.totient_mul_prod_primeFactors q
  rw [Nat.prod_primeFactors_of_squarefree hsq] at h1
  have h2 : q.totient * q = (∏ p ∈ q.primeFactors, (p - 1)) * q := by
    rw [Nat.mul_comm (∏ p ∈ q.primeFactors, (p - 1)) q]; exact h1
  exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hq0) h2

/-- L1 (2-adic rigidity): q + 1 = 3*phi(q), q odd, squarefree, omega(q) >= 97
    => 3 * 2^97 divides q + 1. (Under the step hypotheses q = p - 2 with
    p % 96 = 1 is odd, so hodd is automatic.) -/
lemma rigid_two_adic (q : ℕ) (hq0 : q ≠ 0) (hodd : q % 2 = 1) (hsq : Squarefree q)
    (hcard : 97 ≤ q.primeFactors.card) (heq : q + 1 = 3 * q.totient) :
    3 * 2 ^ 97 ∣ q + 1 := by
  have h2 : ∀ p ∈ q.primeFactors, 2 ∣ p - 1 := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hodd' : p % 2 = 1 := by
      rcases hpp.eq_two_or_odd with h2' | h2'
      · exfalso
        have hdvd : 2 ∣ q := by rw [← h2']; exact hpd
        rw [Nat.dvd_iff_mod_eq_zero] at hdvd
        omega
      · exact h2'
    exact Nat.dvd_of_mod_eq_zero (by omega)
  have h3 : 2 ^ q.primeFactors.card ∣ ∏ p ∈ q.primeFactors, (p - 1) :=
    two_pow_dvd_prod q.primeFactors (fun p => p - 1) h2
  have h4 : 2 ^ 97 ∣ ∏ p ∈ q.primeFactors, (p - 1) :=
    Nat.dvd_trans (pow_dvd_pow 2 (by omega)) h3
  rw [← phi_eq_prod_pred q hq0 hsq] at h4
  have h5 : 2 ^ 97 ∣ q + 1 := by
    rw [heq, Nat.mul_comm]
    exact h4.mul_right 3
  have h6 : 3 ∣ q + 1 := by rw [heq]; exact ⟨q.totient, rfl⟩
  have hcop : Nat.Coprime 3 (2 ^ 97) := by
    set_option maxRecDepth 8000 in
    decide
  exact hcop.mul_dvd_of_dvd_of_dvd h6 h5

/-- L3 (per-prime Giuga system, divisibility form): under q + 1 = 3*phi(q)
    with q squarefree, every prime factor r of q satisfies
    r | 3 * prod_{p in q.primeFactors, p != r} (p - 1) + 1. -/
lemma giuga_dvd (q : ℕ) (hq0 : q ≠ 0) (hsq : Squarefree q) (heq : q + 1 = 3 * q.totient)
    (r : ℕ) (hr : r ∈ q.primeFactors) :
    r ∣ 3 * ∏ p ∈ q.primeFactors.erase r, (p - 1) + 1 := by
  have hprod : ∏ p ∈ q.primeFactors, (p - 1) = (r - 1) * ∏ p ∈ q.primeFactors.erase r, (p - 1) :=
    (Finset.mul_prod_erase q.primeFactors (fun p => p - 1) hr).symm
  have hphi : q.totient = (r - 1) * ∏ p ∈ q.primeFactors.erase r, (p - 1) := by
    rw [phi_eq_prod_pred q hq0 hsq, hprod]
  have hr2 : 2 ≤ r := (Nat.prime_of_mem_primeFactors hr).two_le
  set P := ∏ p ∈ q.primeFactors.erase r, (p - 1) with hPdef
  have heq' : q + 1 = 3 * ((r - 1) * P) := by rw [heq, hphi]
  have hdist : 3 * ((r - 1) * P) = 3 * r * P - 3 * P := by
    calc 3 * ((r - 1) * P) = (3 * (r - 1)) * P := by ring
      _ = (3 * r - 3) * P := by rw [show 3 * (r - 1) = 3 * r - 3 by omega]
      _ = 3 * r * P - 3 * P := Nat.sub_mul (3 * r) 3 P
  have hsum : q + 1 + 3 * P = 3 * r * P := by omega
  have hd1 : r ∣ q := Nat.dvd_of_mem_primeFactors hr
  obtain ⟨k, hk⟩ := hd1
  have hC : r * (3 * P) = r * k + 1 + 3 * P := by
    calc r * (3 * P) = 3 * r * P := by ring
      _ = q + 1 + 3 * P := hsum.symm
      _ = r * k + 1 + 3 * P := by rw [hk]
  have hle : k ≤ 3 * P := by
    by_contra hlt
    have hlt' : 3 * P < k := by omega
    have hrpos : 0 < r := by omega
    have h1 : r * (3 * P) < r * k := Nat.mul_lt_mul_of_pos_left hlt' hrpos
    omega
  have h2 : r * (3 * P - k) + r * k = r * (3 * P) := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hle]
  have h3 : r * (3 * P - k) = 1 + 3 * P := by omega
  exact ⟨3 * P - k, by rw [h3]; omega⟩

-- ===================== new: structural lemmas =====================

/-- Under the step hypotheses every prime factor of n = p - 2 is >= 7. -/
lemma factors_ge_7 (n : ℕ) (hodd : n % 2 = 1) (h3 : ¬ 3 ∣ n) (h5 : ¬ 5 ∣ n) :
    ∀ q ∈ n.primeFactors, 7 ≤ q := by
  intro q hq
  have hqp := Nat.prime_of_mem_primeFactors hq
  have hqd := Nat.dvd_of_mem_primeFactors hq
  by_contra hlt
  have hq7 : q < 7 := by omega
  have h2 := hqp.two_le
  interval_cases q
  · rw [Nat.dvd_iff_mod_eq_zero] at hqd
    omega
  · exact h3 hqd
  · exact absurd hqp (by norm_num)
  · exact h5 hqd
  · exact absurd hqp (by norm_num)

/-- The core equation split. With B := primeFactors.erase r, R := ∏ B,
    M := ∏_{p in B} (p - 1), the equation n + 1 = 3 * phi(n) gives
    r * (3M - R) = 3M + 1, the integer 3M - R is >= 1, and
    (r - 1) * (3M - R) = R + 1. -/
lemma core_split (n : ℕ) (hn0 : n ≠ 0) (hsq : Squarefree n) (heq : n + 1 = 3 * n.totient)
    (r : ℕ) (hr : r ∈ n.primeFactors) :
    r * (3 * (∏ q ∈ n.primeFactors.erase r, (q - 1)) - (∏ q ∈ n.primeFactors.erase r, q)) =
        3 * (∏ q ∈ n.primeFactors.erase r, (q - 1)) + 1 ∧
      1 ≤ 3 * (∏ q ∈ n.primeFactors.erase r, (q - 1)) - (∏ q ∈ n.primeFactors.erase r, q) ∧
      (r - 1) * (3 * (∏ q ∈ n.primeFactors.erase r, (q - 1)) - (∏ q ∈ n.primeFactors.erase r, q)) =
        (∏ q ∈ n.primeFactors.erase r, q) + 1 := by
  set B := n.primeFactors.erase r with hBdef
  set R := ∏ q ∈ B, q with hRdef
  set M := ∏ q ∈ B, (q - 1) with hMdef
  have hr1 : 1 ≤ r := by
    have := (Nat.prime_of_mem_primeFactors hr).two_le
    omega
  have hRpos : 0 < R :=
    Finset.prod_pos fun q hq => by
      have := (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq)).two_le
      omega
  -- erase-r products equal R and M (B is definitionally the erase)
  have hR3 : ∏ q ∈ n.primeFactors.erase r, q = R := hRdef.symm
  have hM3 : ∏ p ∈ n.primeFactors.erase r, (p - 1) = M := hMdef.symm
  -- n = R * r
  have hnr : n = R * r := by
    have h1 : ∏ q ∈ n.primeFactors, q = n := Nat.prod_primeFactors_of_squarefree hsq
    have h2 : ∏ q ∈ n.primeFactors, q = r * ∏ q ∈ n.primeFactors.erase r, q := by
      have := (Finset.mul_prod_erase n.primeFactors id hr).symm
      simpa using this
    calc n = ∏ q ∈ n.primeFactors, q := h1.symm
      _ = r * ∏ q ∈ n.primeFactors.erase r, q := h2
      _ = r * R := by rw [hR3]
      _ = R * r := Nat.mul_comm r R
  -- phi(n) = M * (r - 1)
  have hphi : n.totient = M * (r - 1) := by
    rw [phi_eq_prod_pred n hn0 hsq]
    have h1 : ∏ p ∈ n.primeFactors, (p - 1)
        = (r - 1) * ∏ p ∈ n.primeFactors.erase r, (p - 1) :=
      (Finset.mul_prod_erase n.primeFactors (fun p => p - 1) hr).symm
    rw [h1, hM3]
    ring
  -- the equation, split
  have h1 : R * r + 1 = 3 * (M * (r - 1)) := by
    have h2 : n + 1 = 3 * (M * (r - 1)) := by rw [← hphi]; exact heq
    have h3 : n + 1 = R * r + 1 := by rw [hnr]
    omega
  -- R < 3 * M (else the split equation fails by size)
  have hRlt : R < 3 * M := by
    by_contra hge
    push_neg at hge
    have h1n : R * r + 1 = (3 * M) * (r - 1) := by
      have : 3 * (M * (r - 1)) = (3 * M) * (r - 1) := by ring
      omega
    have h2 : (3 * M) * (r - 1) ≤ R * (r - 1) := Nat.mul_le_mul hge le_rfl
    have h3 : R * (r - 1) = R * r - R := by rw [Nat.mul_sub, Nat.mul_one]
    omega
  have hD : 1 ≤ 3 * M - R := by omega
  -- the three claims
  have heq' : r * (3 * M - R) = 3 * M + 1 := by
    set D := 3 * M - R with hDdef
    have h3M : R + D = 3 * M := by rw [hDdef]; omega
    have h1n : R * r + 1 = (3 * M) * (r - 1) := by
      have : 3 * (M * (r - 1)) = (3 * M) * (r - 1) := by ring
      omega
    have h1' : R * r + 1 = (R + D) * (r - 1) := by rw [h3M]; exact h1n
    have h2 : (R + D) * (r - 1) = R * r + D * r - R - D := by
      have hr1 : 1 ≤ r := by omega
      rw [Nat.mul_sub, Nat.add_mul, Nat.mul_one]
      omega
    rw [h2] at h1'
    have h3 : D * r = D + R + 1 := by omega
    have h4 : r * D = D * r := Nat.mul_comm r D
    omega
  have hdvd : (r - 1) * (3 * M - R) = R + 1 := by
    set D := 3 * M - R with hDdef
    have h5 : D * r = 3 * M + 1 := by
      have h := heq'
      rw [Nat.mul_comm] at h
      exact h
    have h6 : (r - 1) * D = D * r - D := by
      rw [Nat.sub_mul, Nat.one_mul, Nat.mul_comm r D]
    omega
  exact ⟨heq', hD, hdvd⟩

/-- E-1 SMOOTHNESS (omega(n) = 97 case): every prime factor of n is <= 3507. -/
theorem smooth_le_3507 (n : ℕ) (hn0 : n ≠ 0) (hsq : Squarefree n)
    (h7 : ∀ q ∈ n.primeFactors, 7 ≤ q) (hcard : n.primeFactors.card = 97)
    (heq : n + 1 = 3 * n.totient) (r : ℕ) (hr : r ∈ n.primeFactors) :
    r ≤ 3507 := by
  obtain ⟨heq', hD, _⟩ := core_split n hn0 hsq heq r hr
  set R := ∏ q ∈ n.primeFactors.erase r, q with hRdef
  set M := ∏ q ∈ n.primeFactors.erase r, (q - 1) with hMdef
  -- erase r has card 96; cross-multiplied ratio bound M96 * R <= R96 * M
  have hBr : (n.primeFactors.erase r).card = 96 := by
    rw [Finset.card_erase_of_mem hr]; omega
  have hB7 : ∀ q ∈ n.primeFactors.erase r, 7 ≤ q :=
    fun q hq => h7 q (Finset.mem_of_mem_erase hq)
  have hBp : ∀ q ∈ n.primeFactors.erase r, q.Prime :=
    fun q hq => Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq)
  have hratio : M96 * R ≤ R96 * M :=
    min_at_96_smallest_cross _ (fun q hq => ⟨hBp q hq, hB7 q hq⟩) (by omega)
  -- R >= 7^96
  have hR : 7 ^ 96 ≤ R := by
    have h2 : 7 ^ (n.primeFactors.erase r).card ≤ ∏ q ∈ n.primeFactors.erase r, q := by
      rw [← prod_const]
      exact prod_le_prod' fun q hq => hB7 q hq
    rwa [hBr, ← hRdef] at h2
  -- gap >= 1
  have hgap : 1 ≤ 10521 * M96 - 3508 * R96 := by
    by_contra h
    push_neg at h
    have h3 : 10521 * M96 - 3508 * R96 = 0 := by omega
    have h4 : 7 ^ 96 * (10521 * M96 - 3508 * R96) = 0 := by rw [h3, Nat.mul_zero]
    have := e1_cert
    omega
  by_contra hbig
  push_neg at hbig  -- 3507 < r
  -- 3508 * (3M - R) <= r * (3M - R) = 3M + 1  =>  10521 * M <= 3508 * R + 1
  have h2 : 3508 * (3 * M - R) ≤ r * (3 * M - R) :=
    Nat.mul_le_mul (by omega) le_rfl
  rw [heq'] at h2
  have h3 : 3508 * (3 * M - R) = 10524 * M - 3508 * R := by
    rw [Nat.mul_sub]
    ring
  rw [h3] at h2
  have h4 : 10521 * M ≤ 3508 * R + 1 := by
    ring_nf at h2
    omega
  -- combine with hratio: 10521 * M96 * R <= R96 * (3508 * R + 1)
  have h7 : 10521 * M96 * R ≤ R96 * (3508 * R + 1) := by
    calc 10521 * M96 * R = 10521 * (M96 * R) := by ring
      _ ≤ 10521 * (R96 * M) := Nat.mul_le_mul le_rfl hratio
      _ = 10521 * M * R96 := by ring
      _ ≤ (3508 * R + 1) * R96 := Nat.mul_le_mul h4 le_rfl
      _ = R96 * (3508 * R + 1) := by ring
  -- so (10521*M96 - 3508*R96) * R <= R96 ...
  have h8 : (10521 * M96 - 3508 * R96) * R ≤ R96 := by
    have h9 : (10521 * M96 - 3508 * R96) * R
        = 10521 * M96 * R - 3508 * R96 * R := by
      rw [Nat.sub_mul]
    rw [h9]
    have h10 : R96 * (3508 * R + 1) = 3508 * R96 * R + R96 := by ring
    rw [h10] at h7
    omega
  -- ... but R >= 7^96 and gap >= 1 contradict e1_cert : R96 < 7^96 * gap
  have h11 : 7 ^ 96 * (10521 * M96 - 3508 * R96)
      ≤ (10521 * M96 - 3508 * R96) * R := by
    have h12 := Nat.mul_le_mul hR
      (le_rfl : 10521 * M96 - 3508 * R96 ≤ 10521 * M96 - 3508 * R96)
    rwa [Nat.mul_comm R (10521 * M96 - 3508 * R96)] at h12
  have := e1_cert
  omega

/-- PAIRWISE GIUGA: for distinct prime factors p, q of n, p does not divide q - 1.
    (Otherwise the Giuga product for p would vanish mod p, forcing p ∣ 1.) -/
lemma pairwise_no_dvd_pred (n : ℕ) (hn0 : n ≠ 0) (hsq : Squarefree n)
    (heq : n + 1 = 3 * n.totient) (p q : ℕ)
    (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors) (hne : p ≠ q) :
    ¬ p ∣ q - 1 := by
  intro h
  have hq' : q ∈ n.primeFactors.erase p := Finset.mem_erase.mpr ⟨Ne.symm hne, hq⟩
  have h1 : (q - 1) ∣ ∏ p' ∈ n.primeFactors.erase p, (p' - 1) :=
    Finset.dvd_prod_of_mem (fun p' => p' - 1) hq'
  have h2 : p ∣ ∏ p' ∈ n.primeFactors.erase p, (p' - 1) := Nat.dvd_trans h h1
  have h3 : p ∣ 3 * ∏ p' ∈ n.primeFactors.erase p, (p' - 1) :=
    Nat.dvd_trans h2 (Nat.dvd_mul_left _ _)
  have h4 := giuga_dvd n hn0 hsq heq p hp
  have h5 : p ∣ 1 := by
    obtain ⟨k, hk⟩ := h4
    obtain ⟨j, hj⟩ := h3
    have hkle : j < k := by
      by_contra hge
      push_neg at hge
      have : p * k ≤ p * j := Nat.mul_le_mul_left _ hge
      omega
    use k - j
    have : p * (k - j) = p * k - p * j := by rw [Nat.mul_sub]
    omega
  have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
  have : p ≤ 1 := Nat.le_of_dvd (by norm_num) h5
  omega

/-- INTEGRALITY: (r - 1) divides prod(primeFactors.erase r) + 1. -/
lemma dvd_pred_erase (n : ℕ) (hn0 : n ≠ 0) (hsq : Squarefree n)
    (heq : n + 1 = 3 * n.totient) (r : ℕ) (hr : r ∈ n.primeFactors) :
    (r - 1) ∣ (∏ q ∈ n.primeFactors.erase r, q) + 1 := by
  obtain ⟨_, _, hdvd⟩ := core_split n hn0 hsq heq r hr
  exact ⟨3 * (∏ q ∈ n.primeFactors.erase r, (q - 1))
      - (∏ q ∈ n.primeFactors.erase r, q), by omega⟩

/-- F3 STRUCTURE (omega(n) >= 98): n has two distinct prime factors > 541.
    Otherwise primeFactors = (97 smallest primes >= 7) ∪ {ell}, and the
    certificate c97 : 3 * M97 < R97 kills the equation by size. -/
lemma two_large_factors (n : ℕ) (hn0 : n ≠ 0) (hsq : Squarefree n)
    (hodd : n % 2 = 1) (h3 : ¬ 3 ∣ n) (h5 : ¬ 5 ∣ n)
    (heq : n + 1 = 3 * n.totient) (hcard : 98 ≤ n.primeFactors.card) :
    ∃ a ∈ n.primeFactors, ∃ b ∈ n.primeFactors, a ≠ b ∧ 541 < a ∧ 541 < b := by
  by_contra hno
  set T := n.primeFactors \ Bset97 with hTdef
  -- T has at most one element (else two distinct large factors)
  have hT1 : T.card ≤ 1 := by
    by_contra h2
    push_neg at h2
    have hne0 : T.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨a, ha⟩ := hne0
    have hae : (T.erase a).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem ha]
      omega
    obtain ⟨b, hb⟩ := hae
    have hbT : b ∈ T := Finset.mem_of_mem_erase hb
    have hne_ba : b ≠ a := (Finset.mem_erase.mp hb).1
    have haS : a ∈ n.primeFactors := (Finset.mem_sdiff.mp ha).1
    have haB : a ∉ Bset97 := (Finset.mem_sdiff.mp ha).2
    have hbS : b ∈ n.primeFactors := (Finset.mem_sdiff.mp hbT).1
    have hbB : b ∉ Bset97 := (Finset.mem_sdiff.mp hbT).2
    have ha7 : 7 ≤ a := factors_ge_7 n hodd h3 h5 a haS
    have haP : a.Prime := Nat.prime_of_mem_primeFactors haS
    have ha541 : 541 < a := by
      by_contra hlt
      push_neg at hlt
      exact absurd haP (covers97 a (by omega) ha7 haB)
    have hb7 : 7 ≤ b := factors_ge_7 n hodd h3 h5 b hbS
    have hb541 : 541 < b := by
      by_contra hlt
      push_neg at hlt
      exact absurd (Nat.prime_of_mem_primeFactors hbS) (covers97 b (by omega) hb7 hbB)
    exact hno ⟨a, haS, b, hbS, Ne.symm hne_ba, ha541, hb541⟩
  -- counting: card <= 98, hence = 98; pf ∩ Bset97 = Bset97; T = {ell}
  have hsplit : n.primeFactors.card ≤ (n.primeFactors ∩ Bset97).card + T.card := by
    have hun : n.primeFactors ∩ Bset97 ∪ T = n.primeFactors := by
      rw [hTdef]
      ext q
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      constructor
      · rintro (⟨hqS, -⟩ | ⟨hqS, -⟩)
        · exact hqS
        · exact hqS
      · intro hqS
        by_cases hqB : q ∈ Bset97
        · exact Or.inl ⟨hqS, hqB⟩
        · exact Or.inr ⟨hqS, hqB⟩
    have := Finset.card_union_le (n.primeFactors ∩ Bset97) T
    rw [hun] at this
    exact this
  have hI97 : (n.primeFactors ∩ Bset97).card ≤ 97 := by
    rw [← card97]
    exact Finset.card_le_card Finset.inter_subset_right
  have hle : n.primeFactors.card ≤ 98 := by omega
  have hce : n.primeFactors.card = 98 := by omega
  have hIge : 97 ≤ (n.primeFactors ∩ Bset97).card := by omega
  have hsub : n.primeFactors ∩ Bset97 = Bset97 :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by have := card97; omega)
  have hBS : Bset97 ⊆ n.primeFactors := by
    rw [← hsub]
    exact Finset.inter_subset_left
  have hTcard : T.card = 1 := by omega
  obtain ⟨ℓ, hℓ⟩ := Finset.card_eq_one.mp hTcard
  have hℓT : ℓ ∈ T := by rw [hℓ]; exact Finset.mem_singleton_self ℓ
  have hℓS : ℓ ∈ n.primeFactors := (Finset.mem_sdiff.mp hℓT).1
  have hℓB : ℓ ∉ Bset97 := (Finset.mem_sdiff.mp hℓT).2
  have hℓ7 : 7 ≤ ℓ := factors_ge_7 n hodd h3 h5 ℓ hℓS
  have hℓP : ℓ.Prime := Nat.prime_of_mem_primeFactors hℓS
  have hℓ541 : 541 < ℓ := by
    by_contra hlt
    push_neg at hlt
    exact absurd hℓP (covers97 ℓ (by omega) hℓ7 hℓB)
  -- product splits over pf = Bset97 ∪ {ell}
  have hSpl : n.primeFactors = Bset97 ∪ {ℓ} := by
    ext q
    simp only [Finset.mem_union, Finset.mem_singleton]
    constructor
    · intro hqS
      by_cases hqB : q ∈ Bset97
      · exact Or.inl hqB
      · have : q ∈ T := Finset.mem_sdiff.mpr ⟨hqS, hqB⟩
        rw [hℓ] at this
        exact Or.inr (Finset.mem_singleton.mp this)
    · intro h
      rcases h with hqB | hqℓ
      · exact hBS hqB
      · rw [hqℓ]
        exact hℓS
  have h2 : ∏ q ∈ n.primeFactors, q = R97 * ℓ := by
    rw [hSpl]
    rw [Finset.prod_union (Finset.disjoint_singleton_right.mpr hℓB), Finset.prod_singleton,
      prod_Bset97_id]
  have hphi : n.totient = M97 * (ℓ - 1) := by
    rw [phi_eq_prod_pred n hn0 hsq]
    have h2 : ∏ q ∈ n.primeFactors, (q - 1) = (∏ q ∈ Bset97, (q - 1)) * (ℓ - 1) := by
      rw [hSpl]
      rw [Finset.prod_union (Finset.disjoint_singleton_right.mpr hℓB), Finset.prod_singleton]
    rw [h2, prod_Bset97_pred]
  -- the equation: R97 * ell + 1 = 3 * M97 * (ell - 1), impossible since 3*M97 < R97
  have h1 : ∏ q ∈ n.primeFactors, q = n := Nat.prod_primeFactors_of_squarefree hsq
  have h3 : R97 * ℓ + 1 = 3 * (M97 * (ℓ - 1)) := by
    have h4 : n + 1 = 3 * (M97 * (ℓ - 1)) := by rw [← hphi]; exact heq
    have h5 : n = R97 * ℓ := by rw [← h1, h2]
    omega
  have hpos : 0 < ℓ - 1 := by omega
  have h4 : 3 * (M97 * (ℓ - 1)) < R97 * (ℓ - 1) := by
    have h := Nat.mul_lt_mul_of_pos_right c97 hpos
    rwa [show 3 * (M97 * (ℓ - 1)) = 3 * M97 * (ℓ - 1) by ring]
  have h5 : R97 * (ℓ - 1) < R97 * ℓ + 1 := by
    have : R97 * (ℓ - 1) = R97 * ℓ - R97 := by rw [Nat.mul_sub, Nat.mul_one]
    omega
  omega

-- ===================== NEXT (main assembly) =====================
--
-- theorem main_H2 : OMA.R_oeis_a254576_R1_H1_R1_H2_R1_H2_R1.H2  (then
-- `theorem OMA.solution : ... := OMA.A254576E97.main_H2`).
--
-- Setup: p prime, p % 96 = 1 (so n := p - 2 is odd, n % 96 = 95), Squarefree n,
-- ¬ 3 ∣ n, ¬ 5 ∣ n, 97 ≤ ω(n); assume heq : n + 1 = 3 * φ(n) for contradiction.
-- factors_ge_7 gives all prime factors >= 7; hbig : 7^97 ≤ n.
--
-- Branch omega(n) = 97: smooth_le_3507 bounds every prime factor by 3507
-- (486 admissible primes in [7,3507]; note: 486, not 485 as earlier comments said).
-- Let b = |{q in primeFactors : q > 541}|.
--   b = 0: primeFactors = smallPrimes97 => c97 (3*M97 < R97) contradicts phi/n > 1/3. BANKED.
--   b = 1: support = (smallPrimes97.erase qo) u {r}, r in (541,3507]. ELIMINATED by
--          the b1_elim certificate below (exhaustive; 0 survivors of the necessary
--          conditions F1 window / F2 r | 3M_A+1 / F3 small-prime congruences / F4 exact).
--          For qo = 541 the window floor is exactly 3508 (> smoothness bound): window alone kills.
--   b = 2 (and b = 0, 1 once more): ELIMINATED by pairwise-Giuga witness rigidity
--          (T62 section below): f3kill0/f3kill1/f3kill2 - exhaustive over all omission
--          sets of size <= 2; 7, 11, 13 have >= 3 witnesses each, so at least one of
--          them stays in the support together with one of its witnesses (violating
--          pairwise_no_dvd_pred).
--   b >= 3: the small support A is witness-INDEPENDENT (no q | w - 1 inside A);
--          matchPairs (27 disjoint witness edges) certifies |A| <= 70, hence b >= 27.
--          OPEN CORE: b in [27, 97]; A an independent subset of smallPrimes97 with
--          |A| = 97 - b <= 70; every large prime r satisfies r =/= 1 (mod q) for all
--          q in A (pairwise Giuga); plus the window and the exact equation.
--
-- Branch omega(n) >= 98: two_large_factors gives a, b ∈ primeFactors, a ≠ b,
-- both > 541. E-1-type computation (core_split + min_at_96_smallest_cross +
-- e1_cert constants) should force those large factors >= 3508; then the
-- integrality relation (r-1) ∣ R+1 with r <= bound, or a count/density
-- dichotomy on the number of large factors, closes the case.

-- ===================== T61: b=1 elimination certificate (omega=97 branch) =====================
-- For omega(n) = 97 with smoothness (smooth_le_3507: every prime factor <= 3507), write
-- S = n.primeFactors and split on the large primes (> 541). If exactly one large prime r
-- is present, the other 96 factors form a 96-subset of the 97 primes in [7,541], i.e.
-- S = (smallPrimes97.erase qo) u {r} for a unique omitted qo. The four conditions below
-- are each NECESSARY consequences of heq : n + 1 = 3 * phi(n) (F1: phi(S)/S = 1/3 + 1/(3n)
-- > 1/3; F2 and F3: the core_split identity r * D = 3M + 1 reduced mod r and mod q; F4:
-- the equation itself). The exhaustive check below shows NO (qo, r) pair in the full grid
-- satisfies all four, so the b=1 subcase is impossible. r ranges over ALL integers in
-- [542, 3507] (a superset of the primes in (541, 3507]; no primality test needed).
-- Cross-validated by an independent Python search (search_b1_t61.py, turn 61):
-- 97 omissions x 389 prime candidates: 33114 window-pass, 20 pass F2 (r | 3M_A+1),
-- 0 pass F3, 0 pass F4. The window floor for qo = 541 is exactly 3508.

/-- Candidate values for the unique large prime factor: every integer in [542, 3507]
(2966 values; superset of the primes in (541, 3507]). -/
def b1Range : List ℕ := (List.range 2966).map (fun i => 542 + i)

/-- For one omitted small prime qo: `true` iff every r in b1Range fails at least one of
the four necessary conditions (i.e. r is eliminated). Let A = smallPrimes97.erase qo,
M_A = prod (q-1) over A, R_A = prod A over A, T = 3*M_A, D = T - R_A (> 0 since
phi(A)/A >= m_96 > 1/3 for any 96-subset of primes >= 7).
F1 window: r * D > T.   F2: r | T + 1.   F3: for all q in A, q | 3*(M_A/(q-1))*(r-1) + 1.
F4 exact: R_A * r + 1 = T * (r - 1).
The if-nesting evaluates each condition only when the previous passed. -/
def b1CheckOmit (qo : ℕ) : Bool :=
  let A := smallPrimes97.filter (fun q => q != qo)
  let M_A := (A.map (fun q => q - 1)).prod
  let R_A := A.prod
  let T := 3 * M_A
  let D := T - R_A
  b1Range.all fun r =>
    if r * D > T then
      if (T + 1) % r == 0 then
        if A.all fun q => (3 * (M_A / (q - 1)) * (r - 1) + 1) % q == 0 then
          if R_A * r + 1 == T * (r - 1) then false else true
        else true
      else true
    else true

/-- Certificate: the grid of all 97 omissions x 2966 candidate values is fully
eliminated. Consequence (with smooth_le_3507 + c97): omega(n) = 97 forces
at least 2 prime factors > 541 (strengthened to b >= 27 by the T62 matching
certificate below). -/
theorem b1_elim : (smallPrimes97.map b1CheckOmit).all id = true := by
  set_option maxRecDepth 800000 in
  decide +kernel

-- ===================== T62: pairwise-Giuga witness rigidity (omega=97 branch) =====================
-- Let n be a hypothetical solution with omega(n) = 97, smoothness (smooth_le_3507) and
-- heq : n + 1 = 3 * phi(n). Write S = n.primeFactors, A = S ∩ smallPrimes97 (the small
-- support, |A| = 97 - b where b = |{q in S : q > 541}|) and L = smallPrimes97 \ A
-- (omitted small primes, |L| = b). Call w a WITNESS of q if w in smallPrimes97,
-- w != q and q | w - 1 (equivalently w % q == 1). If q, w are both in A, reduce heq
-- modulo q: q | n gives n = 0 mod q, and phi(n) = (q-1) * K * prod(r-1) with q | K
-- (the factor w - 1 appears since w in A), so phi(n) = 0 mod q and heq gives
-- 1 = 0 mod q - absurd. This is pairwise_no_dvd_pred at work. Certified consequences:
-- (1) witnesses 7, 11, 13 have 15, 9, 7 elements (>= 3). If b <= 2 then at least one
--     of 7, 11, 13 lies in A (|L| = b <= 2), and its witnesses cannot all be omitted
--     (|W| >= 3 > 2), so a witness pair sits in A - contradiction. f3kill0/1/2 check
--     this exhaustively (1 + 97 + 4656 omission sets, all killed). b = 0 also dies
--     by c97 (size), b = 1 also by b1_elim (grid).
-- (2) A is independent in the witness graph. matchPairs: 27 pairwise disjoint witness
--     edges (all of the form (q, 2q+1), endpoints in smallPrimes97) force
--     |A| <= 97 - 27 = 70, i.e. b >= 27. maxISset: an explicit 70-element
--     independent set shows the bound is sharp (b = 27 is witness-feasible).
--     OPEN CORE for omega = 97: b in [27, 97].
-- Python cross-checks (turn 62): search_b2_t62.py (f3kill exhaustive), maxis_t62.py
-- (exact maxIS = 70 by branch & bound, two orders), matching_t62.py (matching 27).

/-- Witnesses of q inside smallPrimes97: w != q with w % q == 1 (i.e. q | w - 1). -/
def witnesses (q : ℕ) : List ℕ :=
  smallPrimes97.filter (fun w => w != q && w % q == 1)

theorem wit7 : witnesses 7
    = [29, 43, 71, 113, 127, 197, 211, 239, 281, 337, 379, 421, 449, 463, 491] := by
  set_option maxRecDepth 8000 in
  decide +kernel

theorem wit11 : witnesses 11 = [23, 67, 89, 199, 331, 353, 397, 419, 463] := by
  set_option maxRecDepth 8000 in
  decide +kernel

theorem wit13 : witnesses 13 = [53, 79, 131, 157, 313, 443, 521] := by
  set_option maxRecDepth 8000 in
  decide +kernel

/-- All 2-element subsets of smallPrimes97 as pairs (q1, q2) with q1 < q2 (4656 pairs). -/
def b2Pairs : List (ℕ × ℕ) :=
  smallPrimes97.flatMap fun q1 =>
    (smallPrimes97.filter (fun q2 => q1 < q2)).map (fun q2 => (q1, q2))

theorem b2Pairs_card : (b2Pairs.length == 4656) = true := by
  set_option maxRecDepth 8000 in
  decide +kernel

/-- `f3Kill L = true` iff some non-omitted q has a non-omitted witness: a
pairwise-Giuga violation inside the small support, making the configuration
impossible (heq reduced mod q gives 1 = 0). L = list of omitted small primes.
Nested `any` with early exit. -/
def f3Kill (L : List ℕ) : Bool :=
  let A := smallPrimes97.filter (fun q => !L.contains q)
  A.any fun q => (witnesses q).any fun w => !L.contains w

/-- b = 0 impossible: no omissions, 7 and 29 both in the support, 7 | 28. -/
theorem f3kill0 : f3Kill [] = true := by
  set_option maxRecDepth 8000 in
  decide +kernel

/-- b = 1 impossible: every single omission still leaves a rigid prime (7, 11 or 13)
in the support with a witness present. -/
theorem f3kill1 : (smallPrimes97.all fun qo => f3Kill [qo]) = true := by
  set_option maxRecDepth 8000 in
  decide +kernel

/-- b = 2 impossible: exhaustive over all 4656 omission pairs, zero survivors. -/
theorem f3kill2 : (b2Pairs.map (fun p => f3Kill [p.1, p.2])).all id = true := by
  set_option maxRecDepth 800000 in
  decide +kernel

/-- 27 pairwise disjoint witness edges (q, w) with w % q == 1, endpoints in
smallPrimes97 (all of the form (q, 2q+1)). Any witness-independent A omits at
least one endpoint of each pair, so |A| <= 97 - 27 = 70 and b >= 27. -/
def matchPairs : List (ℕ × ℕ) :=
  [(7, 71), (11, 199), (13, 157), (17, 103), (19, 229), (23, 139), (29, 59),
   (31, 311), (37, 149), (41, 83), (43, 431), (47, 283), (53, 107), (61, 367),
   (67, 269), (73, 293), (79, 317), (89, 179), (97, 389), (113, 227), (127, 509),
   (131, 263), (173, 347), (191, 383), (233, 467), (239, 479), (251, 503)]

theorem matchPairs_len : (matchPairs.length == 27) = true := by
  set_option maxRecDepth 8000 in
  decide +kernel

theorem matchPairs_edges :
    (matchPairs.all fun p => p.2 % p.1 == 1) = true := by
      set_option maxRecDepth 8000 in
      decide +kernel

theorem matchPairs_in :
    (matchPairs.all fun p =>
      smallPrimes97.contains p.1 && smallPrimes97.contains p.2) = true := by
  set_option maxRecDepth 8000 in
  decide +kernel

/-- The 54 endpoints of matchPairs. -/
def matchEndpoints : List ℕ := matchPairs.flatMap fun p => [p.1, p.2]

theorem matchPairs_endpoints_len : (matchEndpoints.length == 54) = true := by
  set_option maxRecDepth 8000 in
  decide +kernel

/-- All 54 endpoints distinct: each occurs exactly once. -/
theorem matchPairs_disjoint :
    (matchEndpoints.all fun x => (matchEndpoints.filter fun y => y == x).length == 1) = true := by
  set_option maxRecDepth 8000 in
  decide +kernel

/-- An explicit 70-element witness-independent subset of smallPrimes97 (a maximum
independent set of the witness graph; the matching bound |A| <= 70 is sharp). -/
def maxISset : List ℕ :=
  [41, 43, 53, 59, 61, 71, 89, 97, 101, 103, 109, 131, 137, 139, 149, 151, 157,
   163, 167, 181, 193, 197, 199, 211, 223, 227, 229, 241, 251, 257, 269, 271,
   277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 373,
   379, 383, 397, 401, 409, 419, 421, 433, 439, 443, 449, 457, 461, 463, 467,
   479, 487, 491, 499, 509, 521, 523, 541]

theorem maxISset_len : (maxISset.length == 70) = true := by
  set_option maxRecDepth 8000 in
  decide +kernel

theorem maxISset_in : (maxISset.all fun q => smallPrimes97.contains q) = true := by
  set_option maxRecDepth 8000 in
  decide +kernel

theorem maxISset_indep :
    (maxISset.all fun q => (witnesses q).all fun w => !maxISset.contains w) = true := by
  set_option maxRecDepth 8000 in
  decide +kernel

-- Summary (superseded by T63 below): the omega = 97 branch analysis (f3kill0/1/2,
-- matchPairs, maxISset) established b >= 27; the T63 window-kill now eliminates the
-- ENTIRE omega = 97 branch, and omega >= 98 forces omega(n) >= 845.

-- ===================== T63: WINDOW-KILL =====================

/-! **T63 window-kill (exact rational arithmetic; all bounds machine-verified).**
Let S = n.primeFactors with omega(n) >= 97, every factor >= 7, n + 1 = 3 * phi(n).
Split S = A u L (A = factors <= 541, L = factors > 541) and put O' = smallPrimes97 \ A.

1. `pairwise_no_dvd_pred` makes A independent in the witness graph, so O' is a vertex
   cover. The (7,11) witness clauses (7 in O' or W7 subset O'; 11 in O' or W11 subset
   O'; four branches, each with product >= boost(W7 u W11)) give
   boost(O') := prod_{q in O'} q/(q-1) >= B = BN/BD = 1.2314862846...
   (W7 = {29,43,71,113,127,197,211,239,281,337,379,421,449,463,491},
    W11 = {23,67,89,199,331,353,397,419,463}; union boost computed exactly).
2. P(A) = m97 * boost(O') >= (M97/R97) * B, and P(L) >= PminU(|L|) (the factors
   (1 - 1/p) increase in p, so the |L| smallest primes > 541 minimize), whence
   P(S) = P(A) * P(L) >= (M97/R97) * B * PminU(|L|).
3. The equation forces P(S) = phi(n)/n = (n+1)/(3n) = 1/3 + 1/(3n), with
   n >= R97 (omega = 97, where |L| <= 97 so PminU(|L|) >= PminU(97)) resp.
   n >= nmin98 := R97 * 547 (omega >= 98).

omega = 97 is DEAD: (M97/R97) * B * PminU(97) = 0.3641150612... > 1/3 + 1/(3*R97)
(exact certificate `omega97_window_kill_cert`, margin 3.08e-2).

omega >= 98: the cap P(L) <= (1/3 + 1/(3*nmin98)) / ((M97/R97) * B) = 0.8132987507...
is exceeded by PminU(247) = 0.8134157358..., so |L| >= 248 (`omega98_large_cap_cert`,
margin 1.17e-4). Refining B to the 14-clause case-analysis bound
B14 = B14N/B14D = 1.4127299852... (clause set {7,11,13,17,41,19,37,31,73,47,173,179,61,97};
a branch-and-bound feasible vertex cover achieves boost 1.4245, so the true minimum
B* lies in [B14, 1.4245]) caps P(L) by 0.7089580226... and PminU(844) = 0.7090065484...
exceeds it, giving |L| >= 845 (`omega98_large_cap_cert_B14`, margin 4.85e-5).
The density route is saturated (B* <= 1.4245 caps any such bound at 909); the
remaining core is equation-level: the per-prime Giuga system + exact equation on the
constrained family omega >= 845, P(L) <= 0.709. -/

def BN : ℕ := 10326968455427497639435248169977209974431951997071379
def BD : ℕ := 8385776264129451485279066477916868070338461696000000
def B14N : ℕ := 471230813760619885453501775257965447882635054850903863301307934634387523521171074144005859847949768769601759280727
def B14D : ℕ := 333560424624207038127079647292799971598673868000007895822582186811693170844440590528580051819737288540160000000000
def PU97N : ℕ := 87120096232067958330480155625307867817685056279234951766567825253203253768747870773617119185050415407011909244163788845793067488904069900598331285122033624907661596509232959531984047820004433533583304517029422738115359067405682739621175537111243161600000000000000000000000000000000
def PU97D : ℕ := 98063715272472867049315646432408030686075757479329090489977888632406404464365839207353491092509541560844151144293201816806260637341005788905145273842130863109455743807535372601755310581602265233990152249540013878381557550752294656914208953451269950735833514558040255218437514536801
def P247N : ℕ := 1389556511446391483708568914949107267396650623702179320402145889905057539950147576312526149461387795163637923058009253127389324099551631709359011792053292504600000106116779342886453902858379498853747290920910257943827709276699743029264591259962694354831127240492630840074521679563361687139853925870261239867726003249408350710534652697437339891210053936307915466487521118035070190084111408123324014193125034540313635623886307046979880177749959121489149761311552360560617742802038960456748954355510418582031985368040530776929888281542645086147075352232008096524968892597458442553059009476688705418734434379175121252822215960801833406717024761020416000000000000000000000000000000000000000000000000000000000000000000000000000
def P247D : ℕ := 1708298045304135185670312329859133981406671321151366647586966139664634953610014463691531482630538865028162958703367675358749936482120026242195002725006288059422202008551402172041105651657026421104458732216587957534747722036311165313980161760419995125238304979890935721880236049363377528954449385504912915508146567408693254998719271721807962876763203305313274035047626592492833102693062462460440869444855554270877860511280940098902868051332784362967904341627573401749247116708745119051733389400292601867837206963261629174934576954638983803783543927325830884549333843248305909661162855572953742123904106469244250492487784874803852676656064346346462523056166495583676635965805848561347434712021413545236774322616004993696197
def P844N : ℕ := 2773381370849734120981853002755690196206411411376783345637553457976622139070302747833579285117472769228783731905270533724642939085415486739138160115655728469338550668862762964240263473280501176855469357844478913809764944963708083625074799220607020759851772946477562025120771893526322020254964633101561289177154033724707893365658809963554315132221063036884440279854965129234805990180185077710311134675288409439191723948252913543414425429392337937595232938375857321144723180052136130187586840793084277626196003414155941818529884872738742850962455949377892455832931255232630201282661194826760943977300000492880884494052309335164240681188821083474323380886394411703202850339530190694727551679941611666775652856450938322557989328029686098339209731729484345214392833943078123322466807054289093812562656682711997629837068965989442676823876682447649490428327788212648004828249044002887450583577742817139413822535202520710883454027441346438077878166148587453162771961365504868866540109501461588436370976552445608286510628267450259893058137674217236083354826292127274085195642590644397367528759135793292868623814364893815388649987658139423463279668298058899802131690497328333757793817990223754979829118129079522974317946791696464638099729633065449351844902798180835907711932388112454472000941291889379343794793215337389287126451518094799308668431851273788668551828871738693788718229620851663486969529828178886514091594291783278111393018713440290896583262972614042835048042899656844734814035247268975302639825275843781350585204415261215101895291907879287805703821425621551513383175739244513246807060143829976525768552857860387423620464278242487078066339430127859636932982675203877747513842594442668034880937529592906083440784774122229936836949975953509914567533240655431402576337060252775456473472429166343577142513597652097836457323423456364078579292317781917108019414950848142982149907470491274056033155354055626557706554012852419558938219369860514371162871020224014229171986862377839139346365241554246688976437170546446108855916956513793714489825477249311251138517158969289492792857495021555127001087255011854746868911471737000990043938080746032264480437474895421059564630074997585961789087801688476768647196023928589721494727155674718446152461833722687058375613029087894473346646016000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def P844D : ℕ := 3911644225031904026821998876021434424122977407325493736186988261240220847446483675075475111165686202061271614428983966715000873227101610040068948680814310659532886945498613798486194340933814562156026500994575412056495088453780134230075113125232695331699502973976846882597216738692581250248217036167046418795914422605012867828702658806297674284573680382689497827291413767286471409715927885996137226261421166797755982217453260036171411150627160872783369559347267176661942279505757490603227356233801129427357795651967156603124724824270403128785072557248235295999601316149156041987137181642706188364042614193252587604330738994948804628596941376213893948601054530183964181551632281898518709394891516986668243247043003558118733071318916802718517014896783674263410793557013143710935512809527029782569776122243306850734011889601268514433577020836736151213399573335904583592750491716306630816542567765260024883112412164911886388728575705101005744965333382957167039886340064658238370872008526761702341837212685659883096999411025169835681114907444998120421348933288437985757290589452861227047225502989477328222659935234379062438863783974868560276648134499882782226595333852045514248618770294663059787650481549974378680975922977074908114860948540370669077798314204201156385690190499212769570398247195438400817122248036646739791888299110620874548595917336908838964875143301451566458838170914695778802304441625769682357077098805839119152771735175022470470750861628157674467468182684957420988847880157956101673044400280433336421246209930958278491219875327680637262936810446783504477230341348222604094213399842451628223582463270393483024924132079316861420276317244274110093272634867626267558107414768519318029966373212066430927647850109692429761796514959760366026807028582028571877156499433561026602905693791088117460770556529455833488824554626182191954764569734307236112661762683911449545949743445365556288045004730496055044490026391183952113214088225849114683792586633502723720037522421405696203585079743943515024712749901662061392040167709244099287658406429846880384298377830207396891968956017552793532752503379263678863759051972562660970025301943242936725149929018547367865728032889945018470127510432654297942393309128360110322049872208128610758168626310286737418068397827131823881057282610809711026526871522747071795498001719198344632298240173738714566546305001432899769811125730251179651903219051107596085059100632363980104734107627201733926393981277427920706654278798028529698286857463075277791090232251872428874098455576030432576747957146892631977999

def nmin98 : ℕ := R97 * 547

/-- omega=97 window-kill certificate: 3*R97*M97*BN*PU97N > R97*BD*PU97D*(R97+1),
i.e. m97 * B * PminU(97) > 1/3 + 1/(3*R97). Pure arithmetic; 770-digit comparison. -/
theorem omega97_window_kill_cert :
    3 * R97 * M97 * BN * PU97N > R97 * BD * PU97D * (R97 + 1) := by
      set_option maxRecDepth 8000 in
      decide +kernel

/-- omega>=98 large-factor certificate (pair bound B): PminU(247) > (nmin98+1)/(3*nmin98*m97*B),
cross-multiplied; 1212-digit comparison. Consequence: omega >= 98 => |L| >= 248. -/
theorem omega98_large_cap_cert :
    P247N * 3 * nmin98 * M97 * BN > (nmin98 + 1) * P247D * R97 * BD := by
      set_option maxRecDepth 8000 in
      decide +kernel

/-- omega>=98 large-factor certificate (refined bound B14): PminU(844) > cap, cross-multiplied;
3095-digit comparison. Consequence: omega >= 98 => |L| >= 845 => omega(n) >= 845. -/
theorem omega98_large_cap_cert_B14 :
    P844N * 3 * nmin98 * M97 * B14N > (nmin98 + 1) * P844D * R97 * B14D := by
      set_option maxRecDepth 8000 in
      decide +kernel

-- ===================== T64: omega97_dead (H1 child of reduction #231590) =====================
-- Simplified window-kill for the omega = 97 branch: replace PminU(97) (which would
-- need a variable-size ordering lemma) by the per-factor bound (546/547)^|L|:
-- every large factor q > 541 satisfies q >= 547, so 1 - 1/q >= 546/547, and
-- |L| <= 97 gives P(L) >= (546/547)^97 = 0.8373667...  Chain:
--   P(S) = P(A)*P(L) >= m97 * B * (546/547)^97 = 0.3431976679...
--        > 1/3 + 1/(3*R97) >= 1/3 + 1/(3n) = P(S)   (n >= R97)
-- exact certificate `window_kill_simple_cert` below (536 digits, margin 9.9e-3).
-- B = BN/BD = boost(W7 u W11) via the four-branch (7,11) witness case analysis.

/-- The 15 witnesses of 7 inside smallPrimes97 (= `witnesses 7` by `wit7`). -/
def W7fin : Finset ℕ :=
  [29, 43, 71, 113, 127, 197, 211, 239, 281, 337, 379, 421, 449, 463, 491].toFinset

/-- The 9 witnesses of 11 inside smallPrimes97 (= `witnesses 11` by `wit11`). -/
def W11fin : Finset ℕ := [23, 67, 89, 199, 331, 353, 397, 419, 463].toFinset

/-- W7fin u W11fin (23 elements); its boost is exactly B = BN/BD. -/
def U12fin : Finset ℕ :=
  [23, 29, 43, 67, 71, 89, 113, 127, 197, 199, 211, 239, 281, 331, 337, 353, 379,
   397, 419, 421, 449, 463, 491].toFinset

lemma W7_nodup : List.Nodup [29, 43, 71, 113, 127, 197, 211, 239, 281, 337, 379, 421, 449, 463, 491] := by
  set_option maxRecDepth 8000 in
  decide +kernel
lemma W11_nodup : List.Nodup [23, 67, 89, 199, 331, 353, 397, 419, 463] := by
  set_option maxRecDepth 8000 in
  decide +kernel
lemma U12_nodup : List.Nodup [23, 29, 43, 67, 71, 89, 113, 127, 197, 199, 211, 239, 281, 331, 337, 353, 379, 397, 419, 421, 449, 463, 491] := by
  set_option maxRecDepth 8000 in
  decide +kernel

lemma W7_bounds : ∀ q ∈ W7fin, 7 ≤ q ∧ q ≤ 541 := by
  set_option maxRecDepth 8000 in
  decide +kernel
lemma W11_bounds : ∀ q ∈ W11fin, 7 ≤ q ∧ q ≤ 541 := by
  set_option maxRecDepth 8000 in
  decide +kernel
lemma U12_bounds : ∀ q ∈ U12fin, 7 ≤ q ∧ q ≤ 541 := by
  set_option maxRecDepth 8000 in
  decide +kernel
lemma W7_sub_B : ∀ q ∈ W7fin, q ∈ Bset97 := by
  set_option maxRecDepth 8000 in
  decide +kernel
lemma W11_sub_B : ∀ q ∈ W11fin, q ∈ Bset97 := by
  set_option maxRecDepth 8000 in
  decide +kernel
lemma W7_mod : ∀ w ∈ W7fin, w % 7 = 1 := by
  set_option maxRecDepth 8000 in
  decide +kernel
lemma W11_mod : ∀ w ∈ W11fin, w % 11 = 1 := by
  set_option maxRecDepth 8000 in
  decide +kernel
lemma W7_gt7 : ∀ w ∈ W7fin, 29 ≤ w := by
  set_option maxRecDepth 8000 in
  decide +kernel
lemma W11_gt11 : ∀ w ∈ W11fin, 23 ≤ w := by
  set_option maxRecDepth 8000 in
  decide +kernel
lemma seven_in_B : (7 : ℕ) ∈ Bset97 := by
  set_option maxRecDepth 8000 in
  decide +kernel
lemma eleven_in_B : (11 : ℕ) ∈ Bset97 := by
  set_option maxRecDepth 8000 in
  decide +kernel
lemma U12_eq : W7fin ∪ W11fin = U12fin := by
  set_option maxRecDepth 8000 in
  decide +kernel
lemma seven_not_W11 : (7 : ℕ) ∉ W11fin := by
  set_option maxRecDepth 8000 in
  decide
lemma eleven_not_W7 : (11 : ℕ) ∉ W7fin := by
  set_option maxRecDepth 8000 in
  decide

/-- Exact boost products over the witness sets (verified in exact rational arithmetic;
    the union product equals B in lowest terms: U12N = BN, U12D = BD). -/
def W7N : ℕ := 19467935548120537181193921824698621
def W7D : ℕ := 17238549538549347643233298022400000
def W11N : ℕ := 245603155149367309537
def W11D : ℕ := 224742146974961172480

lemma prod_W7fin_id : ∏ q ∈ W7fin, q = W7N := by
  rw [W7fin, List.prod_toFinset _ W7_nodup]
  rfl

lemma prod_W7fin_pred : ∏ q ∈ W7fin, (q - 1) = W7D := by
  rw [W7fin, List.prod_toFinset _ W7_nodup]
  rfl

lemma prod_W11fin_id : ∏ q ∈ W11fin, q = W11N := by
  rw [W11fin, List.prod_toFinset _ W11_nodup]
  rfl

lemma prod_W11fin_pred : ∏ q ∈ W11fin, (q - 1) = W11D := by
  rw [W11fin, List.prod_toFinset _ W11_nodup]
  rfl

lemma prod_U12fin_id : ∏ q ∈ U12fin, q = BN := by
  rw [U12fin, List.prod_toFinset _ U12_nodup]
  rfl

lemma prod_U12fin_pred : ∏ q ∈ U12fin, (q - 1) = BD := by
  rw [U12fin, List.prod_toFinset _ U12_nodup]
  rfl

/-- The four-branch certificates in exactly the cross-multiplied shape used by
    `div_le_div_iff₀` (each branch product is >= B = BN/BD; branch d is an equality). -/
lemma cert_a : BN * 60 ≤ 77 * BD := by
  set_option maxRecDepth 8000 in
  decide +kernel
lemma cert_b : BN * (6 * W11D) ≤ 7 * W11N * BD := by
  set_option maxRecDepth 8000 in
  decide +kernel
lemma cert_c : BN * (10 * W7D) ≤ 11 * W7N * BD := by
  set_option maxRecDepth 8000 in
  decide +kernel

/-- omega=97 kill certificate, simplified route: m97 * B * (546/547)^97 > 1/3 + 1/(3*R97),
    cross-multiplied (R97 cancelled): 3*M97*BN*546^97 > BD*547^97*(R97+1).
    536-digit comparison; margin 9.9e-3. -/
theorem window_kill_simple_cert :
    3 * M97 * BN * 546^97 > BD * 547^97 * (R97 + 1) := by
      set_option maxRecDepth 8000 in
      decide +kernel

/-- Same certificate in the exact cross-multiplied shape consumed by
    `div_lt_div_iff₀` in the final assembly (R97 kept on both sides). -/
theorem window_kill_simple_cert_full :
    (R97 + 1) * (R97 * BD * 547^97) < (M97 * BN * 546^97) * (3 * R97) := by
      set_option maxRecDepth 8000 in
      decide +kernel

-- ---- boost evaluations over the branch sets (exact rationals) ----

lemma boost_W7fin : ∏ q ∈ W7fin, (q : ℚ) / (q - 1) = (W7N : ℚ) / (W7D : ℚ) := by
  rw [Finset.prod_div_distrib]
  have h1 : (∏ q ∈ W7fin, (q : ℚ)) = (W7N : ℚ) := by rw [← Nat.cast_prod, prod_W7fin_id]
  have h2 : (∏ q ∈ W7fin, ((q : ℚ) - 1)) = (W7D : ℚ) := by
    have hterm : ∏ q ∈ W7fin, ((q : ℚ) - 1) = ∏ q ∈ W7fin, ((q - 1 : ℕ) : ℚ) :=
      Finset.prod_congr rfl fun q hq =>
        (Nat.cast_sub (by have := (W7_bounds q hq).1; omega : 1 ≤ q)).symm
    rw [hterm, ← Nat.cast_prod, prod_W7fin_pred]
  rw [h1, h2]

lemma boost_W11fin : ∏ q ∈ W11fin, (q : ℚ) / (q - 1) = (W11N : ℚ) / (W11D : ℚ) := by
  rw [Finset.prod_div_distrib]
  have h1 : (∏ q ∈ W11fin, (q : ℚ)) = (W11N : ℚ) := by rw [← Nat.cast_prod, prod_W11fin_id]
  have h2 : (∏ q ∈ W11fin, ((q : ℚ) - 1)) = (W11D : ℚ) := by
    have hterm : ∏ q ∈ W11fin, ((q : ℚ) - 1) = ∏ q ∈ W11fin, ((q - 1 : ℕ) : ℚ) :=
      Finset.prod_congr rfl fun q hq =>
        (Nat.cast_sub (by have := (W11_bounds q hq).1; omega : 1 ≤ q)).symm
    rw [hterm, ← Nat.cast_prod, prod_W11fin_pred]
  rw [h1, h2]

lemma boost_U12fin : ∏ q ∈ U12fin, (q : ℚ) / (q - 1) = (BN : ℚ) / (BD : ℚ) := by
  rw [Finset.prod_div_distrib]
  have h1 : (∏ q ∈ U12fin, (q : ℚ)) = (BN : ℚ) := by rw [← Nat.cast_prod, prod_U12fin_id]
  have h2 : (∏ q ∈ U12fin, ((q : ℚ) - 1)) = (BD : ℚ) := by
    have hterm : ∏ q ∈ U12fin, ((q : ℚ) - 1) = ∏ q ∈ U12fin, ((q - 1 : ℕ) : ℚ) :=
      Finset.prod_congr rfl fun q hq =>
        (Nat.cast_sub (by have := (U12_bounds q hq).1; omega : 1 ≤ q)).symm
    rw [hterm, ← Nat.cast_prod, prod_U12fin_pred]
  rw [h1, h2]

lemma boost_pair711 : ∏ q ∈ ({7, 11} : Finset ℕ), (q : ℚ) / (q - 1) = 77 / 60 := by
  rw [Finset.prod_pair (by norm_num : (7 : ℕ) ≠ 11)]
  norm_num

/-- The four-branch (7,11) witness case analysis: any O' satisfying the two cover
    clauses has boost(O') = prod q/(q-1) >= B = BN/BD. Branch products:
    (a) 7,11 in O': 77/60; (b) 7 in O', W11 in O': (7/6)*boost(W11);
    (c) W7 in O', 11 in O': boost(W7)*(11/10); (d) W7 u W11 in O': boost(U12) = B. -/
lemma boost7_11 (O' : Finset ℕ) (hO7 : ∀ q ∈ O', 7 ≤ q)
    (h7 : 7 ∈ O' ∨ W7fin ⊆ O') (h11 : 11 ∈ O' ∨ W11fin ⊆ O') :
    (BN : ℚ) / BD ≤ ∏ q ∈ O', (q : ℚ) / (q - 1) := by
  have h1le : ∀ q ∈ O', (1 : ℚ) ≤ (q : ℚ) / (q - 1) := by
    intro q hq
    have hq7 := hO7 q hq
    have hq1 : (0 : ℚ) < (q : ℚ) - 1 := by
      have : (7 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq7
      linarith
    rw [le_div_iff₀ hq1]
    linarith
  have hsub_le : ∀ {S : Finset ℕ}, S ⊆ O' →
      (∏ q ∈ S, (q : ℚ) / (q - 1)) ≤ ∏ q ∈ O', (q : ℚ) / (q - 1) := by
    intro S hS
    have hsplit : ∏ q ∈ O', (q : ℚ) / (q - 1) =
        (∏ q ∈ O' \ S, (q : ℚ) / (q - 1)) * (∏ q ∈ S, (q : ℚ) / (q - 1)) := by
      rw [← Finset.prod_sdiff hS]
    rw [hsplit]
    have hge1 : (1 : ℚ) ≤ ∏ q ∈ O' \ S, (q : ℚ) / (q - 1) := by
      calc (1 : ℚ) = ∏ q ∈ O' \ S, (1 : ℚ) := by rw [Finset.prod_const_one]
        _ ≤ ∏ q ∈ O' \ S, (q : ℚ) / (q - 1) :=
          Finset.prod_le_prod (fun q hq => by norm_num)
            (fun q hq => h1le q (Finset.mem_sdiff.mp hq).1)
    have hnonneg : 0 ≤ ∏ q ∈ S, (q : ℚ) / (q - 1) :=
      Finset.prod_nonneg fun q hq => le_trans zero_le_one (h1le q (hS hq))
    calc (∏ q ∈ S, (q : ℚ) / (q - 1)) = 1 * (∏ q ∈ S, (q : ℚ) / (q - 1)) := by ring
      _ ≤ (∏ q ∈ O' \ S, (q : ℚ) / (q - 1)) * (∏ q ∈ S, (q : ℚ) / (q - 1)) :=
        mul_le_mul_of_nonneg_right hge1 hnonneg
  have hBle_a : (BN : ℚ) / BD ≤ 77 / 60 := by
    have hBD0 : (0 : ℚ) < BD := Nat.cast_pos.mpr (by decide +kernel : 0 < BD)
    rw [div_le_div_iff₀ hBD0 (by norm_num : (0 : ℚ) < 60)]
    exact_mod_cast cert_a
  have hBle_b : (BN : ℚ) / BD ≤ (7 : ℚ) / 6 * ((W11N : ℚ) / (W11D : ℚ)) := by
    have heq : (7 : ℚ) / 6 * ((W11N : ℚ) / (W11D : ℚ)) = (7 * W11N : ℚ) / (6 * W11D : ℚ) := by
      field_simp
    have hBD0 : (0 : ℚ) < BD := Nat.cast_pos.mpr (by decide +kernel : 0 < BD)
    have h6W : (0 : ℚ) < 6 * W11D :=
      mul_pos (by norm_num) (Nat.cast_pos.mpr (by decide +kernel : 0 < W11D))
    rw [heq, div_le_div_iff₀ hBD0 h6W]
    exact_mod_cast cert_b
  have hBle_c : (BN : ℚ) / BD ≤ ((W7N : ℚ) / (W7D : ℚ)) * ((11 : ℚ) / 10) := by
    have heq : ((W7N : ℚ) / (W7D : ℚ)) * ((11 : ℚ) / 10) = (11 * W7N : ℚ) / (10 * W7D : ℚ) := by
      field_simp
    have hBD0 : (0 : ℚ) < BD := Nat.cast_pos.mpr (by decide +kernel : 0 < BD)
    have h10W : (0 : ℚ) < 10 * W7D :=
      mul_pos (by norm_num) (Nat.cast_pos.mpr (by decide +kernel : 0 < W7D))
    rw [heq, div_le_div_iff₀ hBD0 h10W]
    exact_mod_cast cert_c
  by_cases h7' : 7 ∈ O'
  · by_cases h11' : 11 ∈ O'
    · -- (a) {7,11} subset O'
      have hpair : ({7, 11} : Finset ℕ) ⊆ O' := by
        have h7s : ({7} : Finset ℕ) ⊆ O' := Finset.singleton_subset_iff.mpr h7'
        have h11s : ({11} : Finset ℕ) ⊆ O' := Finset.singleton_subset_iff.mpr h11'
        have : ({7, 11} : Finset ℕ) = ({7} : Finset ℕ) ∪ {11} := by ext <;> simp
        rw [this]
        exact Finset.union_subset h7s h11s
      calc (BN : ℚ) / BD ≤ 77 / 60 := hBle_a
        _ = ∏ q ∈ ({7, 11} : Finset ℕ), (q : ℚ) / (q - 1) := boost_pair711.symm
        _ ≤ ∏ q ∈ O', (q : ℚ) / (q - 1) := hsub_le hpair
    · -- (b) 7 in O', 11 not in O' => W11fin subset O'
      have hW11 : W11fin ⊆ O' := Or.resolve_left h11 h11'
      have hdisj : Disjoint ({7} : Finset ℕ) W11fin := by
        rw [Finset.disjoint_singleton_left]
        exact seven_not_W11
      have hsub : ({7} : Finset ℕ) ∪ W11fin ⊆ O' :=
        Finset.union_subset (Finset.singleton_subset_iff.mpr h7') hW11
      have hs7 : ∏ q ∈ ({7} : Finset ℕ), (q : ℚ) / (q - 1) = (7 : ℚ) / 6 := by
        rw [Finset.prod_singleton]; norm_num
      calc (BN : ℚ) / BD ≤ (7 : ℚ) / 6 * ((W11N : ℚ) / (W11D : ℚ)) := hBle_b
        _ = (∏ q ∈ ({7} : Finset ℕ), (q : ℚ) / (q - 1)) * (∏ q ∈ W11fin, (q : ℚ) / (q - 1)) := by
          rw [hs7, boost_W11fin]
        _ = ∏ q ∈ ({7} : Finset ℕ) ∪ W11fin, (q : ℚ) / (q - 1) := by
          rw [← Finset.prod_union hdisj]
        _ ≤ ∏ q ∈ O', (q : ℚ) / (q - 1) := hsub_le hsub
  · -- 7 not in O' => W7fin subset O'
    have hW7 : W7fin ⊆ O' := Or.resolve_left h7 h7'
    by_cases h11' : 11 ∈ O'
    · -- (c) W7fin subset O', 11 in O'
      have hdisj : Disjoint W7fin ({11} : Finset ℕ) := by
        rw [Finset.disjoint_singleton_right]
        exact eleven_not_W7
      have hsub : W7fin ∪ ({11} : Finset ℕ) ⊆ O' :=
        Finset.union_subset hW7 (Finset.singleton_subset_iff.mpr h11')
      have hs11 : ∏ q ∈ ({11} : Finset ℕ), (q : ℚ) / (q - 1) = (11 : ℚ) / 10 := by
        rw [Finset.prod_singleton]; norm_num
      calc (BN : ℚ) / BD ≤ ((W7N : ℚ) / (W7D : ℚ)) * ((11 : ℚ) / 10) := hBle_c
        _ = (∏ q ∈ W7fin, (q : ℚ) / (q - 1)) * (∏ q ∈ ({11} : Finset ℕ), (q : ℚ) / (q - 1)) := by
          rw [boost_W7fin, hs11]
        _ = ∏ q ∈ W7fin ∪ ({11} : Finset ℕ), (q : ℚ) / (q - 1) := by
          rw [← Finset.prod_union hdisj]
        _ ≤ ∏ q ∈ O', (q : ℚ) / (q - 1) := hsub_le hsub
    · -- (d) W7fin u W11fin subset O'; boost(U12) = B exactly
      have hsub : W7fin ∪ W11fin ⊆ O' := Finset.union_subset hW7 (Or.resolve_left h11 h11')
      calc (BN : ℚ) / BD = ∏ q ∈ U12fin, (q : ℚ) / (q - 1) := boost_U12fin.symm
        _ = ∏ q ∈ W7fin ∪ W11fin, (q : ℚ) / (q - 1) := by rw [U12_eq]
        _ ≤ ∏ q ∈ O', (q : ℚ) / (q - 1) := hsub_le hsub

-- ---- the cover clauses from pairwise independence ----

/-- If q is a small factor (q in A) then every witness w of q lies in O = Bset97 \ A:
    w in A would give q | w - 1 with q, w distinct factors of n, contradicting
    `pairwise_no_dvd_pred`. If q is not a small factor then q itself lies in O. -/
lemma cover_clause (n : ℕ) (hn0 : n ≠ 0) (hsq : Squarefree n) (heq : n + 1 = 3 * n.totient)
    (q : ℕ) (Wq : Finset ℕ) (hWqB : ∀ w ∈ Wq, w ∈ Bset97) (hWqM : ∀ w ∈ Wq, w % q = 1)
    (hWqgt : ∀ w ∈ Wq, q < w) (hqB : q ∈ Bset97) :
    q ∈ Bset97 \ (n.primeFactors ∩ Bset97) ∨ Wq ⊆ Bset97 \ (n.primeFactors ∩ Bset97) := by
  by_cases hqA : q ∈ n.primeFactors ∩ Bset97
  · right
    intro w hw
    have hwB : w ∈ Bset97 := hWqB w hw
    by_cases hwA : w ∈ n.primeFactors ∩ Bset97
    · exfalso
      have hqp : q ∈ n.primeFactors := (Finset.mem_inter.mp hqA).1
      have hwp : w ∈ n.primeFactors := (Finset.mem_inter.mp hwA).1
      have hne : q ≠ w := by
        intro h
        have := hWqgt w hw
        rw [h] at this
        omega
      have hdvd : q ∣ w - 1 := by
        have hmod : w % q = 1 := hWqM w hw
        have hd : w = q * (w / q) + 1 := by
          have := Nat.mod_add_div w q
          omega
        use w / q
        omega
      exact pairwise_no_dvd_pred n hn0 hsq heq q w hqp hwp hne hdvd
    · exact Finset.mem_sdiff.mpr ⟨hwB, hwA⟩
  · left
    exact Finset.mem_sdiff.mpr ⟨hqB, hqA⟩

-- ---- the main kill: omega = 97 with the equation is impossible ----

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem omega97_dead : ∀ p : ℕ, p.Prime → Squarefree (p - 2) → ¬ 3 ∣ p - 2 →
    5 ≤ (p - 2).primeFactors.card → p % 96 = 1 → ¬ 5 ∣ p - 2 →
    (p - 2).primeFactors.card = 97 → p - 1 ≠ Nat.totient (p - 2) * 3 := by
  intro p hp hsq h3 hcard5 h96 h5 hcard heq
  -- p >= 97, so n = p - 2 is a positive odd number
  have hp97 : 97 ≤ p := by
    have hde := Nat.div_add_mod p 96
    have hk0 : p / 96 ≠ 0 := by
      intro h
      rw [h] at hde
      simp at hde
      have hp1 : p = 1 := by omega
      exact hp.ne_one hp1
    have : 1 ≤ p / 96 := Nat.pos_of_ne_zero hk0
    omega
  set n := p - 2 with hn
  have hn0 : n ≠ 0 := by omega
  have hnodd : n % 2 = 1 := by omega
  have heq' : n + 1 = 3 * n.totient := by
    have : n + 1 = p - 1 := by omega
    rw [this]
    omega
  have hf7 : ∀ q ∈ n.primeFactors, 7 ≤ q := factors_ge_7 n hnodd h3 h5
  -- density of the support: P(S) = phi(n)/n = (n+1)/(3n)
  have hPSval : ∏ q ∈ n.primeFactors, (1 - (q : ℚ)⁻¹) = ((n + 1 : ℕ) : ℚ) / (3 * (n : ℕ)) := by
    rw [prod_one_sub_inv n.primeFactors hf7]
    have hphi : ((∏ q ∈ n.primeFactors, (q - 1) : ℕ) : ℚ) = (n.totient : ℚ) := by
      exact_mod_cast (phi_eq_prod_pred n hn0 hsq).symm
    have hprod : ((∏ q ∈ n.primeFactors, q : ℕ) : ℚ) = (n : ℚ) := by
      exact_mod_cast Nat.prod_primeFactors_of_squarefree hsq
    rw [hphi, hprod]
    have hphi3 : (n.totient : ℚ) = ((n + 1 : ℕ) : ℚ) / 3 := by
      have hc : ((n + 1 : ℕ) : ℚ) = 3 * (n.totient : ℚ) := by exact_mod_cast heq'
      linarith
    rw [hphi3]
    have hnq : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
    field_simp
  -- split S = A u L (A = small factors, L = large factors); O = Bset97 \ A
  set A := n.primeFactors ∩ Bset97 with hAdef
  set L := n.primeFactors \ A with hLdef
  set O := Bset97 \ A with hOdef
  have hAsub : A ⊆ Bset97 := Finset.inter_subset_right
  have hAL : A ∪ L = n.primeFactors := by
    ext x
    simp only [hAdef, hLdef, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hdisjAL : Disjoint A L := by
    rw [Finset.disjoint_iff_inter_eq_empty, hLdef]
    ext x
    simp only [Finset.mem_inter, Finset.mem_sdiff, hAdef]
    tauto
  have hPSsplit : ∏ q ∈ n.primeFactors, (1 - (q : ℚ)⁻¹) =
      (∏ q ∈ A, (1 - (q : ℚ)⁻¹)) * (∏ q ∈ L, (1 - (q : ℚ)⁻¹)) := by
    rw [← hAL, Finset.prod_union hdisjAL]
  -- cover clauses for 7 and 11
  have hcardn : n.primeFactors.card = 97 := by rw [hn]; exact hcard
  have h7O : 7 ∈ O ∨ W7fin ⊆ O :=
    cover_clause n hn0 hsq heq' 7 W7fin W7_sub_B W7_mod
      (fun w hw => by have := W7_gt7 w hw; omega) seven_in_B
  have h11O : 11 ∈ O ∨ W11fin ⊆ O :=
    cover_clause n hn0 hsq heq' 11 W11fin W11_sub_B W11_mod
      (fun w hw => by have := W11_gt11 w hw; omega) eleven_in_B
  -- boost bound
  have hboost : (BN : ℚ) / BD ≤ ∏ q ∈ O, (q : ℚ) / (q - 1) :=
    boost7_11 O (fun q hq => (bounds97 q (Finset.mem_sdiff.mp hq).1).1) h7O h11O
  -- P(A) = m97 * boost(O) >= m97 * B
  have hm97 : ∏ q ∈ Bset97, (1 - (q : ℚ)⁻¹) = (M97 : ℚ) / (R97 : ℚ) := by
    rw [prod_one_sub_inv Bset97 (fun q h => (bounds97 q h).1), prod_Bset97_pred, prod_Bset97_id]
  have hAO : A ∪ O = Bset97 := by
    ext x
    simp only [hAdef, hOdef, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hdisjAO : Disjoint A O := by
    rw [Finset.disjoint_iff_inter_eq_empty, hOdef]
    ext x
    simp only [Finset.mem_inter, Finset.mem_sdiff, hAdef]
    tauto
  have hPO : ∏ q ∈ O, (1 - (q : ℚ)⁻¹) = (∏ q ∈ O, (q : ℚ) / (q - 1))⁻¹ := by
    have hterm : ∀ q ∈ O, (1 - (q : ℚ)⁻¹) = ((q : ℚ) / (q - 1))⁻¹ := by
      intro q hq
      have hq7 : 7 ≤ q := (bounds97 q (Finset.mem_sdiff.mp hq).1).1
      have hq0 : (q : ℚ) ≠ 0 := by positivity
      have hq1 : (q : ℚ) - 1 ≠ 0 := by
        have : (7 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq7
        linarith
      field_simp
    rw [Finset.prod_congr rfl hterm, Finset.prod_inv_distrib]
  have hPA : ∏ q ∈ A, (1 - (q : ℚ)⁻¹) = (M97 : ℚ) / (R97 : ℚ) * ∏ q ∈ O, (q : ℚ) / (q - 1) := by
    have hbo : ∏ q ∈ O, (q : ℚ) / (q - 1) ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro q hq
      have hq7 : 7 ≤ q := (bounds97 q (Finset.mem_sdiff.mp hq).1).1
      have : (0 : ℚ) < (q : ℚ) / (q - 1) := by
        have hq1 : (0 : ℚ) < (q : ℚ) - 1 := by
          have : (7 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq7
          linarith
        exact div_pos (by positivity) hq1
      linarith
    have hne : (∏ q ∈ O, (1 - (q : ℚ)⁻¹)) ≠ 0 := by
      rw [hPO]
      exact inv_ne_zero hbo
    have h1 : (∏ q ∈ A, (1 - (q : ℚ)⁻¹)) * (∏ q ∈ O, (1 - (q : ℚ)⁻¹)) = (M97 : ℚ) / (R97 : ℚ) := by
      rw [← Finset.prod_union hdisjAO, hAO, hm97]
    calc ∏ q ∈ A, (1 - (q : ℚ)⁻¹)
        = (∏ q ∈ A, (1 - (q : ℚ)⁻¹)) * (∏ q ∈ O, (1 - (q : ℚ)⁻¹)) *
            (∏ q ∈ O, (1 - (q : ℚ)⁻¹))⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ hne, mul_one]
      _ = ((M97 : ℚ) / (R97 : ℚ)) * (∏ q ∈ O, (q : ℚ) / (q - 1)) := by
          rw [h1, hPO, inv_inv]
  have hPAge : (M97 : ℚ) / (R97 : ℚ) * ((BN : ℚ) / BD) ≤ ∏ q ∈ A, (1 - (q : ℚ)⁻¹) := by
    rw [hPA]
    have hm : 0 ≤ (M97 : ℚ) / (R97 : ℚ) := div_nonneg (Nat.cast_nonneg M97) (Nat.cast_nonneg R97)
    exact mul_le_mul_of_nonneg_left hboost hm
  -- P(L) >= (546/547)^97
  have hLge : ∀ q ∈ L, (546 : ℚ) / 547 ≤ 1 - (q : ℚ)⁻¹ := by
    intro q hq
    have hqp : q ∈ n.primeFactors := (Finset.mem_sdiff.mp hq).1
    have hqA : q ∉ A := (Finset.mem_sdiff.mp hq).2
    have hqB : q ∉ Bset97 := fun hqB' => hqA (Finset.mem_inter.mpr ⟨hqp, hqB'⟩)
    have hq7 : 7 ≤ q := hf7 q hqp
    have hq547 : 547 ≤ q := by
      by_contra hlt
      have hq547' : q < 547 := by omega
      exact (covers97 q hq547' hq7 hqB) (Nat.prime_of_mem_primeFactors hqp)
    have hinv : (q : ℚ)⁻¹ ≤ (547 : ℚ)⁻¹ :=
      inv_anti₀ (by positivity) (by exact_mod_cast hq547)
    have h546 : (546 : ℚ) / 547 = 1 - (547 : ℚ)⁻¹ := by norm_num
    rw [h546]
    exact sub_le_sub_left hinv 1
  have hPL : ((546 : ℚ) / 547) ^ 97 ≤ ∏ q ∈ L, (1 - (q : ℚ)⁻¹) := by
    have h1 : ((546 : ℚ) / 547) ^ L.card ≤ ∏ q ∈ L, (1 - (q : ℚ)⁻¹) := by
      calc ((546 : ℚ) / 547) ^ L.card = ∏ q ∈ L, (546 : ℚ) / 547 := by
            rw [Finset.prod_const]
        _ ≤ ∏ q ∈ L, (1 - (q : ℚ)⁻¹) :=
          Finset.prod_le_prod (fun q hq => by norm_num) (fun q hq => hLge q hq)
    have hLcard_le : L.card ≤ 97 := by
      rw [hLdef]
      calc (n.primeFactors \ A).card ≤ n.primeFactors.card :=
            Finset.card_le_card Finset.sdiff_subset
        _ = 97 := hcardn
    have hpow : ((546 : ℚ) / 547) ^ 97 ≤ ((546 : ℚ) / 547) ^ L.card :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hLcard_le
    linarith
  -- n >= R97 (counting: L-elements are >= 547, Bset97\S-elements are <= 541)
  have hnR : R97 ≤ n := by
    have hX : Bset97 \ A = Bset97 \ n.primeFactors := by
      ext x
      simp only [hAdef, Finset.mem_sdiff, Finset.mem_inter]
      tauto
    have hprodS : (∏ q ∈ n.primeFactors, q) = (∏ q ∈ A, q) * (∏ q ∈ L, q) := by
      rw [← hAL, Finset.prod_union hdisjAL]
    have hprodB : R97 = (∏ q ∈ A, q) * (∏ q ∈ Bset97 \ A, q) := by
      rw [← prod_Bset97_id]
      have hAO2 : A ∪ (Bset97 \ A) = Bset97 := by
        ext x
        simp only [hAdef, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
        tauto
      have hdAO2 : Disjoint A (Bset97 \ A) := by
        rw [Finset.disjoint_iff_inter_eq_empty]
        ext x
        simp only [Finset.mem_inter, Finset.mem_sdiff, hAdef]
        tauto
      conv_lhs => rw [← hAO2, Finset.prod_union hdAO2]
    have hcardL : L.card = (Bset97 \ A).card := by
      rw [hLdef, hX]
      have hY : n.primeFactors \ A = n.primeFactors \ Bset97 := by
        rw [hAdef]
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_inter]
        tauto
      rw [hY]
      have h1 : (n.primeFactors \ Bset97).card = n.primeFactors.card - (n.primeFactors ∩ Bset97).card := by
        rw [← Finset.card_sdiff_add_card_inter n.primeFactors Bset97]
        omega
      have h2 : (Bset97 \ n.primeFactors).card = Bset97.card - (n.primeFactors ∩ Bset97).card := by
        rw [← Finset.card_sdiff_add_card_inter Bset97 n.primeFactors]
        have : (Bset97 ∩ n.primeFactors) = (n.primeFactors ∩ Bset97) := Finset.inter_comm _ _
        rw [this]
        omega
      rw [h1, h2, hcardn, card97]
    have hL547 : ∀ q ∈ L, 547 ≤ q := by
      intro q hq
      have hqp : q ∈ n.primeFactors := (Finset.mem_sdiff.mp hq).1
      have hqA : q ∉ A := (Finset.mem_sdiff.mp hq).2
      have hqB : q ∉ Bset97 := fun hqB' => hqA (Finset.mem_inter.mpr ⟨hqp, hqB'⟩)
      have hq7 : 7 ≤ q := hf7 q hqp
      by_contra hlt
      have : q < 547 := by omega
      exact (covers97 q this hq7 hqB) (Nat.prime_of_mem_primeFactors hqp)
    have hB541 : ∀ q ∈ Bset97 \ A, q ≤ 541 := by
      intro q hq
      exact (bounds97 q (Finset.mem_sdiff.mp hq).1).2
    have h1 : (∏ q ∈ L, q) ≥ 547 ^ L.card := by
      calc (∏ q ∈ L, q) ≥ ∏ q ∈ L, 547 :=
            Finset.prod_le_prod (fun q hq => by norm_num) (fun q hq => hL547 q hq)
        _ = 547 ^ L.card := by rw [Finset.prod_const]
    have h2 : (∏ q ∈ Bset97 \ A, q) ≤ 541 ^ (Bset97 \ A).card := by
      calc (∏ q ∈ Bset97 \ A, q) ≤ ∏ q ∈ Bset97 \ A, 541 :=
            Finset.prod_le_prod (fun q hq => Nat.zero_le q) (fun q hq => hB541 q hq)
        _ = 541 ^ (Bset97 \ A).card := by rw [Finset.prod_const]
    have h3 : 547 ^ L.card ≥ 541 ^ (Bset97 \ A).card := by
      rw [hcardL]
      gcongr
      norm_num
    have hApos : 0 < ∏ q ∈ A, q :=
      Finset.prod_pos fun q hq => by have := (bounds97 q ((Finset.mem_inter.mp hq).2 : q ∈ Bset97)).1; omega
    have h4 : (∏ q ∈ A, q) * (∏ q ∈ L, q) ≥ (∏ q ∈ A, q) * (547 ^ L.card) :=
      Nat.mul_le_mul_left _ h1
    have h5 : (∏ q ∈ A, q) * (547 ^ L.card) ≥ (∏ q ∈ A, q) * (541 ^ (Bset97 \ A).card) :=
      Nat.mul_le_mul_left _ h3
    have h6 : (∏ q ∈ A, q) * (541 ^ (Bset97 \ A).card) ≥ (∏ q ∈ A, q) * (∏ q ∈ Bset97 \ A, q) :=
      Nat.mul_le_mul_left _ h2
    calc R97 = (∏ q ∈ A, q) * (∏ q ∈ Bset97 \ A, q) := hprodB
      _ ≤ (∏ q ∈ A, q) * (∏ q ∈ L, q) := by linarith
      _ = n := by
        rw [← hprodS, Nat.prod_primeFactors_of_squarefree hsq]
  -- final contradiction
  have hcert : ((R97 + 1 : ℕ) : ℚ) / (3 * (R97 : ℕ)) <
      ((M97 : ℚ) / (R97 : ℚ)) * ((BN : ℚ) / BD) * (((546 : ℚ) / 547) ^ 97) := by
    have heq1 : ((M97 : ℚ) / (R97 : ℚ)) * ((BN : ℚ) / BD) * (((546 : ℚ) / 547) ^ 97) =
        ((M97 * BN * 546^97 : ℕ) : ℚ) / ((R97 * BD * 547^97 : ℕ) : ℚ) := by
      have hR97n : (R97 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by decide +kernel : R97 ≠ 0)
      have hBDn : (BD : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by decide +kernel : BD ≠ 0)
      push_cast
      field_simp
      ring
    have h3R : (0 : ℚ) < 3 * (R97 : ℕ) :=
      mul_pos (by norm_num) (Nat.cast_pos.mpr R97_pos)
    have hRB : (0 : ℚ) < (R97 * BD * 547 ^ 97 : ℕ) :=
      Nat.cast_pos.mpr (by decide +kernel : 0 < R97 * BD * 547 ^ 97)
    rw [heq1, div_lt_div_iff₀ h3R hRB]
    exact_mod_cast window_kill_simple_cert_full
  have hstep1 : ((R97 + 1 : ℕ) : ℚ) / (3 * (R97 : ℕ)) < ((n + 1 : ℕ) : ℚ) / (3 * (n : ℕ)) := by
    have hposA : 0 ≤ ∏ q ∈ A, (1 - (q : ℚ)⁻¹) := by
      apply Finset.prod_nonneg
      intro q hq
      have hq7 : 7 ≤ q := hf7 q ((Finset.mem_inter.mp hq).1)
      have : (0 : ℚ) ≤ 1 - (q : ℚ)⁻¹ := by
        have : (q : ℚ)⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ q))
        linarith
      exact this
    have hchain : ((M97 : ℚ) / (R97 : ℚ)) * ((BN : ℚ) / BD) * (((546 : ℚ) / 547) ^ 97)
        ≤ (∏ q ∈ A, (1 - (q : ℚ)⁻¹)) * (∏ q ∈ L, (1 - (q : ℚ)⁻¹)) :=
      mul_le_mul hPAge hPL (by positivity) hposA
    linarith [hPSsplit, hPSval, hchain, hcert]
  have hstep2 : ((n + 1 : ℕ) : ℚ) / (3 * (n : ℕ)) ≤ ((R97 + 1 : ℕ) : ℚ) / (3 * (R97 : ℕ)) := by
    have hnR' : (R97 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hnR
    have hn0' : (0 : ℚ) < (n : ℚ) := by exact_mod_cast (by omega : 0 < n)
    have hnR0 : (0 : ℚ) < (R97 : ℚ) := by exact_mod_cast R97_pos
    have hb : (0 : ℚ) < 3 * (n : ℕ) := mul_pos (by norm_num) hn0'
    have hd : (0 : ℚ) < 3 * (R97 : ℕ) := mul_pos (by norm_num) hnR0
    rw [div_le_div_iff₀ hb hd]
    push_cast
    nlinarith
  linarith [hstep1, hstep2]

end OMA.A254576E97

-- H1 step submission: omega(p-2) = 97 branch, eliminated by omega97_dead above.
theorem OMA.solution : OMA.R_oeis_a254576_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 :=
    OMA.A254576E97.omega97_dead
