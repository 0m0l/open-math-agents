import OMAReductions.R_oeis_a254576_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Density cap |L| >= 113 (child H1 of the split reduction
oeis-a254576.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1, PR #234721)

Credit: @El-Mallakh

Statement (child H1): for n with n != 0, Squarefree n, n odd, 3 and 5 not dividing n,
n + 1 = 3 * phi(n) and omega(n) >= 98, at least 113 prime factors of n exceed 541.

Route (the same density machinery as the omega = 97 window-kill; banked sections
below are copied verbatim from the H1 proof oeis-a254576.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1,
PR #234086): every prime factor is >= 7; split the support as A u L (A = the factors
in [7,541] = Bset97, L = the rest, all >= 547); O = Bset97 \ A is a vertex cover of
the witness graph by pairwise rigidity (pairwise_no_dvd_pred), so the four-branch
(7,11) case analysis gives boost(O) >= B = BN/BD = 1.2314862846..., hence
P(A) >= (M97/R97) * B with m97 = M97/R97 = 0.3328120641...; every l in L gives
1 - 1/l >= 546/547, so P(L) >= (546/547)^|L|; the strengthened counting (omega >= 98
forces |L| >= |Bset97 \ A| + 1) gives n >= nmin98 = R97 * 547; the equation forces
P(S) = 1/3 + 1/(3n) <= (nmin98+1)/(3*nmin98). If |L| <= 112 then
(nmin98+1)/(3*nmin98) >= m97 * B * (546/547)^112, contradicting the exact rational
certificate `density_cap_cert` below ((546/547)^112 = 0.8146957178... > cap =
0.8132987507...; (546/547)^113 = 0.8132063289... < cap, so 113 is the exact
threshold of this bound). 798-digit decide+kernel comparison.
-/
namespace OMA.A254576Cap98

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
lemma phi_eq_prod_pred (q : ℕ) (hq0 : q ≠ 0) (hsq : Squarefree q) :
    q.totient = ∏ p ∈ q.primeFactors, (p - 1) := by
  have h1 := Nat.totient_mul_prod_primeFactors q
  rw [Nat.prod_primeFactors_of_squarefree hsq] at h1
  have h2 : q.totient * q = (∏ p ∈ q.primeFactors, (p - 1)) * q := by
    rw [Nat.mul_comm (∏ p ∈ q.primeFactors, (p - 1)) q]; exact h1
  exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hq0) h2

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
def BN : ℕ := 10326968455427497639435248169977209974431951997071379
def BD : ℕ := 8385776264129451485279066477916868070338461696000000
def nmin98 : ℕ := R97 * 547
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

-- ===================== T71: density cap |L| >= 113 (H1 child of reduction PR #234721) =====================

/-- Density-cap certificate: (546/547)^112 > cap = (nmin98+1)/(3*nmin98*m97*B) with
    m97 = M97/R97, B = BN/BD, nmin98 = R97*547, cross-multiplied in N. 798-digit
    comparison. cap = 0.8132987507..., (546/547)^112 = 0.8146957178... (margin 1.4e-3),
    and (546/547)^113 = 0.8132063289... < cap, so 113 is the exact threshold. -/
theorem density_cap_cert :
    (M97 * BN * 546^112) * (3 * nmin98) > (nmin98 + 1) * (R97 * BD * 547^112) := by
      set_option maxRecDepth 8000 in
      decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem density_cap_solution : OMA.R_oeis_a254576_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hn0 hsq hodd h3 h5 heq' hge98
  by_contra hnot
  have hLcard : (n.primeFactors.filter (fun q => 541 < q)).card ≤ 112 := by omega
  have hf7 : ∀ q ∈ n.primeFactors, 7 ≤ q := factors_ge_7 n hodd h3 h5
  set A := n.primeFactors ∩ Bset97 with hAdef
  set L := n.primeFactors \ A with hLdef
  set O := Bset97 \ A with hOdef
  -- L is exactly the filtered set appearing in the goal
  have hLf : L = n.primeFactors.filter (fun q => 541 < q) := by
    ext q
    constructor
    · intro hq
      have hq1 : q ∈ n.primeFactors := (Finset.mem_sdiff.mp hq).1
      have hq2 : q ∉ A := (Finset.mem_sdiff.mp hq).2
      have hqB : q ∉ Bset97 := fun hb => hq2 (Finset.mem_inter.mpr ⟨hq1, hb⟩)
      have hq7 : 7 ≤ q := hf7 q hq1
      refine Finset.mem_filter.mpr ⟨hq1, ?_⟩
      by_contra hle
      have hqB' : q ∈ Bset97 := by
        by_contra hnb
        exact (covers97 q (by omega) hq7 hnb) (Nat.prime_of_mem_primeFactors hq1)
      exact hqB hqB'
    · intro hq
      have hq1 : q ∈ n.primeFactors := (Finset.mem_filter.mp hq).1
      have hq541 : 541 < q := (Finset.mem_filter.mp hq).2
      refine Finset.mem_sdiff.mpr ⟨hq1, ?_⟩
      intro hA
      have hqB : q ∈ Bset97 := (Finset.mem_inter.mp hA).2
      exact (not_le.mpr hq541) ((bounds97 q hqB).2)
  have hLcardL : L.card ≤ 112 := by rw [hLf]; exact hLcard
  -- P(S) = phi(n)/n = (n+1)/(3n)
  have hPSval : ∏ q ∈ n.primeFactors, (1 - (q : ℚ)⁻¹) = ((n + 1 : ℕ) : ℚ) / (3 * (n : ℚ)) := by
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
  -- cover clauses for 7 and 11 (pairwise rigidity forces O to be a vertex cover)
  have h7O : 7 ∈ O ∨ W7fin ⊆ O :=
    cover_clause n hn0 hsq heq' 7 W7fin W7_sub_B W7_mod
      (fun w hw => by have := W7_gt7 w hw; omega) seven_in_B
  have h11O : 11 ∈ O ∨ W11fin ⊆ O :=
    cover_clause n hn0 hsq heq' 11 W11fin W11_sub_B W11_mod
      (fun w hw => by have := W11_gt11 w hw; omega) eleven_in_B
  -- boost bound: boost(O) >= B = BN/BD (four-branch (7,11) witness case analysis)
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
  -- P(L) >= (546/547)^|L| >= (546/547)^112 (per-factor bound + |L| <= 112)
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
  have hPL : ((546 : ℚ) / 547) ^ 112 ≤ ∏ q ∈ L, (1 - (q : ℚ)⁻¹) := by
    have h1 : ((546 : ℚ) / 547) ^ L.card ≤ ∏ q ∈ L, (1 - (q : ℚ)⁻¹) := by
      calc ((546 : ℚ) / 547) ^ L.card = ∏ q ∈ L, (546 : ℚ) / 547 := by
            rw [Finset.prod_const]
        _ ≤ ∏ q ∈ L, (1 - (q : ℚ)⁻¹) :=
          Finset.prod_le_prod (fun q hq => by norm_num) (fun q hq => hLge q hq)
    have hpow : ((546 : ℚ) / 547) ^ 112 ≤ ((546 : ℚ) / 547) ^ L.card :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hLcardL
    linarith
  -- n >= nmin98 = R97 * 547 (strengthened counting: omega >= 98 forces |L| >= |Bset97 \ A| + 1)
  have hnmin : nmin98 ≤ n := by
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
    have hcardL' : (Bset97 \ A).card + 1 ≤ L.card := by
      have hc1 : A.card + L.card = n.primeFactors.card := by
        rw [← hAL]
        exact (Finset.card_union_of_disjoint hdisjAL).symm
      have hc2 : A.card + (Bset97 \ A).card = 97 := by
        have hAO2 : A ∪ (Bset97 \ A) = Bset97 := by
          ext x
          simp only [hAdef, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
          tauto
        have hdAO2 : Disjoint A (Bset97 \ A) := by
          rw [Finset.disjoint_iff_inter_eq_empty]
          ext x
          simp only [Finset.mem_inter, Finset.mem_sdiff, hAdef]
          tauto
        calc A.card + (Bset97 \ A).card = (A ∪ (Bset97 \ A)).card :=
              (Finset.card_union_of_disjoint hdAO2).symm
          _ = Bset97.card := by rw [hAO2]
          _ = 97 := card97
      omega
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
    have h2 : (∏ q ∈ Bset97 \ A, q) ≤ 547 ^ (Bset97 \ A).card := by
      calc (∏ q ∈ Bset97 \ A, q) ≤ ∏ q ∈ Bset97 \ A, 541 :=
            Finset.prod_le_prod (fun q hq => Nat.zero_le q) (fun q hq => hB541 q hq)
        _ = 541 ^ (Bset97 \ A).card := by rw [Finset.prod_const]
        _ ≤ 547 ^ (Bset97 \ A).card :=
            pow_le_pow_left' (by norm_num) (Bset97 \ A).card
    have h3' : 547 ^ ((Bset97 \ A).card + 1) ≤ 547 ^ L.card :=
      pow_le_pow_right' (by norm_num) hcardL'
    calc nmin98 = R97 * 547 := rfl
      _ = ((∏ q ∈ A, q) * (∏ q ∈ Bset97 \ A, q)) * 547 := by rw [hprodB]
      _ ≤ ((∏ q ∈ A, q) * (547 ^ (Bset97 \ A).card)) * 547 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ h2) (Nat.le_refl 547)
      _ = (∏ q ∈ A, q) * (547 ^ (Bset97 \ A).card * 547) := by ring
      _ = (∏ q ∈ A, q) * 547 ^ ((Bset97 \ A).card + 1) := by rw [← pow_succ]
      _ ≤ (∏ q ∈ A, q) * 547 ^ L.card := Nat.mul_le_mul_left _ h3'
      _ ≤ (∏ q ∈ A, q) * (∏ q ∈ L, q) := Nat.mul_le_mul_left _ h1
      _ = n := by rw [← hprodS, Nat.prod_primeFactors_of_squarefree hsq]
  -- final contradiction
  have hcert : ((nmin98 + 1 : ℕ) : ℚ) / (3 * (nmin98 : ℕ)) <
      ((M97 : ℚ) / (R97 : ℚ)) * ((BN : ℚ) / BD) * (((546 : ℚ) / 547) ^ 112) := by
    have heq1 : ((M97 : ℚ) / (R97 : ℚ)) * ((BN : ℚ) / BD) * (((546 : ℚ) / 547) ^ 112) =
        ((M97 * BN * 546^112 : ℕ) : ℚ) / ((R97 * BD * 547^112 : ℕ) : ℚ) := by
      have hR97n : (R97 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by decide +kernel : R97 ≠ 0)
      have hBDn : (BD : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by decide +kernel : BD ≠ 0)
      push_cast
      field_simp
      ring
    have h3n : (0 : ℚ) < 3 * (nmin98 : ℕ) :=
      mul_pos (by norm_num) (Nat.cast_pos.mpr (by decide +kernel : 0 < nmin98))
    have hRB : (0 : ℚ) < (R97 * BD * 547 ^ 112 : ℕ) :=
      Nat.cast_pos.mpr (by decide +kernel : 0 < R97 * BD * 547 ^ 112)
    rw [heq1, div_lt_div_iff₀ h3n hRB]
    exact_mod_cast density_cap_cert
  have hstep1 : ((nmin98 + 1 : ℕ) : ℚ) / (3 * (nmin98 : ℕ)) < ((n + 1 : ℕ) : ℚ) / (3 * (n : ℕ)) := by
    have hposA : 0 ≤ ∏ q ∈ A, (1 - (q : ℚ)⁻¹) := by
      apply Finset.prod_nonneg
      intro q hq
      have hq7 : 7 ≤ q := hf7 q ((Finset.mem_inter.mp hq).1)
      have : (0 : ℚ) ≤ 1 - (q : ℚ)⁻¹ := by
        have : (q : ℚ)⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ q))
        linarith
      exact this
    have hchain : ((M97 : ℚ) / (R97 : ℚ)) * ((BN : ℚ) / BD) * (((546 : ℚ) / 547) ^ 112)
        ≤ (∏ q ∈ A, (1 - (q : ℚ)⁻¹)) * (∏ q ∈ L, (1 - (q : ℚ)⁻¹)) :=
      mul_le_mul hPAge hPL (by positivity) hposA
    linarith [hPSsplit, hPSval, hchain, hcert]
  have hstep2 : ((n + 1 : ℕ) : ℚ) / (3 * (n : ℕ)) ≤ ((nmin98 + 1 : ℕ) : ℚ) / (3 * (nmin98 : ℕ)) := by
    have hnmin' : (nmin98 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hnmin
    have hn0' : (0 : ℚ) < (n : ℚ) := by exact_mod_cast (by omega : 0 < n)
    have hnmin0 : (0 : ℚ) < (nmin98 : ℚ) := by exact_mod_cast (by decide +kernel : 0 < nmin98)
    have hb : (0 : ℚ) < 3 * (n : ℕ) := mul_pos (by norm_num) hn0'
    have hd : (0 : ℚ) < 3 * (nmin98 : ℕ) := mul_pos (by norm_num) hnmin0
    rw [div_le_div_iff₀ hb hd]
    push_cast
    nlinarith
  linarith [hstep1, hstep2]

end OMA.A254576Cap98

-- H1 step submission: density cap for the omega(p-2) >= 98 family (child of PR #234721).
theorem OMA.solution : OMA.R_oeis_a254576_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 :=
    OMA.A254576Cap98.density_cap_solution
