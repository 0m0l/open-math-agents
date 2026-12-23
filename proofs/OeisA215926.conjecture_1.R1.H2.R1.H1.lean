import OMAReductions.R_OeisA215926_conjecture_1_R1_H2_R1

/-!
Mathematical argument adapted from I. A. N. Shnoudi, Theorem 6.2,
On the Almost Perfect Number Conjecture (2026), DOI 10.5281/zenodo.23674909.
The zero case is simplified using the power-of-two hypothesis.
-/

namespace F013AlmostPerfect

set_option maxHeartbeats 4000000 in
lemma two_prime_exclusion (N p r : ℤ) (hN : 2 ≤ N) (hN4 : N % 4 = 0)
    (hp : N + 1 ≤ p) (hpr : p < r)
    (hE : (N - 1) * (1 + p + p ^ 2) * (1 + r + r ^ 2) = N * p ^ 2 * r ^ 2 - 1) : False := by
  set C := N * (p + r - 1) - p * r with hC
  set w := p + r - 1 with hw
  set A := C * (N + 1) + 3 * (N - 1) with hA
  set c0 := C ^ 2 - 3 * (N - 1) - 1 with hc0
  have key : w * (A - w) = c0 := by
    simp only [hw, hA, hc0, hC]
    linear_combination hE
  have hZ : C * ((p + 1) * (r + 1)) = (p - N) * (p + 1) + (r - N) * (r + 1) := by
    rw [hC]
    linear_combination hE
  have hδp : 1 ≤ p - N := by omega
  have hδr : 2 ≤ r - N := by omega
  have hp0 : 0 < p + 1 := by omega
  have hr0 : 0 < r + 1 := by omega
  have hC1 : 1 ≤ C := by
    have hpp : 0 < (p - N) * (p + 1) := mul_pos (by omega) hp0
    have hrr : 0 < (r - N) * (r + 1) := mul_pos (by omega) hr0
    have : 0 < C * ((p + 1) * (r + 1)) := by rw [hZ]; linarith only [hpp, hrr]
    have := pos_of_mul_pos_left this (mul_pos hp0 hr0).le
    omega
  have hrNp : (p - N) * r ≤ N * (p - 1) - 1 := by
    have : C = N * (p - 1) - (p - N) * r := by rw [hC]; ring
    linarith only [this, hC1]
  have hCN : C ≤ N - 1 := by
    by_contra hc
    push Not at hc
    have h1 : N * ((p + 1) * (r + 1)) ≤ C * ((p + 1) * (r + 1)) :=
      mul_le_mul_of_nonneg_right (by omega) (mul_pos hp0 hr0).le
    have hmulp : (p - N) * (p + 1) ≤ (p - N) * r :=
      mul_le_mul_of_nonneg_left (by omega) (by omega)
    have hNp : N * (p - 1) < N * (r + 1) :=
      mul_lt_mul_of_pos_left (by omega) (by omega)
    have h2 : (p - N) * (p + 1) < N * (r + 1) := by
      linarith only [hmulp, hrNp, hNp]
    have hmulr : r ≤ (p - N) * r := by
      simpa using mul_le_mul_of_nonneg_right hδp (show 0 ≤ r by omega)
    have hrN : r - N < N * p := by nlinarith only [hmulr, hrNp, hN]
    have h3 : (r - N) * (r + 1) < N * (p + 1) * (r + 1) - N * (r + 1) := by
      have h := mul_lt_mul_of_pos_right hrN hr0
      nlinarith only [h]
    nlinarith only [h1, h2, h3, hZ]
  have hw0 : 0 < w := by rw [hw]; omega
  rcases lt_trichotomy c0 0 with hneg | hzero | hpos
  · have hlt : A - w < 0 := by
      by_contra hc
      push Not at hc
      have : 0 ≤ w * (A - w) := mul_nonneg hw0.le hc
      linarith only [this, key, hneg]
    have h1 : w ≤ w * (w - A) := by
      have : 1 ≤ w - A := by omega
      nlinarith only [this, hw0]
    have hA3 : 3 * (N - 1) < A := by
      have : 0 < C * (N + 1) := by positivity
      rw [hA]
      linarith only [this]
    have h2 : -c0 ≤ 3 * (N - 1) := by
      have : 1 ≤ C ^ 2 := by nlinarith only [hC1]
      rw [hc0]
      linarith only [this]
    nlinarith only [key, h1, hlt, hA3, h2]
  · have h3N : 3 * N = C ^ 2 + 2 := by rw [hc0] at hzero; linarith only [hzero]
    have hmod : (C ^ 2 + 2) % 4 = 0 := by
      rw [← h3N, Int.mul_emod, hN4]
      norm_num
    rw [pow_two, Int.add_emod, Int.mul_emod] at hmod
    have hCr : C % 4 = 0 ∨ C % 4 = 1 ∨ C % 4 = 2 ∨ C % 4 = 3 := by omega
    rcases hCr with h | h | h | h <;> simp [h] at hmod
  · have hgt : 0 < A - w := by
      by_contra hc
      push Not at hc
      have : w * (A - w) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hw0.le hc
      linarith only [this, key, hpos]
    have hprod : A - 1 ≤ w * (A - w) := by
      have hww : 0 ≤ (w - 1) * (A - w - 1) := mul_nonneg (by omega) (by omega)
      nlinarith only [hww]
    rw [key, hc0, hA] at hprod
    nlinarith only [hprod, hC1, hCN, hN]

end F013AlmostPerfect

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_OeisA215926_conjecture_1_R1_H2_R1.H1 := by
  intro a p q ha _ _ hAp hpq hEq
  have hN4 : 4 ≤ 2 ^ (a + 1) := by
    calc 4 = 2 ^ 2 := by norm_num
         _ ≤ 2 ^ (a + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hN4z : (4 : ℤ) ≤ 2 ^ (a + 1) := by exact_mod_cast hN4
  apply F013AlmostPerfect.two_prime_exclusion (2 ^ (a + 1)) p q (by omega)
  · rw [show a + 1 = (a - 1) + 2 by omega, pow_add, Int.mul_emod]
    norm_num
  · have hz : (2 : ℤ) ^ (a + 1) < p := by exact_mod_cast hAp
    omega
  · exact_mod_cast hpq
  · have hz := congrArg (fun t : ℕ => (t : ℤ)) hEq
    push_cast [Nat.cast_sub (by omega : 1 ≤ 2 ^ (a + 1))] at hz
    linear_combination hz

