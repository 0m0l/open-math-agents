import OMAStatements.S_mo_386352

open OMA.S_mo_386352

namespace OMA.P_mo_386352

open Finset

lemma sum_two_pow (k : ℕ) : ∑ t : Finset (Fin k), 2 ^ t.card = 3 ^ k := by
  have h := Finset.sum_pow_mul_eq_add_pow (2 : ℕ) 1 (univ : Finset (Fin k))
  simp only [one_pow, mul_one, card_univ, Fintype.card_fin] at h
  rw [← h, ← Finset.powerset_univ]

lemma ops_eq (m k : ℕ) : operations m k = 2 ^ k * 3 ^ m + 2 ^ m * 3 ^ k := by
  unfold operations
  simp only [Finset.card_powerset, Finset.sum_const, card_univ, Fintype.card_finset,
    Fintype.card_fin, smul_eq_mul, Finset.sum_add_distrib, sum_two_pow]
  rw [← Finset.mul_sum, sum_two_pow]

lemma correct {m k : ℕ} (f : Mask m × Mask k → ZMod 2) (y : Mask m × Mask k) :
    emit (row f y.1) y.2 = zeta f y := by
  unfold emit row zeta
  rw [Finset.sum_product_right]

end OMA.P_mo_386352

open OMA.P_mo_386352 in
theorem OMA.solution : type_of% @OMA.S_mo_386352.main := by
  intro n
  obtain ⟨j, hj | hj⟩ := Nat.even_or_odd' n <;> subst hj
  · refine ⟨j, j, by ring, fun f y => correct f y, ?_, ?_⟩
    · rw [ops_eq]
      push_cast
      have h1 : (2 : ℝ) ^ j * 3 ^ j = 6 ^ j := by rw [← mul_pow]; norm_num
      have h2 : (5 / 2 : ℝ) ^ (2 * j) = (25 / 4) ^ j := by rw [pow_mul]; norm_num
      have h3 : (6 : ℝ) ^ j ≤ (25 / 4) ^ j := pow_le_pow_left₀ (by norm_num) (by norm_num) j
      rw [h2, h1]
      have h4 : (0 : ℝ) ≤ 6 ^ j := by positivity
      linarith
    · unfold cells
      simp only [Fintype.card_finset, Fintype.card_fin]
      push_cast
      have h2 : (3 / 2 : ℝ) ^ (2 * j) = (9 / 4) ^ j := by rw [pow_mul]; norm_num
      rw [h2]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) j
  · refine ⟨j + 1, j, by ring, fun f y => correct f y, ?_, ?_⟩
    · rw [ops_eq]
      push_cast
      have h1 : (2 : ℝ) ^ j * 3 ^ j = 6 ^ j := by rw [← mul_pow]; norm_num
      have h2 : (5 / 2 : ℝ) ^ (2 * j + 1) = (25 / 4) ^ j * (5 / 2) := by
        rw [pow_succ, pow_mul]; norm_num
      have h3 : (6 : ℝ) ^ j ≤ (25 / 4) ^ j := pow_le_pow_left₀ (by norm_num) (by norm_num) j
      have e : (2 : ℝ) ^ j * 3 ^ (j + 1) + 2 ^ (j + 1) * 3 ^ j = 5 * 6 ^ j := by
        rw [← h1]; ring
      rw [h2, e]
      have h4 : (0 : ℝ) ≤ 6 ^ j := by positivity
      nlinarith
    · unfold cells
      simp only [Fintype.card_finset, Fintype.card_fin]
      push_cast
      have h2 : (3 / 2 : ℝ) ^ (2 * j + 1) = (9 / 4) ^ j * (3 / 2) := by
        rw [pow_succ, pow_mul]; norm_num
      have h3 : (2 : ℝ) ^ j ≤ (9 / 4) ^ j := pow_le_pow_left₀ (by norm_num) (by norm_num) j
      have h4 : (0 : ℝ) ≤ 2 ^ j := by positivity
      rw [h2]
      nlinarith
