import OMAStatements.S_mo_357497
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_357497.main := by
  intro n v h k hk1 hk2
  have hA := h k hk1 (by omega)
  have hB := h (k + 1) (by omega) hk2
  simp only [Nat.add_sub_cancel] at hB
  simp only [OMA.S_mo_357497.colMat, Matrix.det_fin_two_of] at hA hB
  refine ⟨(-1) ^ k * (v (k - 1) 0 * v (k + 1) 1 - v (k - 1) 1 * v (k + 1) 0), ?_⟩
  rw [Matrix.inv_def]
  simp only [OMA.S_mo_357497.colMat, Matrix.det_fin_two_of]
  rw [hA]
  rcases neg_one_pow_eq_or ℤ k with hk | hk
  · rw [pow_succ, hk] at hB
    rw [hk] at hA ⊢
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith
  · rw [pow_succ, hk] at hB
    rw [hk] at hA ⊢
    have hi : Ring.inverse (-1 : ℤ) = -1 := by
      have := Ring.inverse_unit (-1 : ℤˣ)
      simpa using this
    rw [hi]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith
