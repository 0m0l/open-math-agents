import OMAStatements.S_mo_86981
import Mathlib

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_86981.main := by
  intro n V
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_eq_zero, Matrix.linearIndependent_cols_iff_isUnit, Matrix.isUnit_iff_isUnit_det,
      isUnit_iff_ne_zero, not_not]
  · intro C
    rw [Matrix.det_mul, Matrix.det_blockDiagonal, abs_mul, Finset.abs_prod]
  · intro U hU
    rw [Matrix.det_mul, abs_mul]
    have h : (U.map (Int.castRingHom ℝ)).det = ((U.det : ℤ) : ℝ) := by
      exact ((Int.castRingHom ℝ).map_det U).symm
    rw [h]
    rcases Int.isUnit_iff.mp hU with h1 | h1 <;> simp [h1]
