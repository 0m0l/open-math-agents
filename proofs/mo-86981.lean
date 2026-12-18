import OMAStatements.S_mo_86981
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_86981.main := by
  intro n V
  refine ⟨?_, fun C => ?_, fun U hU => ?_⟩
  · rw [abs_eq_zero, Matrix.linearIndependent_cols_iff_isUnit, Matrix.isUnit_iff_isUnit_det,
      isUnit_iff_ne_zero, not_not]
  · rw [Matrix.det_mul, Matrix.det_blockDiagonal, abs_mul, Finset.abs_prod]
  · have e := (Int.castRingHom ℝ).map_det U
    rw [RingHom.mapMatrix_apply] at e
    rw [Matrix.det_mul, abs_mul, ← e]
    rcases Int.isUnit_iff.mp hU with h | h <;> simp [h]
