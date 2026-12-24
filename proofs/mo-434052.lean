import OMAStatements.S_mo_434052
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_434052.main := by
  intro G X _ _ _ _ g
  rw [LinearMap.trace_eq_matrix_trace ℚ (Pi.basisFun ℚ X), Matrix.trace]
  simp only [Matrix.diag, LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr,
    LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply]
  rw [Finset.card_filter]
  push_cast
  rfl
