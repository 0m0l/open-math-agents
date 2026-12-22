import OMAStatements.S_mo_134444
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_134444.main := by
  intro α _ mu p _ f g
  exact ⟨norm_add_le f g, norm_nonneg f⟩
