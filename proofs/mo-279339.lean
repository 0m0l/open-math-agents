import OMAStatements.S_mo_279339
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_279339.main := by
  intro H _ _ x y
  exact abs_real_inner_le_norm x y
