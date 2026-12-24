import OMAStatements.S_mo_344519
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_344519.main := by
  intro G _ _ H hH
  exact IsSimpleGroup.eq_bot_or_eq_top_of_normal H hH
