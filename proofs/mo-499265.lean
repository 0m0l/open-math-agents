import OMAStatements.S_mo_499265
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_499265.main := by
  intro R _ I h
  exact ⟨h.toIsPrecomplete, h.toIsHausdorff⟩
