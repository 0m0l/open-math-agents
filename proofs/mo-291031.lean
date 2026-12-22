import OMAStatements.S_mo_291031
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_291031.main := by
  intro A _
  constructor
  · intro _ M _ _
    infer_instance
  · intro h
    exact h A
