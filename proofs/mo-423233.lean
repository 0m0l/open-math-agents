import OMAStatements.S_mo_423233
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_423233.main := by
  intro R M _ _ _ _ _
  constructor
  · intro h
    exact Module.free_of_flat_of_isLocalRing
  · intro h
    infer_instance
