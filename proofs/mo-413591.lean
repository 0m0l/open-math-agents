import OMAStatements.S_mo_413591
import Mathlib

-- Credit: @pankajarm

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_413591.main := by
  intro C D _ _ fStar fSharp adj ι
  have := adj.rightAdjoint_preservesLimits
  infer_instance
