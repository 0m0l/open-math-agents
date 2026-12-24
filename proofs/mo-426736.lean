import OMAStatements.S_mo_426736
import Mathlib

/-- ℝ is preconnected, and a continuous map from a preconnected space to a discrete space is constant. -/
theorem OMA.solution : type_of% @OMA.S_mo_426736.main := by
  intro A _ _ f hf x y
  exact PreconnectedSpace.constant inferInstance hf
