import OMAStatements.S_mo_496234
import Mathlib

/-! Proof of mo-496234 from Mathlib. -/

theorem OMA.solution : type_of% @OMA.S_mo_496234.main := by
  intro n m C f hf
  exact hf.ae_differentiableAt
