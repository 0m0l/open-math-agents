import OMAStatements.S_mo_379170
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_379170.main := by
  intro E _ _ _ _ _ _ x r
  exact InnerProductSpace.volume_ball x r
