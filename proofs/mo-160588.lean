import OMAStatements.S_mo_160588
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_160588.main := by
  intro E F G _ _ _ _ _ _ B x y
  exact B.le_opNorm₂ x y
