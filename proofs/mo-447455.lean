import OMAStatements.S_mo_447455
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_447455.main := by
  intro n
  dsimp [OMA.S_mo_447455.alpha, OMA.S_mo_447455.beta, OMA.S_mo_447455.gamma]
  constructor
  · field_simp
    ring
  constructor
  · ring
  · field_simp
    ring
