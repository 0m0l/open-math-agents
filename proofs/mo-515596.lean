import OMAStatements.S_mo_515596
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_515596.main := by
  intro n
  exact ComputablePred.halting_problem n
