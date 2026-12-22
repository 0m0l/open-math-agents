import OMAStatements.S_mo_434913
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_434913.main := by
  intro α _ h
  exact zorn_le h
