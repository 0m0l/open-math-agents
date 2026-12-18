import OMAStatements.S_mo_247089
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_247089.main := by
  intro K _ _
  exact NumberField.Units.finrank_eq K
