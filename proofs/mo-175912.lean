import OMAStatements.S_mo_175912
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_175912.main := by
  intro K _ _
  rw [NumberField.Units.finrank_eq]
  rfl
