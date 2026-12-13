import OMAStatements.S_mo_283953
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_283953.main := by
  intro K _ _
  exact Field.exists_primitive_element ℚ K
