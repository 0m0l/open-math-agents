import OMAStatements.S_mo_356503
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_356503.main := by
  intro C _ A B J K _ _ _ _ P _ _ s
  exact CategoryTheory.hasLimitsOfShape_of_reflective (OMA.S_mo_356503.completion K P).ι
