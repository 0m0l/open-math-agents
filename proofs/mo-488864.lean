import OMAStatements.S_mo_488864

open OMA.S_mo_488864

theorem OMA.solution : type_of% @OMA.S_mo_488864.main := by
  intro K _ _
  exact CategoryTheory.Limits.filtered_colim_preservesFiniteLimits_of_types
