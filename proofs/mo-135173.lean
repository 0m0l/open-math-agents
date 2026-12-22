import OMAStatements.S_mo_135173

open OMA.S_mo_135173

theorem OMA.solution : type_of% @OMA.S_mo_135173.main := by
  intro G _ _ _
  exact finite_of_compact_of_discrete
