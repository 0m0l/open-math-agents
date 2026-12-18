import OMAStatements.S_mo_417374

open OMA.S_mo_417374

theorem OMA.solution : type_of% @OMA.S_mo_417374.main := by
  intro a b c ha hb
  exact not_fermat_42 ha hb
