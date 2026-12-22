import OMAStatements.S_mo_109636

open OMA.S_mo_109636

theorem OMA.solution : type_of% @OMA.S_mo_109636.main := by
  intro f hf a
  exact hf.le_apply
