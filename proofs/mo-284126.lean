import OMAStatements.S_mo_284126

open OMA.S_mo_284126

theorem OMA.solution : type_of% @OMA.S_mo_284126.main := by
  intro f hf hb z w
  exact hf.apply_eq_apply_of_bounded hb z w
