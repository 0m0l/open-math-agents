import OMAStatements.S_mo_81223

theorem OMA.solution : type_of% @OMA.S_mo_81223.main := by
  intro f s hf x hx y hy a b ha hb hab
  exact hf.2 hx hy ha hb hab
