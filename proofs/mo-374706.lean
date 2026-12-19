import OMAStatements.S_mo_374706

theorem OMA.solution : type_of% @OMA.S_mo_374706.main := by
  intro f hf
  exact Complex.ringHom_eq_id_or_conj_of_continuous hf
