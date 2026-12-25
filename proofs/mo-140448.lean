import OMAStatements.S_mo_140448

theorem OMA.solution : type_of% @OMA.S_mo_140448.main := by
  intro p hp
  exact Polynomial.finite_setOfPred_isRoot hp
