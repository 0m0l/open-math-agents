import OMAStatements.S_mo_322175

theorem OMA.solution : type_of% @OMA.S_mo_322175.main := by
  intro G _ _ p _ P Q hQ hN
  exact sup_eq_right.mp (P.is_maximal' (hQ.to_sup_of_normal_right' P.isPGroup' hN) le_sup_right)
