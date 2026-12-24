import OMAStatements.S_mo_29586

theorem OMA.solution : type_of% @OMA.S_mo_29586.main := by
  intro V _ _ G _ x
  exact SimpleGraph.lapMatrix_mulVec_eq_zero_iff_forall_reachable (G := G)
