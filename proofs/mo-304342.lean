import OMAStatements.S_mo_304342

theorem OMA.solution : type_of% @OMA.S_mo_304342.main := by
  simp [funext_iff, Fin.forall_fin_succ, OMA.S_mo_304342.A, Matrix.mulVec, dotProduct, Fin.sum_univ_six]
