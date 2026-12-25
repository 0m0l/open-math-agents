import OMAStatements.S_mo_49616

theorem OMA.solution : type_of% @OMA.S_mo_49616.main := by
  intro X _ _ f
  simp [Matrix.trace, Matrix.diag, Finset.sum_boole, eq_comm]
