import OMAStatements.S_mo_356324

theorem OMA.solution : type_of% @OMA.S_mo_356324.main := by
  intro n w α z
  dsimp
  rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.diagonal_sub, Matrix.det_diagonal]
  rfl
