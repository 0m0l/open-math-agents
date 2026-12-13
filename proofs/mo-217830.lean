import OMAStatements.S_mo_217830

theorem OMA.solution : type_of% @OMA.S_mo_217830.main := by
  intro k A h
  have h1 := congrArg Matrix.det h
  rw [Matrix.det_transpose, Matrix.det_neg] at h1
  simp [pow_succ, pow_mul] at h1
  linarith
