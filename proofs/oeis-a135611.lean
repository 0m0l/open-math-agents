import OMAStatements.S_oeis_a135611

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a135611.main) := by
  intro eqn
  have lower (a b : ℝ) (sq : a^2 < b) := Real.lt_sqrt_of_sq_lt sq
  linarith [lower 1.414 2 (by norm_num), lower 1.732 3 (by norm_num), Real.pi_lt_d4]
