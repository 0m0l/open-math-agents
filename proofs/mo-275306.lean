import OMAStatements.S_mo_275306

theorem OMA.solution : type_of% @OMA.S_mo_275306.main := by
  intro alpha N ha0 ha1 hN
  have h1 : (1 - alpha) ≠ 0 := (by linarith : (0:ℝ) < 1 - alpha).ne'
  have h2 : (2 - alpha) ≠ 0 := (by linarith : (0:ℝ) < 2 - alpha).ne'
  rw [integral_rpow (Or.inl (by linarith)), integral_rpow (Or.inl (by linarith))]
  rw [show -alpha + 1 = 1 - alpha by ring, show 1 - alpha + 1 = 2 - alpha by ring,
    Real.zero_rpow h1, Real.zero_rpow h2]
  have hNN : N ^ (2 - alpha) = N * N ^ (1 - alpha) := by
    rw [show 2 - alpha = 1 + (1 - alpha) by ring, Real.rpow_add hN, Real.rpow_one]
  rw [hNN]
  field_simp
  ring
