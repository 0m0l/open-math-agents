import OMAStatements.S_mo_381136

theorem OMA.solution : type_of% @OMA.S_mo_381136.main := by
  intro n r hr
  have hn := ne_of_gt hr
  constructor
  · have hd : HasDerivAt (fun u : ℝ => r+u) 1 0 := (hasDerivAt_id (0:ℝ)).const_add r
    have h := (hasDerivAt_const (0:ℝ) (n:ℝ)).fun_div hd (by simpa using hn)
    simpa only [add_zero, zero_mul, mul_one, zero_sub] using h
  · intro u hu
    field_simp [hn, hu]
    ring
