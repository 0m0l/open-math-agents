import OMAStatements.S_mo_459064

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_459064.main) := by
  intro h
  simp only [Complex.norm_mul_sin_arg, Complex.norm_mul_cos_arg, Complex.tan_arg] at h
  have hs : (1 : ℂ) + 2 * Complex.I ≠ 0 := by
    intro he
    have := congrArg Complex.re he
    norm_num at this
  have he := h 1 (2 * Complex.I) one_ne_zero
    (mul_ne_zero (by norm_num) Complex.I_ne_zero) hs (by norm_num)
  norm_num at he
