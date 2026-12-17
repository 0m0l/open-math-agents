import OMAStatements.S_mo_350690

theorem OMA.solution : type_of% @OMA.S_mo_350690.main := by
  intro n hn x h
  have e := (hasDerivAt_pow n x).unique h
  have p := (mul_eq_zero.mp e).resolve_left (by positivity)
  conv_lhs => rw [show n = (n-1)+1 by omega, pow_succ]
  rw [p, zero_mul]
