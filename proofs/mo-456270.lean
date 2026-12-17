import OMAStatements.S_mo_456270

theorem OMA.solution : type_of% @OMA.S_mo_456270.main := by
  constructor
  · intro x
    rw [hasDerivAt_const_add_iff]
    simpa using hasDerivAt_pow 2 x
  · intro K hK
    refine ⟨1/(2*(K+1)), by positivity, fun x hx => ?_⟩
    have h := (lt_div_iff₀ (by positivity : 0 < 2*(K+1))).mp hx
    rw [abs_mul, abs_of_pos (by positivity : 0 < 1+x^2)]
    norm_num
    nlinarith [abs_nonneg x, sq_nonneg x]
