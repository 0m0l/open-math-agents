import OMAStatements.S_mo_334241

theorem OMA.solution : type_of% @OMA.S_mo_334241.main := by
  intro R _ I h
  ext x
  simp only [Set.mem_ofPred_eq, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton,
    dvd_def, Submodule.mem_colon_singleton, smul_eq_mul]
  grind [mul_comm]
