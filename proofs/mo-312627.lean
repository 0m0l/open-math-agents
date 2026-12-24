import OMAStatements.S_mo_312627

theorem OMA.solution : type_of% @OMA.S_mo_312627.main := by
  intro K _
  simp only
  constructor
  · rw [← map_pow, Ne, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    intro h
    have := Polynomial.natDegree_le_of_dvd h (by simp)
    simp at this
  · rw [← map_pow, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact ⟨1, by ring⟩
