import OMAStatements.S_mo_451573

theorem OMA.solution : type_of% @OMA.S_mo_451573.main := by
  intro R K _ _ i t ht hi
  refine ⟨⟨Ideal.Quotient.mk _ 1, ?_⟩, ?_⟩
  · intro h
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h
    exact ht (isUnit_iff_dvd_one.mpr h)
  · intro V _ _ f hf x
    have h0 : (Ideal.Quotient.mk (Ideal.span ({t} : Set R)) t) = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span rfl
    have := hf t x
    rw [h0, zero_mul, map_zero] at this
    exact (smul_eq_zero.mp this.symm).resolve_left hi
