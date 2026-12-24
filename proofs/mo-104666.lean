import OMAStatements.S_mo_104666

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_104666.main := by
  intro R _ _ t ht hu I
  refine ⟨Ideal.Quotient.mk I X, ?_, ht, ?_⟩
  · intro h
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h
    obtain ⟨p, hp⟩ := h
    have h1 : X * 1 = X * (C t * p) := by linear_combination hp
    have h2 : (1 : R[X]) = C t * p := mul_left_cancel₀ X_ne_zero h1
    have : IsUnit (C t) := ⟨⟨C t, p, h2.symm, by rw [mul_comm]; exact h2.symm⟩, rfl⟩
    exact hu (Polynomial.isUnit_C.mp this)
  · rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span rfl
