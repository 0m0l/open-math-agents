import OMAStatements.S_mo_232200

theorem OMA.solution : type_of% @OMA.S_mo_232200.main := by
  refine ⟨?_, ?_⟩
  · intro a ha0 ha1
    refine ⟨fun r φ => (a * r * Real.cos φ, a * r * Real.sin φ, Real.sqrt (1 - a ^ 2) * r), ?_, ?_⟩
    · intro r φ
      simp [Real.cos_add_two_pi, Real.sin_add_two_pi]
    · intro r φ
      refine ⟨(a * Real.cos φ, a * Real.sin φ, Real.sqrt (1 - a ^ 2)),
        (-a * r * Real.sin φ, a * r * Real.cos φ, 0), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa [mul_assoc, mul_comm, mul_left_comm] using
          ((hasDerivAt_id r).const_mul (a * Real.cos φ))
      · simpa [mul_assoc, mul_comm, mul_left_comm] using
          ((hasDerivAt_id r).const_mul (a * Real.sin φ))
      · simpa [mul_comm] using
          ((hasDerivAt_id r).const_mul (Real.sqrt (1 - a ^ 2)))
      · simpa [mul_assoc, mul_comm, mul_left_comm, neg_mul] using
          ((Real.hasDerivAt_cos φ).const_mul (a * r))
      · simpa [mul_assoc, mul_comm, mul_left_comm] using
          ((Real.hasDerivAt_sin φ).const_mul (a * r))
      · exact hasDerivAt_const φ (Real.sqrt (1 - a ^ 2) * r)
      · have h1 : 0 ≤ 1 - a ^ 2 := by nlinarith
        have hsq : Real.sqrt (1 - a ^ 2) * Real.sqrt (1 - a ^ 2) = 1 - a ^ 2 :=
          Real.mul_self_sqrt h1
        have hsc : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
        nlinarith
      · ring
      · have hsc : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
        nlinarith
  · intro a c₁ c₂ h
    have h0 := h 1 0
    simp only [Real.cos_zero, Real.sin_zero, mul_one, mul_zero, zero_pow two_ne_zero, zero_add,
      add_zero, one_pow] at h0
    nlinarith [sq_nonneg c₂]
