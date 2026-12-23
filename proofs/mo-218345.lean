import OMAStatements.S_mo_218345

open OMA.S_mo_218345

theorem OMA.solution : type_of% @OMA.S_mo_218345.main := by
  refine ⟨fun _ => Set.Icc (-1 : ℝ) 1, Real.sin, fun _ => rfl, ?_, ?_⟩
  · intro t
    rw [Real.deriv_sin]
    exact ⟨Real.hasDerivAt_sin t, Real.neg_one_le_cos _, Real.cos_le_one _⟩
  · rintro ⟨F, hF⟩
    have h0 := hF 0
    have hp := hF Real.pi
    rw [Real.deriv_sin, Real.sin_zero, Real.cos_zero] at h0
    rw [Real.deriv_sin, Real.sin_pi, Real.cos_pi] at hp
    linarith
