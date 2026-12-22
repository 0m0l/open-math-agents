import OMAStatements.S_mo_144057

theorem OMA.solution : type_of% @OMA.S_mo_144057.main := by
  intro h
  obtain ⟨f, hf⟩ := h (Complex.I • LinearMap.id)
  have him := congrArg (fun g : ℂ →ₗ[ℂ] ℂ => (g 1).im) hf
  simp [smul_eq_mul, Complex.I_im] at him
