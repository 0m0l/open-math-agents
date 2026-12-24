import OMAStatements.S_mo_264220

theorem OMA.solution : type_of% @OMA.S_mo_264220.main := by
  rintro Λ ω ⟨s₀, hs₀⟩
  constructor
  · intro h
    have h' : Λ (1 - starRingEnd ℂ s₀) = ω * starRingEnd ℂ (Λ s₀) := by
      simpa only [map_sub, map_one, starRingEnd_apply, star_star, sub_sub_cancel]
        using h (1 - starRingEnd ℂ s₀)
    have hmul : (ω * starRingEnd ℂ ω) * Λ s₀ = 1 * Λ s₀ := by
      have he := h s₀
      rw [h'] at he
      simpa only [map_mul, starRingEnd_apply, star_star, mul_assoc, one_mul] using he.symm
    have hω := mul_right_cancel₀ hs₀ hmul
    have hone : ‖(1 : ℂ)‖ = 1 := by simp [Complex.norm_def]
    have hn : ‖ω‖ * ‖ω‖ = 1 := by
      simpa only [Complex.norm_mul, Complex.norm_conj, hone]
        using congrArg (fun z : ℂ => ‖z‖) hω
    exact (mul_self_inj_of_nonneg (norm_nonneg ω) zero_le_one).mp (hn.trans (one_mul 1).symm)
  · intro h
    have hmul : ω ^ 2 * Λ s₀ = 1 * Λ s₀ := by
      simpa only [sub_sub_cancel, h s₀, pow_two, mul_assoc, one_mul]
        using (h (1 - s₀)).symm
    exact sq_eq_one_iff.mp (mul_right_cancel₀ hs₀ hmul)
