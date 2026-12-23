import OMAStatements.S_mo_300668

theorem OMA.solution : type_of% @OMA.S_mo_300668.main := by
  refine ⟨1, -1, ?_, ?_⟩
  · rintro ⟨g, hg⟩
    have hval : ((g ^ 2 * 1 : ℝˣ) : ℝ) = ((-1 : ℝˣ) : ℝ) := congrArg Units.val hg
    simp only [mul_one, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one] at hval
    have hpos : (0 : ℝ) ≤ (g : ℝ) ^ 2 := sq_nonneg (g : ℝ)
    linarith
  · refine ⟨Units.mk0 Complex.I Complex.I_ne_zero, ?_⟩
    apply Units.ext
    simp [Complex.I_sq]
