import OMAStatements.S_mo_413968

theorem OMA.solution : type_of% @OMA.S_mo_413968.main := by
  intro c φ hφ
  refine ⟨hφ.const_mul _, ?_⟩
  intro z
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt (Real.exp_pos _)), mul_pow,
    ← mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
  have hexp : c + (2 : ℕ) * (-c / 2) = 0 := by push_cast; ring
  rw [hexp, Real.exp_zero, one_mul]
