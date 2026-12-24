import OMAStatements.S_mo_376961

open OMA.S_mo_376961

theorem OMA.solution : type_of% @OMA.S_mo_376961.main := by
  intro α σ μ hα _ hμ
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro u
    simp
  · intro t
    simp [Real.zero_rpow hα.ne']
  · intro t u
    rw [mul_neg, abs_neg]
  · intro t₁ t₂ u
    rw [← Real.exp_add]
    congr 1
    ring
  · intro u
    have hrate : -(α * μ) < 0 := neg_lt_zero.mpr (mul_pos hα hμ)
    have hfun (s : ℝ) :
        |Real.exp (-μ * s) * σ * u| ^ α =
          Real.exp (-(α * μ) * s) * |σ * u| ^ α := by
      rw [mul_assoc, abs_mul, abs_of_pos (Real.exp_pos _),
        Real.mul_rpow (Real.exp_pos _).le (abs_nonneg _), ← Real.exp_mul]
      congr 2
      ring
    simp_rw [hfun]
    rw [MeasureTheory.integral_mul_const, integral_exp_mul_Ioi hrate]
    simp [div_eq_mul_inv, mul_comm]
