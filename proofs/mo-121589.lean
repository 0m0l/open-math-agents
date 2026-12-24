import OMAStatements.S_mo_121589
/-- exp(2πim(τ+1)) = exp(2πimτ)·exp(m·2πi) and the second factor is 1. -/
theorem OMA.solution : type_of% @OMA.S_mo_121589.main := by
  intro m τ
  show Complex.exp (2 * (Real.pi : ℂ) * Complex.I * m * (τ + 1)) =
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * m * τ)
  have h : 2 * (Real.pi : ℂ) * Complex.I * m * (τ + 1) =
      2 * (Real.pi : ℂ) * Complex.I * m * τ + (m : ℕ) * (2 * Real.pi * Complex.I) := by ring
  rw [h, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
