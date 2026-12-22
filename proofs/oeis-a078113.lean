import OMAStatements.S_oeis_a078113

-- Problem: A078113, Barker's g.f. as printed has the wrong sign: it gives a(1) = -2, but a(1) is a natural number.
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! The denominator (x-1)(2x^2-1) = 1 - x - 2x^2 + 2x^3 has constant coefficient 1, so the
coefficient of x^1 of the left side is a(1) (the coefficient of x^0 of the series is 0), while
on the right side it is -2. -/

open OMA.S_oeis_a078113 PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a078113.main) := by
  rintro ⟨-, -, h⟩
  rw [show ((X - 1) * (2 * X ^ 2 - 1) : ℚ⟦X⟧) = 1 - X ^ 1 - 2 * X ^ 2 + 2 * X ^ 3 by ring] at h
  have h := congrArg (coeff 1) h
  simp [mul_add, mul_sub, ← mul_assoc, coeff_mul_X_pow', ← map_ofNat (C : ℚ →+* _)] at h <;>
  linarith [(a 1).cast_nonneg (α := ℚ)]
