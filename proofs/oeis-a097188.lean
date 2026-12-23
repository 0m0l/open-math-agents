import OMAStatements.S_oeis_a097188

-- Problem: A097188: G.f. A(x) satisfies A057083(x*A(x)) = A(x) and so equals the ratio of the g.f.s of any two adjacent diagonals of triangle A097186.
-- Credit: @ivillar (argument of the merged proof: differentiate the algebraic equation for G,
-- eliminate to the first-order ODE (x - 9x²)G' + (1 - 6x)G = 1, and read off coefficients)

/-! Differentiating `G (1 - 3xG + 3x²G²) = 1` and combining with the equation itself gives
`(1 - 3xG)² ((x - 9x²) G' + (1 - 6x) G - 1) = 0`; the first factor has constant term 1, so the
ODE holds, and its coefficient of `x^n` is the recurrence. -/

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a097188.main := by
  intro G hG n hn
  have hd := congrArg (d⁄dX ℚ) hG
  have d3 : d⁄dX ℚ (3 : ℚ⟦X⟧) = 0 := (d⁄dX ℚ).map_natCast 3
  simp [Derivation.leibniz, d3] at hd
  have h1 : 1 - 3 * X * G ≠ 0 := fun h => by simpa using congrArg constantCoeff h
  have := (mul_eq_zero.mp (by linear_combination hG + (X - 9 * X ^ 2) * hd :
    (1 - 3 * X * G) ^ 2 * (X * d⁄dX ℚ G - 9 * (X * (X * d⁄dX ℚ G)) + G - 6 * (X * G) - 1) = 0)).resolve_left (pow_ne_zero 2 h1)
  have hX k : coeff k (X * d⁄dX ℚ G) = k * coeff k G := by cases k <;> simp [coeff_derivative, mul_comm]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [← map_ofNat C 9, ← map_ofNat C 6] at this
  have := congrArg (coeff (m + 1)) this
  simp [coeff_C_mul, hX] at this
  push_cast
  linear_combination this
