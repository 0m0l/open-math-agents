import OMAStatements.S_oeis_a128057
open PowerSeries
theorem OMA.solution : type_of% @OMA.S_oeis_a128057.main := by
  intro S G hS _ hG n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have z (k : ℕ) [k.AtLeastTwo] : d⁄dX ℚ (OfNat.ofNat k) = 0 := Derivation.map_natCast _ k
  -- Differentiate G*S = 1+X directly and eliminate S' with the square relation.
  have h1 := congr(d⁄dX ℚ $hS)
  have h2 := congr(d⁄dX ℚ $hG)
  simp [Derivation.leibniz, Derivation.leibniz_pow, z] at h1 h2
  have h : d⁄dX ℚ G * (1 + X + 4*X^2 + 4*X^3) + G * (-1 + 4*X) = 0 := by
    apply mul_left_cancel₀ (show (2 : ℚ⟦X⟧) ≠ 0 from ne_of_apply_ne constantCoeff (by simp [← map_ofNat C]))
    linear_combination 2*(1+X)*S*h2 - (1+X)*G*h1 +
      2*(G-(1+X)*d⁄dX ℚ G)*hS - 2*S*hG
  have d1 := congr(d⁄dX ℚ $h)
  simp [Derivation.leibniz, Derivation.leibniz_pow, z] at d1
  -- Combine the equation with its derivative to get a three-term recurrence.
  have h := congrArg (coeff (m+2)) (mul_left_cancel₀ (show (1 + X : ℚ⟦X⟧) ≠ 0 from ne_of_apply_ne constantCoeff (by simp)) (by linear_combination -4*X*h + 5*X^2*d1) : d⁄dX ℚ (d⁄dX ℚ G) * (5*X^2 + 20*X^4) + d⁄dX ℚ G * (-4*X + 44*X^3) + G * (4*X) = 0)
  rcases m with _|_|m <;>
  simp [pow_succ, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_derivative, ← map_ofNat (C : ℚ →+* _)] at h ⊢ <;>
  linarith

