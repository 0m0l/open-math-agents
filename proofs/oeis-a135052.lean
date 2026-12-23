import OMAStatements.S_oeis_a135052

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a135052.main := by
  intro S G hS _ hG n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have z (k : ℕ) [k.AtLeastTwo] : d⁄dX ℚ (OfNat.ofNat k) = 0 := Derivation.map_natCast _ k
  have h₁ := congrArg (d⁄dX ℚ) hS
  have h₂ := congrArg (d⁄dX ℚ) hG
  simp [Derivation.leibniz, Derivation.leibniz_pow, z] at h₁ h₂
  have h : d⁄dX ℚ G * (-X + 5*X^2 - 4*X^3 - 8*X^4 + 12*X^5 - 4*X^6) +
      G * (-2 + 9*X - 10*X^2 - 4*X^3 + 12*X^4 - 4*X^5) = -2 + 6*X - 8*X^2 + 4*X^3 := by
    have h4 : (-4 : ℚ⟦X⟧) ≠ 0 := fun e => by
      simpa [← map_ofNat (C : ℚ →+* _)] using congrArg constantCoeff e
    refine mul_left_cancel₀ (mul_ne_zero h4 X_ne_zero) ?_
    linear_combination 2*(1 - 4*X + 8*X^3 - 4*X^4)*h₂ - (-4 + 24*X^2 - 16*X^3)*hG -
      S*h₁ + 2*d⁄dX ℚ S*hS
  have h := congrArg (coeff (m+5)) h
  rcases m with _ | m <;>
    simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_derivative,
      ← map_ofNat (C : ℚ →+* _)] at h ⊢ <;>
    linarith
