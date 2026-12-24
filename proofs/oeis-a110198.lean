import OMAStatements.S_oeis_a110198

-- Credit: @vavo. The linear equation is factored by the named radicand.

open OMA.S_oeis_a110198 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a110198.main := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hS : S ^ 2 = R := by
    rw [S, ← coe_substAlgHom (.of_constantCoeff_zero' (by simp [R])), ← map_pow, sq (PowerSeries.binomialSeries ℚ _), ← binomialSeries_add, show (1/2+1/2:ℚ) = (1:ℕ) by norm_num, binomialSeries_nat, pow_one, map_add, map_one, substAlgHom_X]
    ring
  simp only [a]
  generalize hd : (_ * _⁻¹ : ℚ⟦X⟧) = G
  have hG := (PowerSeries.eq_mul_inv_iff_mul_eq (by simp [← map_ofNat C])).1 hd.symm
  have h1 := congrArg (d⁄dX ℚ) hS
  have h2 := congrArg (d⁄dX ℚ) hG
  simp [R, ← map_ofNat C, Derivation.leibniz] at h1 h2
  simp only [map_ofNat] at h1 h2
  have hR : R ≠ 0 := fun h => by simpa [R] using congrArg constantCoeff h
  have key : (2 - 6*X + 2*X^2 - 2*X^3 + 6*X^4 - 2*X^5)*(X*d⁄dX ℚ G) + (-4*X + 4*X^2 - 2*X^3 + 14*X^4 - 6*X^5)*G = 0 :=
    mul_left_cancel₀ hR (by
      linear_combination (norm := (simp only [R]; ring))
        X * (2 * R * h2 - (-2 - 2*X - 6*X^2 + 4*X^3) * hG +
          S * h1 - 2 * (d⁄dX ℚ S) * hS))
  have t (i : ℕ) : coeff i (X * d⁄dX ℚ G) = i * coeff i G := by
    cases i <;> simp [coeff_derivative, mul_comm]
  have h := congrArg (coeff (m+5)) key
  simp [← map_ofNat C, add_mul, sub_mul, mul_assoc, coeff_C_mul, t, coeff_X_pow_mul'] at h ⊢
  linear_combination h/2
