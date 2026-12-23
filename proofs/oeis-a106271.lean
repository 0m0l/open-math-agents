import OMAStatements.S_oeis_a106271

-- Credit: @vavo. Uses the generating-function identities from @Genbox's proof.
-- Combining the derivatives directly gives the equation in coefficient-ready form.

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a106271.main := by
  intro S c G hS _ hc h3 n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have e (k : ℕ) [k.AtLeastTwo] : (OfNat.ofNat k : ℚ⟦X⟧) = C (OfNat.ofNat k) := (map_ofNat C k).symm
  have hG : (2*X - 2*X^2)*G = -1 + 4*X + (1)*S := by
    linear_combination (2*X)*h3 + (S)*hc + (-1)*hS
  have t (i : ℕ) : coeff i (X * derivative ℚ G) = i * coeff i G := by
    cases i <;> simp [coeff_derivative, mul_comm]
  have h1 := congrArg (derivative ℚ) hS
  have h2 := congrArg (derivative ℚ) hG
  simp [e, Derivation.leibniz] at h1 h2
  simp only [map_ofNat] at h1 h2
  have key : 4 * (X * derivative ℚ G) - 20 * (X * (X * derivative ℚ G)) +
      16 * (X ^ 2 * (X * derivative ℚ G)) + 4 * G - 16 * (X * G) + 24 * (X ^ 2 * G) =
        4 - 16 * X := by
    linear_combination (2 - 8 * X) * h2 + 4 * hG + S * h1 - 2 * derivative ℚ S * hS
  have h := congrArg (coeff (m+2)) key
  simp [e, coeff_C_mul, t, coeff_X_pow_mul'] at h ⊢
  linear_combination h/(4)
