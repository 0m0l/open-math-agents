import OMAStatements.S_oeis_a158196
/-!
Mathar's recurrence for A158196. The coefficient argument follows ivillar
and jacksundaynature; kernl applied polynomial normalization to an earlier
scaled identity. Here a single cancellation of X gives a quadratic relation
for G and S. Differentiating it together with S² = 1 − 4X eliminates S and S′.
-/

open PowerSeries

theorem OMA.solution : type_of% @OMA.S_oeis_a158196.main := by
  intro S c G h1 _ h2 h3 n hn
  let : CharZero ℚ⟦X⟧ := (constantCoeff (R := ℚ)).charZero
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have z (k : ℕ) [k.AtLeastTwo] : d⁄dX ℚ (OfNat.ofNat k) = 0 := Derivation.map_natCast _ k
  have hD : (-6 * X + 32 * X^2) * G = -1 + 4 * X + (1 - 8 * X) * S := by
    apply mul_left_cancel₀ (X_ne_zero (R := ℚ))
    grind
  have e1 := congrArg (d⁄dX ℚ) h1
  have e2 := congrArg (d⁄dX ℚ) hD
  simp [Derivation.leibniz, Derivation.leibniz_pow, z] at e1 e2
  have h : d⁄dX ℚ G * (-3 * X + 52 * X^2 - 288 * X^3 + 512 * X^4) +
      G * (-3 + 38 * X - 176 * X^2 + 256 * X^3) = -3 + 20 * X - 32 * X^2 := by
    grind
  have h := congrArg (coeff (m + 3)) h
  rcases m with _ | m <;>
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_derivative,
    ← map_ofNat (C : ℚ →+* _)] at h ⊢ <;> linarith
