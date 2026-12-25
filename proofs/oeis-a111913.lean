import OMAStatements.S_oeis_a111913

-- Credit: @kellykeegan575-code
-- Clear the denominator and check the high coefficients directly.
open OMA.S_oeis_a111913 PowerSeries

theorem OMA.solution : type_of% @OMA.S_oeis_a111913.main := by
  intro n
  unfold a
  set Q : ℚ⟦X⟧ := (X - 1) * (X + 1) * (X^8 - X^4 + 1)
  symm
  rw [← sub_eq_zero, ← coeff_mul_X_pow _ 24 n, ← map_sub, ← mul_sub_one,
      show (X:ℚ⟦X⟧)^24 - 1 = Q * ((X^4+1)*(X^10+X^8+X^6+X^4+X^2+1)) by
        unfold Q; ring,
      ← mul_assoc, mul_assoc _ Q⁻¹ Q, PowerSeries.inv_mul_cancel Q (by simp [Q]), mul_one]
  ring_nf
  simp only [← map_ofNat (C : ℚ →+* ℚ⟦X⟧), map_add, map_sub, map_neg, coeff_mul_C]
  simp (disch := omega) [coeff_X_pow, coeff_X, if_neg]
