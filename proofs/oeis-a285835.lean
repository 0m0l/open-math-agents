import OMAStatements.S_oeis_a285835

/-! Disproof of the conjecture package of A285835 (Colin Barker, Apr 28 2017).
The denominator (1 - x)(1 + x)(1 - 2x)(1 + 2x)(1 - 2x^2) expands to 1 - 7x^2 + 14x^4 - 8x^6, so the
generating-function identity forces a(8) - 7 a(6) + 14 a(4) - 8 a(2) = 192 (the coefficient of x^8 of the
numerator), while the recurrence claimed for n > 6 says that this combination vanishes at n = 8.
(Same coefficient-comparison pattern as the merged proofs/oeis-a270079.lean.) -/

open OMA.S_oeis_a285835 PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a285835.main) := by
  rintro ⟨h, -, -, r⟩
  generalize a = f at h r
  rw [show ((1 - X) * (1 + X) * (1 - 2 * X) * (1 + 2 * X) * (1 - 2 * X ^ 2) : ℚ⟦X⟧) =
    1 - 7 * X ^ 2 + 14 * X ^ 4 - 8 * X ^ 6 by ring] at h
  have h := congrArg (coeff 8) h
  simp [mul_add, mul_sub, ← mul_assoc, coeff_mul_X_pow', ← map_ofNat (C : ℚ →+* _)] at h
  have := r 8 (by norm_num)
  norm_num at this
  linarith
