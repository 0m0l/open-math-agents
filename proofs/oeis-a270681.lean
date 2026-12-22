import OMAStatements.S_oeis_a270681

/-! Disproof of the conjecture package of A270681 (Colin Barker, Mar 21 2016).
The denominator (1 - x)^3 (1 + x)^2 expands to 1 - x - 2x^2 + 2x^3 + x^4 - x^5, so the generating-function
identity forces a(6) - a(5) - 2 a(4) + 2 a(3) + a(2) - a(1) = -1 (the coefficient of x^6 of the numerator),
while the recurrence claimed for n > 4 says that this combination vanishes at n = 6. (Same
coefficient-comparison pattern as the merged proofs/oeis-a270079.lean.) -/

open OMA.S_oeis_a270681 PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a270681.main) := by
  rintro ⟨-, -, -, r, h⟩
  generalize a = f at h r
  have h := congrArg (coeff 6) h
  simp [show ((1 - X) ^ 3 * (1 + X) ^ 2 : ℚ⟦X⟧) = 1 - X ^ 1 - X ^ 2 - X ^ 2 + X ^ 3 + X ^ 3 + X ^ 4 - X ^ 5 by ring,
    mul_add, mul_sub, coeff_mul_X_pow', ← map_ofNat (C : ℚ →+* _)] at h
  have := r 6 (by norm_num)
  norm_num at this
  linarith
