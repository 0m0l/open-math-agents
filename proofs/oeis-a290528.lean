import OMAStatements.S_oeis_a290528

/-! Disproof of the conjecture package of A290528 (Colin Barker, Aug 05 2017).
The generating-function identity forces the coefficient of x^6 of (1 - x)(1 - 2x)(1 + 2x)(1 - 2x^2) A(x),
namely a(6) - a(5) - 6 a(4) + 6 a(3) + 8 a(2) - 8 a(1), to be 48, while the recurrence claimed for n > 4
says that the same combination vanishes at n = 6. (Same coefficient-comparison pattern as the merged
proofs/oeis-a270079.lean.) -/

open OMA.S_oeis_a290528 PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a290528.main) := by
  rintro ⟨h, -, -, r⟩
  generalize a = f at h r
  rw [show ((1 - X) * (1 - 2 * X) * (1 + 2 * X) * (1 - 2 * X ^ 2) : ℚ⟦X⟧) =
    1 - X ^ 1 - 6 * X ^ 2 + 6 * X ^ 3 + 8 * X ^ 4 - 8 * X ^ 5 by ring] at h
  have h := congrArg (coeff 6) h
  simp [mul_add, mul_sub, ← mul_assoc, coeff_mul_X_pow', ← map_ofNat (C : ℚ →+* _)] at h
  have := r 6 (by norm_num)
  norm_num at this
  linarith
