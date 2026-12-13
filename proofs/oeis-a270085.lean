import OMAStatements.S_oeis_a270085

/-! Disproof of the conjecture package of A270085 (Colin Barker, Mar 11 2016): the recurrence is claimed from too
small an index. The generating-function identity fixes the coefficient of x^10 of D(x) A(x) to be the
numerator coefficient 4, while the recurrence at n = 10 says that the same combination vanishes.
(Same coefficient-comparison pattern as the merged proofs/oeis-a270079.lean.) -/

open OMA.S_oeis_a270085 PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a270085.main) := by
  rintro ⟨-, -, -, r, h⟩
  generalize a = f at h r
  have h := congrArg (coeff 10) h
  simp [show ((1 - X) ^ 4 * (1 + X) ^ 3 : ℚ⟦X⟧) =
    1 - X ^ 1 - X ^ 2 - X ^ 2 - X ^ 2 + X ^ 3 + X ^ 3 + X ^ 3 + X ^ 4 + X ^ 4 + X ^ 4 - X ^ 5 - X ^ 5 - X ^ 5 - X ^ 6 + X ^ 7 by ring,
    mul_add, mul_sub, coeff_mul_X_pow', ← map_ofNat (C : ℚ →+* _)] at h
  have := r 10 (by norm_num)
  norm_num at this
  linarith
