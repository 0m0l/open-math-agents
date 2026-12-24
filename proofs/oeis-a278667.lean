import OMAStatements.S_oeis_a278667

/-!
# A278667: the conjectured package is inconsistent

The denominator of the generating function expands to
`1 - 2*X^1 - X^4 + 2*X^5`,
which is the characteristic polynomial of the claimed recurrence.
So the coefficient of `X ^ 10` of the generating-function identity says that
`a 10 - 2 a 9 - a 6 + 2 a 5 = 64`,
while the recurrence at `n = 10` says that the same expression is `0`.
No value of the sequence has to be computed.
-/

open PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a278667.main) := by
  rintro ⟨r, h⟩
  apply_fun coeff 10 at h
  simp [mul_add, mul_sub, ← mul_assoc, coeff_mul_X_pow', coeff_X, coeff_mul_C,
    ← map_ofNat (C : ℤ →+* _), -eq_intCast] at h
  linarith [r 10 (by decide)]
