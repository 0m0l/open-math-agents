import OMAStatements.S_oeis_a269782
open OMA.S_oeis_a269782 PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a269782.main) := by
  rintro ⟨-, -, -, r, h⟩
  generalize a = f at h r
  have h := congrArg (coeff 10) h
  simp [show (1-X)^3*(1+X)^3 = (1-3*X^2+3*X^4-X^6:ℤ⟦X⟧) by ring,
    mul_add, mul_sub, ←mul_assoc, coeff_mul_X_pow', coeff_mul_C, ←map_ofNat C,
    -eq_intCast] at h
  linarith [r 10 (by omega)]
