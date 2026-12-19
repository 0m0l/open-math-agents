import OMAStatements.S_oeis_a322056

open PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a322056.main) := by
  rintro ⟨h, g⟩
  have e := congrArg (coeff 10) g
  rw [show ((1 - X) ^ 2 * (1 + X) ^ 2 * (1 + X ^ 2) ^ 2 : ℤ⟦X⟧) = X ^ 8 - X ^ 4 - X ^ 4 + 1 by ring] at e
  simp [mul_add, mul_sub, coeff_mul_X_pow'] at e
  simp only [← map_ofNat C, coeff_C, constantCoeff_C] at e
  have := h 10 (by norm_num)
  norm_num at this e
  omega
