import OMAStatements.S_oeis_a221212
open OMA.S_oeis_a221212 PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a221212.main) := by
  rintro ⟨hX, h⟩
  generalize a = f at h hX
  have := congrArg (coeff 7) h
  rw [show ∀ S : ℤ⟦X⟧, S * ((X ^ 2 - X - 1) * (X ^ 2 + X - 1)) =
      S + X ^ 2 * S * C (-3) + X ^ 4 * S from fun S => by simp; ring,
    show (-X * (X + 1) * (X ^ 7 - X ^ 6 - X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 - 2 * X - 1) : ℤ⟦X⟧) =
      X + 3 * X ^ 2 + X ^ 3 - 2 * X ^ 4 - 2 * X ^ 5 + 2 * X ^ 7 - X ^ 9 by ring] at this
  simp only [← map_ofNat (C (R := ℤ)), map_add, map_sub, coeff_mul_C, coeff_X_pow_mul',
    coeff_X_pow, coeff_mk, coeff_C_mul, coeff_X, coeff_one] at this
  have := hX 7 (by norm_num)
  norm_num at *
  omega
