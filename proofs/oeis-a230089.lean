import OMAStatements.S_oeis_a230089

/-! Reduce the complex powers modulo four. Adapted from the proof on Left to Solve main. -/

open OMA.S_oeis_a230089 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a230089.main := by
  have key (F : ℤ⟦X⟧) : F * ((X - 1) ^ 2 * (X + 1) ^ 2 * (X ^ 2 + 1)) = X^6*F - X^4*F - X^2*F + F := by ring
  refine ⟨fun n hn => ?_, ?_⟩
  · have h (x : ℂ) (hx : x ^ 4 = 1) := pow_eq_pow_mod n hx
    rw [h (-1) (by norm_num), h (-Complex.I) (by rw [neg_pow, Complex.I_pow_four]; norm_num),
      h Complex.I Complex.I_pow_four]
    simp only [a, Nat.dvd_iff_mod_eq_zero, show n % 2 = n % 4 % 2 by omega]
    generalize hm : n % 4 = k
    have hk : k < 4 := by omega
    interval_cases k <;> norm_num [Complex.I_pow_three, neg_pow]
  rw [key, show (-X * (4 * X ^ 5 - X ^ 4 - 2 * X ^ 3 - 2 * X ^ 2 - 2 * X - 1) : ℤ⟦X⟧) = -X^6-X^6-X^6-X^6+X^5+X^4+X^4+X^3+X^3+X^2+X^2+X^1 by ring]
  ext n
  rcases lt_or_ge n 7 with h | h
  · interval_cases n <;> simp [coeff_X_pow_mul', coeff_X_pow, coeff_X, a]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
    simp [coeff_X_pow_mul', coeff_X_pow, coeff_X, a]
    split_ifs <;> omega

