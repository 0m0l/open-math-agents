import OMAStatements.S_oeis_a377097
open PowerSeries

-- At n = 1 simp expands A^5, A^7, A^8 by pow_succ and coeff_mul into coefficients of A;
-- the three conditions are then linear in [x^2] A, [x^3] A and inconsistent (linarith).
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a377097.main) := by
  rintro ⟨A, h0, h1, hc, hd, h3⟩
  have := hc 1 le_rfl
  have := hd 1 le_rfl
  have := h3 1 le_rfl
  simp [pow_succ, coeff_mul, Finset.Nat.sum_antidiagonal_succ, coeff_zero_eq_constantCoeff, h0, h1] at *
  linarith
