import OMAStatements.S_oeis_a289921

-- Adapted from Jagraj Singh's proof of A289921.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3ecd21619b072e5324b29560107d5b11bea4fb64/proofs/oeis-a289921.lean

open OMA.S_oeis_a289921 PowerSeries

-- Clearing the denominator uses the period-ten increments of the weights.
private lemma D :
    (1 + C 2 * X ^ 1 + X ^ 2 - X ^ 10 - C 2 * X ^ 11 - X ^ 12) * denominator =
      1 - C (2 : ℤ) * X ^ 10 - X ^ 11 := by
  ext n
  simp only [add_mul, sub_mul, one_mul, mul_assoc, map_add, map_sub,
    coeff_C_mul, coeff_X_pow_mul', coeff_one, coeff_X_pow, denominator, coeff_mk, weight]
  rcases lt_or_ge n 12 with h | h
  · interval_cases n <;> norm_num
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
    have :
        9 * ((m:ℤ) + 12 + 1) / 10 = 9 * (↑m + 2 + 1) / 10 + 9 ∧
        9 * ((m:ℤ) + 11 + 1) / 10 = 9 * (↑m + 1 + 1) / 10 + 9 ∧
        9 * ((m:ℤ) + 10 + 1) / 10 = 9 * (↑m + 1) / 10 + 9 := by omega
    rcases neg_one_pow_eq_or ℤ m with h | h <;> simp [pow_add, h, this] <;> ring

theorem OMA.solution : type_of% @OMA.S_oeis_a289921.main := by
  -- Multiply by the reciprocal once, then extract coefficients.
  have h := congrArg (· * invOfUnit denominator 1) D
  rw [mul_assoc, mul_invOfUnit _ _ (by simp [denominator, weight]), mul_one,
      sub_mul, sub_mul, one_mul, mul_assoc (C _)] at h
  have r (n : ℕ) := congrArg (coeff n) h
  simp only [map_add, map_sub, coeff_C_mul, coeff_X_pow_mul', coeff_X_pow, coeff_one] at r
  intro n
  unfold a
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hn := r n
    rcases lt_or_ge n 13 with hlt | hge
    · have h0 := r 0
      have h1 := r 1
      have h2 := r 2
      norm_num at h0 h1 h2
      interval_cases n <;> norm_num at hn ⊢ <;> omega
    · -- Above degree 12 the numerator vanishes, leaving two nonnegative terms.
      have h10 := ih (n - 10) (by omega)
      have h11 := ih (n - 11) (by omega)
      split_ifs at hn <;> omega
