import OMAStatements.S_oeis_a289921

-- Adapted from Jagraj Singh's proof of A289921.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3ecd21619b072e5324b29560107d5b11bea4fb64/proofs/oeis-a289921.lean

open OMA.S_oeis_a289921 PowerSeries

-- Clearing the denominator uses the period-ten increments of the weights.
private lemma D :
    (1 + C 2 * X ^ 1 + X ^ 2 - X ^ 10 - C 2 * X ^ 11 - X ^ 12) * denominator =
      1 - C (2 : ℤ) * X ^ 10 - X ^ 11 := by
  have q k : weight (k+10) = weight k + 9 := by unfold weight; omega
  ext n
  simp only [add_mul, sub_mul, one_mul, mul_assoc, map_add, map_sub,
    coeff_C_mul, coeff_X_pow_mul', coeff_one, coeff_X_pow, denominator, coeff_mk]
  rcases lt_or_ge n 12 with h | h
  · interval_cases n <;> norm_num [weight]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
  simp [pow_succ,q]
  ring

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
    by_cases h : n < 13
    · have h0 := r 0
      have h1 := r 1
      have h2 := r 2
      norm_num at h0 h1 h2
      interval_cases n <;> norm_num at hn ⊢ <;> omega
    have := ih (n - 10) (by omega)
    have := ih (n - 11) (by omega)
    split_ifs at hn <;> omega
