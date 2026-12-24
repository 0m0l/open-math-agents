import OMAStatements.S_oeis_a342957

-- Credit: @huangxp12
-- Statement and first proof: @sobrien032 (PR 60897).
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/292990
-- Thanks to @V16-git for the prime-power simplification and infimum witness.
-- Compare four times the product with the square of the sum, then use
-- n < 2^n directly for the Goldbach hypothesis.

open OMA.S_oeis_a342957

theorem OMA.solution : type_of% @OMA.S_oeis_a342957.main := by
  constructor
  · intro n p q hp hq h
    have e : A342956 (p * q) = n := by
      simp [A342956, (Nat.perm_primeFactorsList_mul hp.ne_zero hq.ne_zero).sum_eq,
        Nat.primeFactorsList_prime, hp, hq, ← h,
        ArithmeticFunction.cardFactors_apply_prime_pow Nat.prime_two]
    refine ⟨e, Nat.sInf_le ⟨mul_pos hp.pos hq.pos, e⟩, ?_⟩
    have := four_mul_le_sq_add p q
    rw [← h, ← pow_mul] at this
    have b := Nat.pow_le_pow_right two_pos (show n * 2 ≤ 2 * n - 2 + 2 by omega)
    rw [pow_add] at b
    nlinarith
  · intro g n h
    exact g _ (h.trans_lt Nat.lt_two_pow_self) (by simp [Nat.even_pow]; omega)
