import OMAStatements.S_oeis_a342957

open OMA.S_oeis_a342957

theorem OMA.solution : type_of% @OMA.S_oeis_a342957.main := by
  constructor
  · intro n p q hp hq hsum
    have h : A342956 (p * q) = n := by
      rw [A342956, (Nat.perm_primeFactorsList_mul hp.ne_zero hq.ne_zero).sum_eq,
        Nat.primeFactorsList_prime hp, Nat.primeFactorsList_prime hq]
      simp [← hsum, ArithmeticFunction.cardFactors_apply_prime_pow Nat.prime_two]
    refine ⟨h, Nat.sInf_le ⟨mul_pos hp.pos hq.pos, h⟩, ?_⟩
    have := four_mul_le_sq_add p q
    rcases n with _ | m
    · have := hp.two_le
      rw [pow_zero] at hsum
      omega
    rw [← hsum, pow_succ 2 m] at this
    rw [show 2 * (m + 1) - 2 = m * 2 by omega, pow_mul]
    nlinarith
  · intro g n hn
    have := Nat.pow_le_pow_right two_pos hn
    exact g _ (by omega) (Nat.even_pow.mpr ⟨even_two, by omega⟩)
