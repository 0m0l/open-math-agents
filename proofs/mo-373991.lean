import OMAStatements.S_mo_373991

open OMA.S_mo_373991

theorem OMA.solution : type_of% @OMA.S_mo_373991.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ a r c ha hr hlo hhi n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      apply (mul_eq_zero.mp ?_).resolve_left ha
      by_cases hn : n < r - 1
      · exact hlo n hn
      · have h := hhi n (by omega)
        simpa [ih (n + 1 - r) (by omega)] using h
  · dsimp only
    refine ⟨by simp, ?_, ?_⟩
    · intro n
      rw [pow_succ, Nat.factorial_succ, Nat.cast_mul]
      push_cast
      ring
    · intro R hR
      obtain ⟨m, hm⟩ := exists_nat_gt (R ^ 2)
      have hmpos : 0 < m := by
        by_contra! h
        have he : m = 0 := by omega
        rw [he, Nat.cast_zero] at hm
        exact (not_lt_of_ge (sq_nonneg R)) hm
      have lower (j : ℕ) : (m : ℝ) ^ j ≤ ((m + j).factorial : ℝ) := by
        induction j with
        | zero =>
          simpa using (show (1 : ℝ) ≤ (m.factorial : ℝ) by
            exact_mod_cast Nat.factorial_pos m)
        | succ j ih =>
          rw [pow_succ, ← Nat.add_assoc, Nat.factorial_succ, Nat.cast_mul]
          have hcast : (m : ℝ) ≤ ((m + j + 1 : ℕ) : ℝ) := by
            exact_mod_cast (show m ≤ m + j + 1 by omega)
          calc
            (m : ℝ) ^ j * m ≤ ((m + j).factorial : ℝ) * m :=
              mul_le_mul_of_nonneg_right ih (Nat.cast_nonneg m)
            _ ≤ _ := by
              rw [mul_comm (((m + j + 1 : ℕ) : ℝ))]
              exact mul_le_mul_of_nonneg_left hcast (Nat.cast_nonneg _)
      refine ⟨m + m, ?_⟩
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      calc
        R ^ (m + m) = (R ^ 2) ^ m := by rw [← pow_mul, two_mul]
        _ < (m : ℝ) ^ m := pow_lt_pow_left₀ hm (sq_nonneg R) (by omega)
        _ ≤ _ := lower m
  · intro K _ k
    cases k with
    | zero => simp
    | succ k =>
      rw [Polynomial.derivative_X_pow, Nat.succ_sub_one, pow_succ]
      ring
  · intro K _ r k hr hk
    cases k with
    | zero => exact (hk (by simp)).elim
    | succ k =>
      refine ⟨?_, by omega⟩
      rw [Polynomial.derivative_X_pow, Nat.succ_sub_one]
      have he : (Polynomial.X ^ r : Polynomial K) *
          (Polynomial.C ((k + 1 : ℕ) : K) * Polynomial.X ^ k) =
          Polynomial.C ((k + 1 : ℕ) : K) * Polynomial.X ^ (r + k) := by
        rw [pow_add]
        ring
      rw [he, Polynomial.natDegree_C_mul hk, Polynomial.natDegree_X_pow]
      omega
