import OMAStatements.S_oeis_a146955

open Finset Polynomial OMA.S_oeis_a146955

-- The preceding proof by @ivillar sums the same two polynomial contributions.
-- The degree bound lets us take the whole coefficient sum by evaluating at 1.
theorem OMA.solution : type_of% @OMA.S_oeis_a146955.main := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hp : (p (k + 1)).natDegree ≤ k + 1 := by
    rw [p, if_neg (Nat.succ_ne_zero _)]
    refine natDegree_add_le_of_degree_le ?_ ((natDegree_C_mul_le _ _).trans ?_)
    · refine natDegree_pow_le.trans_eq ?_
      rw [← C_1, natDegree_X_add_C, mul_one]
    · refine natDegree_sum_le_of_forall_le _ _ fun m hm => (natDegree_C_mul_le _ _).trans ?_
      exact natDegree_add_le_of_degree_le
        ((natDegree_X_pow_le _).trans (by have := mem_Icc.mp hm; omega))
        ((natDegree_X_pow_le _).trans (Nat.sub_le _ _))
  have hS (j : ℕ) : ∑ m ∈ Icc 1 j, ((2 : ℚ) ^ m + 2 * m) * 2 =
      2 * (2 ^ (j + 1) - 2 + ((j : ℚ) + 1) * j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [sum_Icc_succ_top (by omega), ih]
      push_cast
      ring
  have hk : (2 : ℚ) ^ (((k + 1 : ℕ) : ℤ) - 4) = 2 ^ (k + 1) / 16 := by
    rw [zpow_sub₀ (by norm_num), zpow_natCast]
    norm_num
  rw [show rowSum (k + 1) = (p (k + 1)).eval 1 by
    simp [rowSum, eval_eq_sum_range' (Nat.lt_succ_of_le hp)]]
  rw [p, if_neg (by omega), hk]
  simp [eval_finsetSum, one_add_one_eq_two, hS]
  push_cast
  ring
