import OMAStatements.S_mo_363030

theorem OMA.solution : type_of% @OMA.S_mo_363030.main := by
  intro n m x _ hx0 hx1
  unfold OMA.S_mo_363030.L
  dsimp only
  rw [abs_mul, abs_mul]
  have hsgn : |(if m < 0 then (1 : ℝ) else (-1 : ℝ) ^ m.natAbs)| = 1 := by
    split_ifs <;> simp
  have hnf : 0 ≤ OMA.S_mo_363030.normFactor n m.natAbs * Real.sqrt ((1 - x ^ 2) ^ m.natAbs) := by
    unfold OMA.S_mo_363030.normFactor
    positivity
  rw [hsgn, one_mul, abs_of_nonneg hnf]
  refine mul_le_mul_of_nonneg_left ?_ hnf
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  refine Finset.sum_le_sum fun j _ => ?_
  have hc : 0 ≤ OMA.S_mo_363030.c n m.natAbs j := by
    unfold OMA.S_mo_363030.c
    positivity
  rw [abs_mul, abs_mul, abs_neg_one_pow, one_mul, abs_of_nonneg hc]
  rw [abs_of_nonneg (pow_nonneg hx0 _)]
  exact mul_le_of_le_one_right hc (pow_le_one₀ hx0 hx1)
