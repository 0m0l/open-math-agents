import OMAStatements.S_arxiv_1909_00459

open OMA.S_arxiv_1909_00459 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1909_00459.main) := by
  intro h
  have he := Real.exp_pos 1
  have H := h 10 (by norm_num) (Real.exp 1) (Real.exp 1) he.le he.le
  unfold f at H
  have e10 : ∀ x : ℝ, x ^ (10 : ℝ) = x ^ (10 : ℕ) := fun x => by
    exact_mod_cast Real.rpow_natCast x 10
  have h1 : Real.posLog (Real.exp 1) = 1 := by
    rw [Real.posLog, Real.log_exp]; norm_num
  have h2 : Real.posLog (Real.exp 1 + Real.exp 1) = Real.log 2 + 1 := by
    rw [← two_mul, Real.posLog, Real.log_mul two_ne_zero (Real.exp_pos 1).ne', Real.log_exp]
    have := Real.log_two_gt_d9
    exact max_eq_right (by linarith)
  rw [h1, h2, e10, e10, e10] at H
  set l := Real.log 2 with hl
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  rw [← hl] at l1 l2
  have A : 1 + (10 : ℕ) * l ≤ (1 + l) ^ 10 := one_add_mul_le_pow (by linarith) 10
  have B : l ^ 10 ≤ l := pow_le_of_le_one (by linarith) (by linarith) (by norm_num)
  have A' := mul_le_mul_of_nonneg_right A he.le
  have B' := mul_le_mul_of_nonneg_right B he.le
  have C := mul_lt_mul_of_pos_right l1 he
  push_cast at A'
  rw [add_comm l 1] at H
  nlinarith
