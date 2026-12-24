import OMAStatements.S_mo_396775

-- Problem: mo-396775
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_396775.main := by
  intro x y hx hy
  rcases le_total x y with h | h
  · rw [min_eq_left h, max_eq_right h,
      abs_of_nonpos (sub_nonpos.2 (Real.log_le_log hx h)), neg_neg, Real.exp_sub,
      Real.exp_log hx, Real.exp_log hy]
  · rw [min_eq_right h, max_eq_left h,
      abs_of_nonneg (sub_nonneg.2 (Real.log_le_log hy h)), neg_sub, Real.exp_sub,
      Real.exp_log hx, Real.exp_log hy]
