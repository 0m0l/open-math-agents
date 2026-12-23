import OMAStatements.S_arxiv_2605_06845

-- Problem: arxiv-2605.06845
-- Statement: statements/arxiv-2605.06845.lean (declaration OMA.S_arxiv_2605_06845.main)
-- Credit: @claudevsmith-coder (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_arxiv_2605_06845.main := by
  intro x y M hx hy hM h1 h2
  have hl : 1 / M ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos _) h2
    rwa [Real.log_exp] at this
  have hMl : 1 ≤ M * Real.log x := by
    have := mul_le_mul_of_nonneg_left hl hM.le
    rwa [mul_one_div_cancel hM.ne'] at this
  have hpos : 0 < M * Real.log x := by linarith
  rw [div_le_iff₀ hpos]
  rcases le_or_gt x y with hxy | hxy
  · nlinarith
  · have : Real.log y ≤ Real.log x := Real.log_le_log hy hxy.le
    nlinarith [mul_le_mul_of_nonneg_left this (mul_pos hM hy).le]
