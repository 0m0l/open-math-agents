import OMAStatements.S_mo_450065

-- Problem: mo-450065
-- Upstream: formal-conjectures statements/mo-450065.lean (declaration OMA.S_mo_450065.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. X is affine with slope -9/4; max(t-1, 0) = 0 on [0,1].
-/

theorem OMA.solution : type_of% @OMA.S_mo_450065.main := by
  dsimp only
  refine ⟨by norm_num, by norm_num, fun t ht => ?_⟩
  rw [max_eq_right (by linarith [ht.2])]
  refine ⟨by norm_num, ?_⟩
  exact (((hasDerivAt_id' t).const_mul (9 / 4 : ℝ)).const_sub (1 / 2)).congr_deriv (by norm_num)
