import OMAStatements.S_mo_424176

-- Problem: mo-424176
-- Upstream: formal-conjectures statements/mo-424176.lean (declaration OMA.S_mo_424176.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. sin' = cos, cos' = -sin; c + sin x > 0 since c > 1; exp(-s) exp(s) = 1; sin is 2pi periodic.
-/

theorem OMA.solution : type_of% @OMA.S_mo_424176.main := by
  intro c hc
  refine ⟨fun x => ⟨Real.hasDerivAt_sin x, Real.hasDerivAt_cos x,
    mul_pos (by linarith [Real.neg_one_le_sin x]) (Real.exp_pos _), ?_⟩, Real.sin_periodic⟩
  rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  ring
