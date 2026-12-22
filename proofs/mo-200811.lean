import OMAStatements.S_mo_200811

-- Problem: mo-200811
-- Upstream: formal-conjectures statements/mo-200811.lean (declaration OMA.S_mo_200811.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Markov inequality (mul_meas_ge_le_integral_of_nonneg).
-/

theorem OMA.solution : type_of% @OMA.S_mo_200811.main := by
  intro Ω _ μ _ Z hZ m hm
  have := MeasureTheory.mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun ω => by simp) hZ m
  rw [le_div_iff₀ hm]
  linarith
