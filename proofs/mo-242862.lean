import OMAStatements.S_mo_242862

-- Problem: mo-242862
-- Upstream: formal-conjectures statements/mo-242862.lean (declaration OMA.S_mo_242862.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. x 0 = 0 a.e., so the integrand is 1 a.e.; a probability measure has mass 1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_242862.main := by
  intro μ _ h t
  rw [MeasureTheory.integral_congr_ae (g := fun _ => (1 : ℂ)) ?_]
  · simp
  · filter_upwards [h] with x hx
    simp [hx]
