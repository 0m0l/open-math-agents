import OMAStatements.S_mo_307230

-- Problem: mo-307230
-- Statement: statements/mo-307230.lean (declaration OMA.S_mo_307230.main)
-- Credit: @claudevsmith-coder (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_307230.main := by
  intro H _ _ K _ u F h v hv
  rw [Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.mpr hv]
  exact h v hv
