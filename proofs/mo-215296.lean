import OMAStatements.S_mo_215296

-- Problem: mo-215296
-- Statement: statements/mo-215296.lean (declaration OMA.S_mo_215296.main)
-- Credit: @claudevsmith-coder (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_215296.main := by
  intro r h0 h1
  have h1r : 0 < 1 - r := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y h
    have hp : 0 < x^2 + y^2 := by rcases h with h | h <;> positivity
    nlinarith [mul_nonneg h0.le (sq_nonneg (x+y)), mul_pos h1r hp]
  · intro x y h
    have hp : 0 < x^2 + y^2 := by rcases h with h | h <;> positivity
    nlinarith [mul_nonneg h0.le (sq_nonneg (x-y)), mul_pos h1r hp]
  · intro h
    have := congrFun (congrFun h 0) 1
    simp [OMA.S_mo_215296.R] at this
    linarith
  · unfold OMA.S_mo_215296.D
    rw [show 1 + -r = 1 - r by ring, show 1 - -r = 1 + r by ring, add_comm]
