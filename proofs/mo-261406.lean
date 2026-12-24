import OMAStatements.S_mo_261406

-- Problem: mo-261406
-- Statement: statements/mo-261406.lean (declaration OMA.S_mo_261406.main)
-- Credit: @claudevsmith-coder (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_261406.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b h
    have := congrFun h 2
    simpa [OMA.S_mo_261406.root] using this
  · intro k
    simp [OMA.S_mo_261406.pair, OMA.S_mo_261406.root]
  · intro k x y
    simp [OMA.S_mo_261406.pair, OMA.S_mo_261406.reflect, OMA.S_mo_261406.root]
    ring
  · intro k x
    funext i
    simp [OMA.S_mo_261406.pair, OMA.S_mo_261406.reflect, OMA.S_mo_261406.root]
    ring
