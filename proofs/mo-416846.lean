import OMAStatements.S_mo_416846

-- Problem: mo-416846
-- Statement: statements/mo-416846.lean (declaration OMA.S_mo_416846.main)
-- Credit: @claudevsmith-coder (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_416846.main := by
  intro ε l m n _ _ _ _ hq h0
  have h1 := hq 0 1 0
  have h2 := hq 0 0 1
  norm_num at h1 h2
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
