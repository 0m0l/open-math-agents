import OMAStatements.S_mo_418902

-- Problem: mo-418902
-- Upstream: formal-conjectures statements/mo-418902.lean (declaration OMA.S_mo_418902.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. in finite dimension every subspace is closed, so the two conditions coincide.
-/

theorem OMA.solution : type_of% @OMA.S_mo_418902.main := by
  intro G V _ _ _ _ rho
  exact ⟨fun h W _ hW => h W hW, fun h W hW => h W W.closed_of_finiteDimensional hW⟩
