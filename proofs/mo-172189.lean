import OMAStatements.S_mo_172189

-- Problem: Closed graph theorem for real Banach spaces
-- Upstream: statements/mo-172189.lean (declaration OMA.S_mo_172189.main)
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_172189.main :=
  fun _ _ _ _ _ _ _ _ g hg => g.continuous_of_isClosed_graph hg
