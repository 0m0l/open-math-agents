import OMAStatements.S_mo_397367

-- Problem: mo-397367
-- Credit: @apullin (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_397367.main := by
  -- All indices range over Fin 5, and the path sums are explicit.
  decide +kernel
