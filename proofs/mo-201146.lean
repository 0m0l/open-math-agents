import OMAStatements.S_mo_201146

-- Problem: mo-201146
-- Credit: @apullin (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_201146.main := by
  intro H D _ _ _ _ _ _
  rw [show (1 : H × D) = (1, 1) from rfl, connectedComponent_prod,
    PreconnectedSpace.connectedComponent_eq_univ, connectedComponent_eq_singleton]
  constructor
  · ext x
    simp
  · exact isOpen_univ.prod (isOpen_discrete _)
