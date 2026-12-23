import OMAStatements.S_oeis_a088734

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a088734.main) := by
  intro h
  have := h 29 (by refine ⟨1548,5,?_⟩; decide) (by decide)
  revert this
  decide
