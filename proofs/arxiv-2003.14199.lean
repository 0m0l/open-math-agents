import OMAStatements.S_arxiv_2003_14199

open OMA.S_arxiv_2003_14199

theorem OMA.solution : type_of% @OMA.S_arxiv_2003_14199.main := by
  intro A N box pred distance localCost
  dsimp only
  intro x
  refine ⟨rfl, ?_⟩
  simp only [isMinOn_iff]
  constructor
  · rintro ⟨hx, hmin⟩
    refine ⟨⟨hx, rfl⟩, ?_⟩
    rintro ⟨y, p⟩ ⟨hy, hpos⟩
    change positions y = p at hpos
    subst p
    exact hmin y hy
  · rintro ⟨hx, hmin⟩
    exact ⟨hx.1, fun y hy ↦ hmin (y, positions y) ⟨hy, rfl⟩⟩
