import OMAStatements.S_mo_355868

open OMA.S_mo_355868

theorem OMA.solution : type_of% @OMA.S_mo_355868.main := by
  refine ⟨⟨3, by decide⟩, ⟨4, by decide⟩, ?_, ?_, ?_⟩
  · unfold twoSegments incident
    decide
  · unfold twoSegments incident
    decide
  · rintro ⟨ve, _, _⟩
    exact absurd (Fintype.card_congr ve) (by decide)
