import OMAStatements.S_mo_280391

theorem OMA.solution : type_of% @OMA.S_mo_280391.main := by
  rintro n X ⟨v, hv⟩
  refine ⟨v, hv, ?_⟩
  intro x hx
  refine ⟨fun i => decide (v i ≤ x i), ?_⟩
  intro i
  by_cases h : v i ≤ x i
  · simp [h]
  · simpa [h] using le_of_not_ge h
