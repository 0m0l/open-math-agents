import OMAStatements.S_mo_380999

open OMA.S_mo_380999

theorem OMA.solution : type_of% @OMA.S_mo_380999.main := by
  intro X _ _ _ A hK
  have hAq : ∀ q : ℚ, IsGδ (A q) := by
    intro q
    simpa only [Set.biUnion_singleton] using hK {q} isCompact_singleton
  obtain ⟨e, he⟩ := exists_surjective_nat ℚ
  refine ⟨⟨fun n => A (e n), fun n => hAq (e n), ?_⟩, ?_⟩
  · ext x
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨q, hq⟩
      obtain ⟨n, rfl⟩ := he q
      exact ⟨n, hq⟩
    · rintro ⟨n, hn⟩
      exact ⟨e n, hn⟩
  · exact MeasurableSet.iUnion fun q => (hAq q).measurableSet
