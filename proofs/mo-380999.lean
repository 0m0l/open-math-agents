import OMAStatements.S_mo_380999
import Mathlib

/-- Singletons of ℚ are compact, so each `A q` is `G_δ`; enumerate ℚ to write the union as a countable union. -/
theorem OMA.solution : type_of% @OMA.S_mo_380999.main := by
  intro X _ _ _ A h
  have hA : ∀ q : ℚ, IsGδ (A q) := by
    intro q
    have := h {q} isCompact_singleton
    simpa using this
  obtain ⟨e, he⟩ := exists_surjective_nat ℚ
  refine ⟨⟨fun n => A (e n), fun n => hA (e n), (he.iUnion_comp A).symm⟩, ?_⟩
  exact MeasurableSet.iUnion fun q => (hA q).measurableSet
