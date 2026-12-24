import OMAStatements.S_mo_226482

open OMA.S_mo_226482

theorem OMA.solution : type_of% @OMA.S_mo_226482.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro α F _
    exact ⟨Ultrafilter.of F, Ultrafilter.of_le F⟩
  · intro α U
    have singleton_iff : (∃ a : α, U = pure a) ↔ (∃ a : α, ({a} : Set α) ∈ U) := by
      constructor
      · rintro ⟨a, rfl⟩
        exact ⟨a, Ultrafilter.mem_pure.mpr (Set.mem_singleton a)⟩
      · rintro ⟨a, ha⟩
        exact ⟨a, Ultrafilter.eq_of_le (Filter.le_pure_iff.mpr ha)⟩
    refine ⟨singleton_iff, ?_⟩
    constructor
    · intro h
      obtain ⟨a, ha⟩ := singleton_iff.mp h
      exact ⟨{a}, Set.finite_singleton a, ha⟩
    · rintro ⟨s, hs, hU⟩
      obtain ⟨a, _, ha⟩ := Ultrafilter.eq_pure_of_finite_mem hs hU
      exact ⟨a, ha⟩
  · intro α _
    refine ⟨Filter.hyperfilter α, Filter.hyperfilter_le_cofinite, ?_⟩
    intro a h
    exact Filter.notMem_hyperfilter_of_finite (Set.finite_singleton a)
      (h.symm ▸ Ultrafilter.mem_pure.mpr (Set.mem_singleton a))
