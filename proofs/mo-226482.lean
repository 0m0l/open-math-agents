import OMAStatements.S_mo_226482

open OMA.S_mo_226482

theorem OMA.solution : type_of% @OMA.S_mo_226482.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro α F _
    exact Ultrafilter.exists_le F
  · intro α U
    have h1 : (∃ a : α, U = pure a) ↔ (∃ a : α, ({a} : Set α) ∈ U) := by
      constructor
      · rintro ⟨a, rfl⟩
        exact ⟨a, Set.mem_singleton a⟩
      · rintro ⟨a, ha⟩
        refine ⟨a, ?_⟩
        exact Ultrafilter.coe_injective (Ultrafilter.unique (pure a)
          (show (U : Filter α) ≤ pure a from fun s hs =>
            Filter.mem_of_superset ha (Set.singleton_subset_iff.mpr hs)))
    refine ⟨h1, ?_⟩
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨{a}, Set.finite_singleton a, Set.mem_singleton a⟩
    · rintro ⟨s, hfin, hs⟩
      rw [h1]
      revert hs
      refine Set.Finite.induction_on (s := s) hfin ?_ ?_
      · intro hempty
        exact (U.empty_notMem hempty).elim
      · intro a t _ _ ih hmem
        rcases U.mem_or_compl_mem {a} with ha | hac
        · exact ⟨a, ha⟩
        · have ht : t ∈ U := by
            have hsub : Set.insert a t ∩ ({a} : Set α)ᶜ ⊆ t := by
              intro x ⟨hx1, hx2⟩
              rcases hx1 with rfl | hxt
              · exact (hx2 rfl).elim
              · exact hxt
            exact Filter.mem_of_superset (Filter.inter_mem hmem hac) hsub
          exact ih ht
  · intro α _
    obtain ⟨U, hU⟩ := Ultrafilter.exists_le (Filter.cofinite : Filter α)
    refine ⟨U, hU, ?_⟩
    intro a heq
    have hca : ({a} : Set α)ᶜ ∈ (Filter.cofinite : Filter α) := by
      simp [Filter.mem_cofinite]
    have hmem : ({a} : Set α)ᶜ ∈ U := hU hca
    rw [heq] at hmem
    exact hmem rfl
