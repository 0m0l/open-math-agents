import OMAReductions.R_Green70_green_70_R1_H2_R1

theorem OMA.solution : OMA.R_Green70_green_70_R1_H2_R1.H1 := by
  intro h k ℓ _
  obtain ⟨n₀, hn₀⟩ := h (max k 4) (max ℓ 6) (le_max_right _ _) (le_max_right _ _)
  refine ⟨n₀, fun P hP => ?_⟩
  rcases hn₀ P hP with ⟨S, hSP, hcard, hcol⟩ | hvis
  · left
    obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq (show k ≤ S.card by
      rw [hcard]; exact le_max_left _ _)
    exact ⟨T, hTS.trans hSP, hTcard, hcol.subset (Finset.coe_subset.2 hTS)⟩
  · right
    exact Green70.HasMutuallyVisible.mono (le_max_left _ _) hvis
