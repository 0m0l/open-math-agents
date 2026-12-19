import OMAStatements.S_arxiv_1808_01229

open OMA.S_arxiv_1808_01229 Finset

theorem OMA.solution : type_of% @OMA.S_arxiv_1808_01229.main := by
  intro hC2 n F h3 h2
  let U : Finset (Finset (Fin n)) := univ.filter fun H => ∃ A ∈ F, A ⊆ H
  have hFU : F ⊆ U := fun A hA => mem_filter.mpr ⟨mem_univ _, A, hA, Subset.refl _⟩
  have hU_up : IsUpSet U := fun A hA H hAH => by
    obtain ⟨A₀, hA₀, hAA⟩ := (mem_filter.mp hA).2
    exact mem_filter.mpr ⟨mem_univ _, A₀, hA₀, hAA.trans hAH⟩
  have hU3 : ThreeWiseInt 1 U := fun A hA B hB C hC => by
    obtain ⟨A₀, hA₀, hAA⟩ := (mem_filter.mp hA).2
    obtain ⟨B₀, hB₀, hBB⟩ := (mem_filter.mp hB).2
    obtain ⟨C₀, hC₀, hCC⟩ := (mem_filter.mp hC).2
    exact (h3 A₀ hA₀ B₀ hB₀ C₀ hC₀).trans
      (card_le_card (inter_subset_inter (inter_subset_inter hAA hBB) hCC))
  have hU2 : TwoWiseInt 3 U := fun A hA B hB => by
    obtain ⟨A₀, hA₀, hAA⟩ := (mem_filter.mp hA).2
    obtain ⟨B₀, hB₀, hBB⟩ := (mem_filter.mp hB).2
    exact (h2 A₀ hA₀ B₀ hB₀).trans (card_le_card (inter_subset_inter hAA hBB))
  have hσ_int : ∀ X ∈ sigma U, ∀ Y ∈ sigma U, (X ∩ Y).Nonempty := by
    have hmem : ∀ X ∈ sigma U, ∃ A ∈ U, (A \ X).card ≤ 1 := fun X hX => by
      rcases mem_union.mp hX with hXU | hXs
      · exact ⟨X, hXU, by simp⟩
      · obtain ⟨A, hAU, _, hcard⟩ := mem_shadow_iff_exists_sdiff.mp hXs; exact ⟨A, hAU, hcard.le⟩
    intro X hX Y hY
    obtain ⟨A, hAU, hAX⟩ := hmem X hX
    obtain ⟨B, hBU, hBY⟩ := hmem Y hY
    have hsub : A ∩ B ⊆ (X ∩ Y) ∪ (A \ X) ∪ (B \ Y) := fun x hx => by
      simp only [mem_union, mem_inter, mem_sdiff] at hx ⊢; tauto
    have hle := (hU2 A hAU B hBU).trans (card_le_card hsub)
    have h1 := card_union_le ((X ∩ Y) ∪ (A \ X)) (B \ Y)
    have h2' := card_union_le (X ∩ Y) (A \ X)
    exact card_pos.mp (by omega)
  have hdisj : Disjoint (sigma U) ((sigma U).image compl) := by
    rw [disjoint_left]; intro X hX hXc
    obtain ⟨Y, hY, rfl⟩ := mem_image.mp hXc
    obtain ⟨x, hx⟩ := hσ_int Yᶜ hX Y hY
    rw [mem_inter, mem_compl] at hx; exact hx.1 hx.2
  have hσ_le : 2 * (sigma U).card ≤ 2 ^ n := by
    have hunion : (sigma U ∪ (sigma U).image compl).card ≤ 2 ^ n :=
      (card_le_univ _).trans_eq (by simp)
    rw [card_union_of_disjoint hdisj, card_image_of_injective _ compl_injective] at hunion
    omega
  have hC2U := hC2 n U hU_up hU3
  have hFU_card := card_le_card hFU
  omega
