import OMAReductions.R_Erdos101_erdos_101_R3_H2_R6_H2_R3_H2_R1

-- Credit: @longvvy

open EuclideanGeometry Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R6_H2_R3_H2_R1.H1 := by
  intro U p _
  have hsub : linesWithPointsFor 4 (U : Set ℝ²) ⊆
      linesWithPointsFor 4 ((U.erase p : Finset ℝ²) : Set ℝ²) ∪
        {L ∈ linesWithPointsFor 4 (U : Set ℝ²) | p ∈ L} := by
    intro L hL
    by_cases hpL : p ∈ L
    · exact Or.inr ⟨hL, hpL⟩
    · refine Or.inl ?_
      obtain ⟨⟨a, ha, b, hb, hab, rfl⟩, hcard⟩ := hL
      have ha' : a ∈ U.erase p :=
        mem_erase.mpr ⟨fun h => hpL (h ▸ left_mem_affineSpan_pair ℝ a b), ha⟩
      have hb' : b ∈ U.erase p :=
        mem_erase.mpr ⟨fun h => hpL (h ▸ right_mem_affineSpan_pair ℝ a b), hb⟩
      refine ⟨⟨a, ha', b, hb', hab, rfl⟩, ?_⟩
      have heq : (line[ℝ, a, b] : Set ℝ²) ∩ ((U.erase p : Finset ℝ²) : Set ℝ²) =
          (line[ℝ, a, b] : Set ℝ²) ∩ (U : Set ℝ²) := by
        ext x
        simp only [Set.mem_inter_iff, SetLike.mem_coe, mem_erase]
        exact ⟨fun ⟨hxL, _, hxU⟩ => ⟨hxL, hxU⟩,
          fun ⟨hxL, hxU⟩ => ⟨hxL, fun hxp => hpL (hxp ▸ hxL), hxU⟩⟩
      rw [heq]
      exact hcard
  have hfin : (linesWithPointsFor 4 ((U.erase p : Finset ℝ²) : Set ℝ²) ∪
      {L ∈ linesWithPointsFor 4 (U : Set ℝ²) | p ∈ L}).Finite := by
    refine ((U ×ˢ U).image (fun e => line[ℝ, e.1, e.2])).finite_toSet.subset ?_
    rintro L (⟨⟨a, ha, b, hb, _, rfl⟩, _⟩ | ⟨⟨⟨a, ha, b, hb, _, rfl⟩, _⟩, _⟩)
    · exact mem_coe.mpr (mem_image.mpr
        ⟨(a, b), mem_product.mpr ⟨mem_of_mem_erase ha, mem_of_mem_erase hb⟩, rfl⟩)
    · exact mem_coe.mpr (mem_image.mpr ⟨(a, b), mem_product.mpr ⟨ha, hb⟩, rfl⟩)
  exact (Set.ncard_le_ncard hsub hfin).trans (Set.ncard_union_le _ _)
