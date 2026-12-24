import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1

/-! Count each edge by the number of selected sets containing its endpoints. -/

open Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1.H1 := by
  intro V _ _ G A B k
  classical
  let P := B.powersetCard k
  let edges := G.edgeFinset.filter (fun e => e.toFinset ⊆ A ∪ B)
  change (∑ U ∈ P, _) = ∑ e ∈ edges, _
  calc
    (∑ U ∈ P, (G.induce (↑(A ∪ U) : Set V)).edgeSet.ncard) =
        ∑ U ∈ P, ∑ e ∈ edges, if e.toFinset ⊆ A ∪ U then 1 else 0 := by
      apply sum_congr rfl
      intro U hU
      have hUB := (mem_powersetCard.mp hU).1
      have hFilter : edges.filter
          (fun e => e.toFinset ⊆ A ∪ U) =
            G.edgeFinset.filter (fun e => e.toFinset ⊆ A ∪ U) := by
        ext e
        simp only [edges, mem_filter]
        exact ⟨fun h => ⟨h.1.1, h.2⟩,
          fun h => ⟨⟨h.1, h.2.trans (union_subset_union_right hUB)⟩, h.2⟩⟩
      rw [← card_filter, hFilter, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
      exact (G.card_filter_edgeFinset_toFinset_subset (A ∪ U)).symm
    _ = ∑ e ∈ edges, ∑ U ∈ P, if e.toFinset ⊆ A ∪ U then 1 else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro e he
      let D := e.toFinset \ A
      have hIff (U : Finset V) : e.toFinset ⊆ A ∪ U ↔ D ⊆ U := by
        constructor
        · intro hSub x hx
          obtain ⟨hxE, hxA⟩ := mem_sdiff.mp hx
          exact (mem_union.mp (hSub hxE)).resolve_left hxA
        · intro hSub x hx
          by_cases hxA : x ∈ A
          · exact mem_union_left _ hxA
          · exact mem_union_right _ (hSub (mem_sdiff.mpr ⟨hx, hxA⟩))
      have hD : D ⊆ B := (hIff B).mp (mem_filter.mp he).2
      simp only [hIff, ← card_filter]
      change #(P.filter (D ⊆ ·)) = if #D ≤ k then _ else 0
      split_ifs with h
      · exact card_filter_powersetCard_subset D B k hD h
      · apply card_eq_zero.mpr
        ext U
        simp only [mem_filter, notMem_empty, iff_false]
        intro ⟨hU, hDU⟩
        exact h ((card_le_card hDU).trans_eq (mem_powersetCard.mp hU).2)
