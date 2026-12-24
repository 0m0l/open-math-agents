import OMAReductions.R_mo_349758_R1
-- Credit: @evstki

open Finset

theorem OMA.solution : OMA.R_mo_349758_R1.H1 := by
  intro V _ _ G _
  have greedy (s : Finset V) : ∃ c : V → Fin (G.maxDegree + 1),
      ∀ u ∈ s, ∀ w ∈ s, G.Adj u w → c u ≠ c w := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, by simp⟩
    | @insert v s hv ih =>
      obtain ⟨c, hc⟩ := ih
      have bound : ((G.neighborFinset v).image c).card <
          (univ : Finset (Fin (G.maxDegree + 1))).card := by
        rw [card_univ, Fintype.card_fin]
        exact Nat.lt_succ_of_le (card_image_le.trans (G.degree_le_maxDegree v))
      obtain ⟨k, _, hk⟩ := exists_mem_notMem_of_card_lt_card bound
      have fresh (w) (h : G.Adj v w) : k ≠ c w := fun e =>
        hk (mem_image.mpr ⟨w, (G.mem_neighborFinset v w).mpr h, e.symm⟩)
      refine ⟨Function.update c v k, ?_⟩
      intro u hu w hw h
      rcases mem_insert.mp hu with rfl | hu <;> rcases mem_insert.mp hw with rfl | hw
      · exact (h.ne rfl).elim
      · simpa [Function.update, h.ne.symm] using fresh w h
      · simpa [Function.update, h.ne] using (fresh u h.symm).symm
      · have hu' : u ≠ v := by rintro rfl; contradiction
        have hw' : w ≠ v := by rintro rfl; contradiction
        simpa [Function.update, hu', hw'] using hc u hu w hw h
  obtain ⟨c, hc⟩ := greedy univ
  exact ⟨SimpleGraph.Coloring.mk c fun h => hc _ (mem_univ _) _ (mem_univ _) h⟩

