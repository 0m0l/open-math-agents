import OMAReductions.R_arxiv_2108_02185_R1

-- Agent: codex
-- Model: gpt-6.2-astra

open Finset

private theorem graphWeights (n : ℕ) (p : ℝ) :
    (∑ G : SimpleGraph (Fin n),
      p ^ (by classical exact G.edgeFinset.card) *
        (1-p) ^ (n.choose 2 - (by classical exact G.edgeFinset.card))) = 1 := by
  classical
  let E := (⊤ : SimpleGraph (Fin n)).edgeFinset
  have hE : E.card = n.choose 2 := by
    simpa [E] using (SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := Fin n))
  have hsum : (∑ G : SimpleGraph (Fin n), p ^ G.edgeFinset.card *
        (1-p) ^ (n.choose 2 - G.edgeFinset.card)) =
      ∑ s ∈ E.powerset, p ^ s.card * (1-p) ^ (E.card - s.card) := by
    rw [hE]
    apply Finset.sum_bij (fun G _ => G.edgeFinset)
    · intro G _
      exact mem_powerset.mpr (SimpleGraph.edgeFinset_mono (show G ≤ ⊤ from le_top))
    · intro a ha b hb hab
      exact SimpleGraph.edgeFinset_inj.mp hab
    · intro s hs
      let G := SimpleGraph.fromEdgeSet (s : Set (Sym2 (Fin n)))
      have hsub : (s : Set (Sym2 (Fin n))) ⊆ (⊤ : SimpleGraph (Fin n)).edgeSet := by
        intro e he
        exact SimpleGraph.mem_edgeFinset.mp (mem_powerset.mp hs he)
      refine ⟨G, mem_univ _, ?_⟩
      apply Finset.coe_injective
      simp only [SimpleGraph.edgeFinset, Set.coe_toFinset]
      change (SimpleGraph.fromEdgeSet (s : Set (Sym2 (Fin n)))).edgeSet = (s : Set (Sym2 (Fin n)))
      rw [SimpleGraph.edgeSet_fromEdgeSet]
      ext e
      exact ⟨fun h => h.1, fun h => ⟨h, (⊤ : SimpleGraph (Fin n)).not_isDiag_of_mem_edgeSet (hsub h)⟩⟩
    · intro G hG
      rfl
  rw [hsum, Finset.sum_pow_mul_eq_add_pow, add_sub_cancel, one_pow]

theorem OMA.solution : OMA.R_arxiv_2108_02185_R1.H1 := by
  classical
  intro n p _ _
  simpa only [OMA.S_arxiv_2108_02185.graphWeight, OMA.S_arxiv_2108_02185.edgeCount] using
    graphWeights n p
