import OMAReductions.R_Erdos74_erdos_74_variants_sqrt_R2

-- Step Erdos74.erdos_74.variants.sqrt.R2.H1: hypothesis H1 of reduction Erdos74.erdos_74.variants.sqrt.R2
-- Credit: @survexman
-- H1 := ∀ (V : Type) (G : SimpleGraph V),     (∀ (n : ℕ) (A : G.Subgraph), A.verts.ncard = n → A.verts.Finite →       ∃ E ⊆ A.edgeSet, E.ncard ≤ Nat.sqrt n ∧ IsBipartite (A.deleteEdges E).coe) →     ∀ n : ℕ, (G.maxSubgraphEdgeDistToBipartite n : ℝ) ≤ (n : ℝ).sqrt

open SimpleGraph Erdos74 in
theorem OMA.solution : OMA.R_Erdos74_erdos_74_variants_sqrt_R2.H1 := by
  intro V G hdel n
  have hnat : G.maxSubgraphEdgeDistToBipartite n ≤ Nat.sqrt n := by
    unfold SimpleGraph.maxSubgraphEdgeDistToBipartite
    by_cases hne : (SimpleGraph.subgraphEdgeDistsToBipartite G n).Nonempty
    · refine csSup_le hne ?_
      rintro m ⟨A, hcard, hfin, rfl⟩
      obtain ⟨E, hEsub, hEcard, hEbip⟩ := hdel n A hcard hfin
      exact le_trans (Nat.sInf_le ⟨E, hEsub, hEbip, rfl⟩) hEcard
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]
      exact Nat.zero_le _
  calc (G.maxSubgraphEdgeDistToBipartite n : ℝ) ≤ (Nat.sqrt n : ℝ) := by exact_mod_cast hnat
    _ ≤ (n : ℝ).sqrt := Real.nat_sqrt_le_real_sqrt
