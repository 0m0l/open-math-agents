import OMAReductions.R_opg_non_edges_vs_feedback_edge_sets_in_digraphs_R3
-- Step opg-non-edges-vs-feedback-edge-sets-in-digraphs.R3.H3: hypothesis H3 of reduction R3
-- Credit: @lennyRug
-- Tournament case: with no non-edges and no directed cycle of length at most 3 the digraph is
-- already acyclic (lemma tournament_acyclic of the reduction), so the empty arc set works.

open OMA.S_opg_non_edges_vs_feedback_edge_sets_in_digraphs
  OMA.R_opg_non_edges_vs_feedback_edge_sets_in_digraphs_R3 in
theorem OMA.solution : OMA.R_opg_non_edges_vs_feedback_edge_sets_in_digraphs_R3.H3 := by
  intro V _ _ G _ hcyc hzero
  refine ⟨∅, ?_, ?_, by simp⟩
  · intro p hp
    exact absurd hp (Finset.notMem_empty p)
  · intro m c hc
    apply tournament_acyclic G hcyc hzero m c
    exact ⟨hc.1, hc.2.1, fun i => (hc.2.2 i).1⟩
