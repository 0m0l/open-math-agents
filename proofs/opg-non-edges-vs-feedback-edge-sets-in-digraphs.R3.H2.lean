import OMAReductions.R_opg_non_edges_vs_feedback_edge_sets_in_digraphs_R3
-- Step opg-non-edges-vs-feedback-edge-sets-in-digraphs.R3.H2: hypothesis H2 of reduction R3
-- Credit: @lennyRug
-- Sparse case: half_arcs_lemma gives a feedback arc set F with 2|F| ≤ m, and counting gives
-- n(n-1) ≤ orderedNonEdges G + 2m; with 4m ≤ n(n-1) this yields 4|F| ≤ 2m ≤ orderedNonEdges G.

open OMA.S_opg_non_edges_vs_feedback_edge_sets_in_digraphs
  OMA.R_opg_non_edges_vs_feedback_edge_sets_in_digraphs_R3 in
theorem OMA.solution : OMA.R_opg_non_edges_vs_feedback_edge_sets_in_digraphs_R3.H2 := by
  intro V _ _ G _ hcyc hsparse
  have hloop : ∀ v : V, ¬ G.Adj v v := by
    intro v hv
    apply hcyc 1 (fun _ => v) (by norm_num)
    refine ⟨le_rfl, ?_, fun i => hv⟩
    intro a b _
    exact Subsingleton.elim a b
  obtain ⟨F, hF1, hF2, hF3⟩ := half_arcs_lemma G hloop
  have hcount := counting G
  have key : ∀ N m f ne : ℕ, 4 * m ≤ N → N ≤ ne + 2 * m → 2 * f ≤ m → 4 * f ≤ ne := by
    intros
    omega
  exact ⟨F, hF1, hF2, key _ _ _ _ hsparse hcount hF3⟩
