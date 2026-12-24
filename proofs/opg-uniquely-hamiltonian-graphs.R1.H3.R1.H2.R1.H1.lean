import OMAReductions.R_opg_uniquely_hamiltonian_graphs_R1_H3_R1_H2_R1

/-!
Remove the spanning Hamilton cycle from the 4-regular bipartite graph. The residual
is 2-regular; double-counting verifies Hall's condition, giving a perfect matching.
Deleting the matching from the graph leaves a spanning cubic graph containing the cycle.
-/

open Finset SimpleGraph in
theorem OMA.solution : OMA.R_opg_uniquely_hamiltonian_graphs_R1_H3_R1_H2_R1.H1 := by
  intro V _ _ G _ hbip hreg v c ⟨hcycle, hspan⟩
  classical
  let C := c.toSubgraph.spanningCoe
  have key (H : SimpleGraph V) [DecidableRel H.Adj] (h : H ≤ G) (w : V) :
      H.degree w + (G \ H).degree w = 4 := by
    simp only [← hreg w, degree, neighborFinset_sdiff]
    rw [add_comm]
    exact card_sdiff_add_card_eq_card fun x => by simpa using @h w x
  have hD (w : V) : (G \ C).degree w = 2 := by
    have := key C c.toSubgraph.spanningCoe_le w
    erw [degree, ← Set.ncard_coe_finset, C.coe_neighborFinset,
      hcycle.ncard_neighborSet_toSubgraph_eq_two (hspan w)] at this
    omega
  obtain ⟨p₁, p₂, hb⟩ := hbip.exists_isBipartiteWith
  obtain ⟨M, hM⟩ := exists_isPerfectMatching_of_forall_ncard_le (G := G \ C) ⟨hb.1, fun _ _ h => hb.2 h.1⟩ fun s => by
    lift s to Finset V using s.toFinite
    simp only [← coe_neighborFinset, ← coe_biUnion, Set.ncard_coe_finset]
    exact Nat.le_of_mul_le_mul_right (card_mul_le_card_mul (G \ C).Adj
      (fun v hv => (hD v).ge.trans (card_le_card fun w hw => mem_filter.2 ⟨mem_biUnion.2 ⟨v, hv, hw⟩, (mem_neighborFinset ..).1 hw⟩))
      fun w _ => le_trans (card_le_card fun x hx => (mem_neighborFinset ..).2 (mem_filter.1 hx).2.symm) (hD w).le) two_pos
  let P := M.spanningCoe
  have hPD : P ≤ G \ C := M.spanningCoe_le
  have h : ∀ e ∈ c.edges, e ∈ (G \ P).edgeSet := fun e he =>
    edgeSet_mono (le_sdiff.2 ⟨c.toSubgraph.spanningCoe_le, disjoint_sdiff_self_right.mono_right hPD⟩)
      (c.mem_edges_toSubgraph.2 he)
  refine ⟨G \ P, inferInstance, sdiff_le, fun w => ?_, c.transfer _ h, ⟨hcycle.transfer h, by simp [hspan]⟩, by simp⟩
  have := key P (hPD.trans sdiff_le) w
  have : P.degree w = 1 := degree_eq_one_iff_existsUnique_adj.2 (Subgraph.isPerfectMatching_iff.1 hM w)
  omega
