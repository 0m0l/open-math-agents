import OMAReductions.R_opg_uniquely_hamiltonian_graphs_R1_H3_R1

-- Reduction of step opg-uniquely-hamiltonian-graphs.R1.H3.R1.H3 (quartic Sheehan, order > 21,
-- non-bipartite).
-- For a 4-regular graph G with a Hamilton cycle c, the remaining edges G - E(c) form a 2-factor F.
-- If F has a perfect matching M (equivalently: every cycle of F is even), then K = c + M is a
-- spanning cubic subgraph of G containing c. Every vertex of K has odd degree 3, so Thomason's
-- edge-parity (lollipop) lemma H1 gives a second Hamilton cycle of K, hence of G.
-- This is proved below: the degree count uses that a Hamilton cycle contributes exactly two
-- neighbours at every vertex and that the matching edges avoid E(c).
-- H1 is the lollipop lemma (same statement as step opg-uniquely-hamiltonian-graphs.R1.H1).
-- H2 is the residual case: G - E(c) has no perfect matching, i.e. the complementary 2-factor
-- of c has an odd cycle.

namespace OMA.R_opg_uniquely_hamiltonian_graphs_R1_H3_R1_H3_R1

open SimpleGraph OMA.S_opg_uniquely_hamiltonian_graphs

/-- Thomason's edge-parity (lollipop) lemma: if every even-degree vertex lies on one edge `e`
of a Hamilton cycle `c`, there is a second Hamilton cycle. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    ∀ (v : V) (c : G.Walk v v), IsHamiltonCycle G c →
      ∀ (e : Sym2 V), e ∈ c.edges →
        (∀ u, G.degree u % 2 ≠ 1 → u ∈ e) →
        ∃ (w : V) (d : G.Walk w w), IsHamiltonCycle G d ∧
          d.edges.toFinset ≠ c.edges.toFinset

/-- The residual case: the complementary 2-factor `G - E(c)` has no perfect matching
(it contains an odd cycle). -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    21 < Fintype.card V → ¬ G.IsBipartite → G.IsRegularOfDegree 4 →
      ∀ (v : V) (c : G.Walk v v), IsHamiltonCycle G c →
        (¬ ∃ M : G.Subgraph, M.IsPerfectMatching ∧
            ∀ a b : V, M.Adj a b → s(a, b) ∉ c.edges) →
        ∃ (w : V) (d : G.Walk w w), IsHamiltonCycle G d ∧
          d.edges.toFinset ≠ c.edges.toFinset

/-- A Hamilton cycle plus a perfect matching avoiding its edges is a cubic graph. -/
lemma cubic_of_matching {V : Type} [Fintype V] {G : SimpleGraph V} {v : V}
    {c : G.Walk v v} (hc : IsHamiltonCycle G c) {M : G.Subgraph}
    (hM : M.IsPerfectMatching) (hdisj : ∀ a b : V, M.Adj a b → s(a, b) ∉ c.edges) (u : V) :
    (c.toSubgraph.spanningCoe ⊔ M.spanningCoe).neighborSet u =
      c.toSubgraph.neighborSet u ∪ M.neighborSet u ∧
    Disjoint (c.toSubgraph.neighborSet u) (M.neighborSet u) ∧
    (c.toSubgraph.neighborSet u).ncard = 2 ∧ (M.neighborSet u).ncard = 1 := by
  refine ⟨?_, ?_, hc.1.ncard_neighborSet_toSubgraph_eq_two (hc.2 u), ?_⟩
  · ext w
    simp [SimpleGraph.neighborSet, Subgraph.neighborSet]
  · rw [Set.disjoint_left]
    intro w hw hw'
    exact hdisj u w hw' (Walk.adj_toSubgraph_iff_mem_edges.mp hw)
  · obtain ⟨w, hw, huniq⟩ := hM.1 (hM.2 u)
    rw [Set.ncard_eq_one]
    refine ⟨w, ?_⟩
    ext x
    simp only [Subgraph.mem_neighborSet, Set.mem_singleton_iff]
    exact ⟨fun h => huniq x h, fun h => h ▸ hw⟩

theorem main : H1 → H2 → OMA.R_opg_uniquely_hamiltonian_graphs_R1_H3_R1.H3 := by
  intro parity rest V _ _ G _ hcard hbip hreg v c hc
  by_cases hM : ∃ M : G.Subgraph, M.IsPerfectMatching ∧
      ∀ a b : V, M.Adj a b → s(a, b) ∉ c.edges
  · obtain ⟨M, hMp, hdisj⟩ := hM
    classical
    let K : SimpleGraph V := c.toSubgraph.spanningCoe ⊔ M.spanningCoe
    have hKG : K ≤ G := sup_le (Subgraph.spanningCoe_le _) (Subgraph.spanningCoe_le _)
    have hcK : ∀ e, e ∈ c.edges → e ∈ K.edgeSet := by
      intro e he
      induction e using Sym2.ind with
      | h a b =>
        show K.Adj a b
        exact Or.inl (Walk.adj_toSubgraph_iff_mem_edges.mpr he)
    have hdeg : ∀ u, K.degree u = 3 := by
      intro u
      obtain ⟨hns, hdj, h2, h1⟩ := cubic_of_matching hc hMp hdisj u
      rw [← card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      rw [hns, Set.ncard_union_eq hdj (Set.toFinite _) (Set.toFinite _), h2, h1]
    let cK : K.Walk v v := c.transfer K hcK
    have hcK' : IsHamiltonCycle K cK := by
      refine ⟨hc.1.transfer hcK, ?_⟩
      intro w
      simp only [cK, Walk.support_transfer]
      exact hc.2 w
    have hlen : 3 ≤ c.edges.length := by
      rw [Walk.length_edges]; exact hc.1.three_le_length
    obtain ⟨e, he⟩ : ∃ e, e ∈ c.edges :=
      List.exists_mem_of_ne_nil _ (by intro h; rw [h] at hlen; simp at hlen)
    have heK : e ∈ cK.edges := by
      simp only [cK, Walk.edges_transfer]
      exact he
    obtain ⟨w, d, hd, hne⟩ := parity V K v cK hcK' e heK
      (fun u hu => absurd (by rw [hdeg u]) hu)
    refine ⟨w, d.mapLe hKG, ⟨(Walk.isCycle_mapLe hKG).2 hd.1, ?_⟩, ?_⟩
    · simpa only [Walk.support_mapLe_eq_support] using hd.2
    · simpa only [Walk.edges_mapLe_eq_edges, cK, Walk.edges_transfer] using hne
  · exact rest V G hcard hbip hreg v c hc hM

end OMA.R_opg_uniquely_hamiltonian_graphs_R1_H3_R1_H3_R1
