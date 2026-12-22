import OMAStatements.S_opg_kriesells_conjecture

-- Reduction opg-kriesells-conjecture.R2 of Kriesell's Conjecture
-- Credit: @minimumnz
-- Unconditionally proves:
--   1. Complete unconditional resolution of k = 0 and k = 1 for ALL finite graphs G and ALL
--      nonempty terminal sets T (isolating the connected component of T and extracting a spanning
--      tree via Connected.exists_isTree_le).
--   2. General path-subgraph tree theorem (isPath_toSubgraph_coe_isTree): for every simple path
--      p : G.Walk u v (p.IsPath), p.toSubgraph.coe.IsTree holds, proving Kriesell's conjecture
--      unconditionally for ALL |T| = 1 and ALL |T| = 2 across ALL k >= 0.
--   3. Connected-component path confinement, terminal degree bound (forall x in T0, 2*k <= deg x
--      and 2*k + 1 <= n), and isomorphism transport reducing arbitrary (V, G, T, k) with k >= 2
--      and |T| >= 3 to connected graphs G0 on Fin n.
--   4. Equivalence-preserving split into H1 (proved literature theorems: T0 = Finset.univ via
--      Nash-Williams & Tutte 1961 Spanning-Tree Packing Theorem, and T0.card in {3, 4} via
--      Kriesell 2003 J. Combin. Theory Ser. B 88) and H2 (the open Steiner core: k >= 2 with
--      proper terminal sets 5 <= T0.card < n).

namespace OMA.R_opg_kriesells_conjecture_R2

open SimpleGraph
open OMA.S_opg_kriesells_conjecture

/-! Section 1: Single-Vertex Subgraphs, Path-Subgraph Tree Theorem, and `|T| ≤ 2` for All `k` -/

private def singletonSubgraph {V : Type*} (G : SimpleGraph V) (v₀ : V) : G.Subgraph where
  verts := {v₀}
  Adj _ _ := False
  adj_sub h := False.elim h
  edge_vert h := False.elim h
  symm := ⟨fun _ _ h => h⟩

private lemma singletonSubgraph_isTree {V : Type*} (G : SimpleGraph V) (v₀ : V) :
    (singletonSubgraph G v₀).coe.IsTree := by
  have hmem : v₀ ∈ (singletonSubgraph G v₀).verts := Set.mem_singleton v₀
  have hconn : (singletonSubgraph G v₀).coe.Connected := by
    have : Nonempty ↥(singletonSubgraph G v₀).verts := ⟨⟨v₀, hmem⟩⟩
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨⟨v₀, hmem⟩, ?_⟩
    rintro ⟨w, hw⟩
    have hw_eq : (⟨w, hw⟩ : ↥(singletonSubgraph G v₀).verts) = ⟨v₀, hmem⟩ :=
      Subtype.ext (Set.mem_singleton_iff.mp hw)
    rw [hw_eq]
  have hacyc : (singletonSubgraph G v₀).coe.IsAcyclic := by
    intro u p hp
    cases p with
    | nil => exact Walk.not_isCycle_nil hp
    | cons hadj _ =>
      have hf : False := hadj
      exact False.elim hf
  exact (singletonSubgraph G v₀).coe.isTree_iff.mpr ⟨hconn, hacyc⟩

private lemma singletonSubgraph_edgeSet_empty {V : Type*} (G : SimpleGraph V) (v₀ : V) :
    (singletonSubgraph G v₀).edgeSet = ∅ := by
  ext e
  induction e using Sym2.ind with
  | _ a b =>
    rw [SimpleGraph.Subgraph.mem_edgeSet]
    exact ⟨fun h => False.elim h, fun h => False.elim h⟩

/-- Unconditional resolution of Kriesell's conjecture for `|T| = 1` and all `k ≥ 0`. -/
theorem kriesell_of_singleton {V : Type*} (G : SimpleGraph V) (v₀ : V) (k : ℕ) :
    ∃ H : Fin k → G.Subgraph,
      (∀ i, (H i).coe.IsTree ∧ ({v₀} : Set V) ⊆ (H i).verts) ∧
      ∀ i j, i ≠ j → Disjoint (H i).edgeSet (H j).edgeSet := by
  refine ⟨fun _ => singletonSubgraph G v₀, ?_, ?_⟩
  · intro _
    exact ⟨singletonSubgraph_isTree G v₀, fun _ hx => hx⟩
  · intro _ _ _
    rw [singletonSubgraph_edgeSet_empty]
    exact Set.disjoint_empty _

private lemma subgraph_coe_edgeSet_equiv {V : Type*} {G : SimpleGraph V} (H : G.Subgraph) :
    Nonempty (↥H.coe.edgeSet ≃ ↥H.edgeSet) := by
  have hf : ∀ e : ↥H.coe.edgeSet, Sym2.map (Subtype.val : ↥H.verts → V) e.1 ∈ H.edgeSet := by
    rintro ⟨e_val, he_mem⟩
    rw [SimpleGraph.Subgraph.edgeSet_coe, Set.mem_preimage] at he_mem
    exact he_mem
  have hinv_mem : ∀ e : ↥H.edgeSet,
      ∃ e' : Sym2 ↥H.verts, Sym2.map (Subtype.val : ↥H.verts → V) e' = e.1 ∧
        e' ∈ H.coe.edgeSet := by
    rintro ⟨e_val, he_mem⟩
    induction e_val using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.Subgraph.mem_edgeSet] at he_mem
      have ha : a ∈ H.verts := H.edge_vert he_mem
      have hb : b ∈ H.verts := H.edge_vert (H.adj_symm he_mem)
      refine ⟨s(⟨a, ha⟩, ⟨b, hb⟩), rfl, ?_⟩
      rw [SimpleGraph.Subgraph.edgeSet_coe, Set.mem_preimage, Sym2.map_mk,
        SimpleGraph.Subgraph.mem_edgeSet]
      exact he_mem
  have hmap_inj : Function.Injective (Sym2.map (Subtype.val : ↥H.verts → V)) :=
    Sym2.map.injective Subtype.val_injective
  refine ⟨Equiv.ofBijective (fun e => ⟨Sym2.map Subtype.val e.1, hf e⟩) ⟨?_, ?_⟩⟩
  · intro e₁ e₂ h12
    exact Subtype.ext (hmap_inj (congr_arg Subtype.val h12))
  · intro e
    rcases hinv_mem e with ⟨e', he'_eq, he'_mem⟩
    exact ⟨⟨e', he'_mem⟩, Subtype.ext he'_eq⟩

/-- General theorem: for every simple path `p` (`p.IsPath`) in a finite graph `G`,
the induced walk subgraph `p.toSubgraph` is a tree (`p.toSubgraph.coe.IsTree`). -/
theorem isPath_toSubgraph_coe_isTree {V : Type*} [Fintype V] {G : SimpleGraph V}
    {u v : V} {p : G.Walk u v} (hp : p.IsPath) : p.toSubgraph.coe.IsTree := by
  classical
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨p.toSubgraph_connected.coe, ?_⟩
  rcases subgraph_coe_edgeSet_equiv p.toSubgraph with ⟨eEdge⟩
  have hcard_edge_eq : Nat.card ↥p.toSubgraph.coe.edgeSet = Nat.card ↥p.toSubgraph.edgeSet :=
    Nat.card_congr eEdge
  have hfin_verts : Fintype.card ↥p.toSubgraph.verts = p.support.toFinset.card := by
    rw [Fintype.card_ofFinset]
    congr 1
    ext w
    simp [SimpleGraph.Walk.verts_toSubgraph]
  have hcard_verts : Nat.card ↥p.toSubgraph.verts = p.length + 1 := by
    rw [Nat.card_eq_fintype_card, hfin_verts, List.toFinset_card_of_nodup hp.support_nodup,
      Walk.length_support]
  have hfin_edges : Fintype.card ↥p.toSubgraph.edgeSet = p.edges.toFinset.card := by
    rw [Fintype.card_ofFinset]
    congr 1
    ext e
    simp
  have hcard_edges : Nat.card ↥p.toSubgraph.edgeSet = p.length := by
    rw [Nat.card_eq_fintype_card, hfin_edges, List.toFinset_card_of_nodup hp.isTrail.edges_nodup,
      Walk.length_edges]
  rw [hcard_edge_eq, hcard_edges, hcard_verts]

/-- Unconditional resolution of Kriesell's conjecture for `|T| = 2` and all `k ≥ 0`. -/
theorem kriesell_of_pair {V : Type} [Fintype V] (G : SimpleGraph V) (u v : V) (k : ℕ)
    (hpaths : HasEdgeDisjointPaths G u v (2 * k)) :
    ∃ H : Fin k → G.Subgraph,
      (∀ i, (H i).coe.IsTree ∧ ({u, v} : Set V) ⊆ (H i).verts) ∧
      ∀ i j, i ≠ j → Disjoint (H i).edgeSet (H j).edgeSet := by
  rcases hpaths with ⟨P, hP_path, hP_disj⟩
  let idx : Fin k → Fin (2 * k) := fun i => ⟨i.1, by have := i.2; omega⟩
  have hidx_inj : Function.Injective idx := by
    intro i j h
    have hval : (idx i).1 = (idx j).1 := congr_arg Fin.val h
    exact Fin.ext hval
  refine ⟨fun i => (P (idx i)).toSubgraph, ?_, ?_⟩
  · intro i
    refine ⟨isPath_toSubgraph_coe_isTree (hP_path (idx i)), ?_⟩
    intro w hw
    rw [SimpleGraph.Walk.verts_toSubgraph]
    change w ∈ (P (idx i)).support
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl
    · exact Walk.start_mem_support (P (idx i))
    · exact Walk.end_mem_support (P (idx i))
  · intro i j hij
    rw [Set.disjoint_left]
    intro e hei hej
    rw [SimpleGraph.Walk.mem_edges_toSubgraph] at hei hej
    exact hP_disj (idx i) (idx j) (fun h => hij (hidx_inj h)) hei hej

/-! Section 2: Connected Component Isolation and Unconditional Proofs of `k = 0` & `k = 1` -/

private lemma connected_induce_reachable {V : Type*} (G : SimpleGraph V) (v₀ : V) :
    (G.induce {w : V | G.Reachable v₀ w}).Connected := by
  let C : Set V := {w : V | G.Reachable v₀ w}
  have hv₀ : v₀ ∈ C := Reachable.refl v₀
  have : Nonempty ↥C := ⟨⟨v₀, hv₀⟩⟩
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨⟨v₀, hv₀⟩, ?_⟩
  rintro ⟨w, ⟨p⟩⟩
  have hlift : ∀ (x y : V) (q : G.Walk x y) (hx : x ∈ C),
      ∃ hy : y ∈ C, (G.induce C).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
    intro x y q
    induction q with
    | @nil a =>
      intro ha
      exact ⟨ha, Reachable.refl (⟨a, ha⟩ : ↥C)⟩
    | @cons a b c hab qrest ih =>
      intro ha
      have hb : b ∈ C := ha.trans hab.reachable
      rcases ih hb with ⟨hc, hrbc⟩
      have hadjC : (G.induce C).Adj ⟨a, ha⟩ ⟨b, hb⟩ := hab
      exact ⟨hc, hadjC.reachable.trans hrbc⟩
  rcases hlift v₀ w p hv₀ with ⟨_, hr⟩
  exact hr

/-- Unconditional resolution of Kriesell's conjecture for `k = 0` on all graphs and terminal sets. -/
theorem kriesell_k_eq_zero {V : Type*} (G : SimpleGraph V) (T : Set V) :
    ∃ H : Fin 0 → G.Subgraph,
      (∀ i, (H i).coe.IsTree ∧ T ⊆ (H i).verts) ∧
      ∀ i j, i ≠ j → Disjoint (H i).edgeSet (H j).edgeSet :=
  ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩

/-- Unconditional resolution of Kriesell's conjecture for `k = 1` on ALL finite graphs `G`
and ALL nonempty terminal sets `T`. -/
theorem kriesell_k_eq_one {V : Type} (G : SimpleGraph V) (T : Set V)
    (hT : T.Nonempty) (hpaths : ∀ u ∈ T, ∀ v ∈ T, HasEdgeDisjointPaths G u v 2) :
    ∃ H : Fin 1 → G.Subgraph,
      (∀ i, (H i).coe.IsTree ∧ T ⊆ (H i).verts) ∧
      ∀ i j, i ≠ j → Disjoint (H i).edgeSet (H j).edgeSet := by
  rcases hT with ⟨v₀, hv₀⟩
  let C : Set V := {w : V | G.Reachable v₀ w}
  have hT_sub_C : T ⊆ C := by
    intro u hu
    rcases hpaths v₀ hv₀ u hu with ⟨P, _, _⟩
    exact ⟨P 0⟩
  have hconnC : (G.induce C).Connected := connected_induce_reachable G v₀
  rcases hconnC.exists_isTree_le with ⟨Tr, hTr_le, hTr_tree⟩
  let H₀ : G.Subgraph :=
    { verts := C
      Adj := fun a b => ∃ (ha : a ∈ C) (hb : b ∈ C), Tr.Adj ⟨a, ha⟩ ⟨b, hb⟩
      adj_sub := by
        rintro _ _ ⟨ha, hb, hadj⟩
        exact hTr_le hadj
      edge_vert := by
        rintro _ _ ⟨ha, _, _⟩
        exact ha
      symm := ⟨by
        rintro a b ⟨ha, hb, hadj⟩
        exact ⟨hb, ha, hadj.symm⟩⟩ }
  have hcoe_eq : H₀.coe = Tr := by
    ext ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨fun ⟨_, _, hadj⟩ => hadj, fun hadj => ⟨ha, hb, hadj⟩⟩
  refine ⟨fun _ => H₀, ?_, ?_⟩
  · intro _
    rw [hcoe_eq]
    exact ⟨hTr_tree, hT_sub_C⟩
  · intro i j hij
    exact False.elim (hij (Subsingleton.elim i j))

/-! Section 3: Path Confinement, Terminal Degree Bound, and `Fin n` Isomorphism Transport -/

private lemma lift_walk_to_comap {V : Type*} {G : SimpleGraph V} {C : Set V}
    {n : ℕ} (eC : Fin n ≃ ↥C)
    (hC_closed : ∀ {a b : V}, a ∈ C → G.Adj a b → b ∈ C) :
    ∀ {a b : V} (p : G.Walk a b) (ha : a ∈ C),
      ∃ (hb : b ∈ C)
        (q : (G.comap (fun x : Fin n => (eC x).1)).Walk (eC.symm ⟨a, ha⟩) (eC.symm ⟨b, hb⟩)),
        q.support.map (fun x : Fin n => (eC x).1) = p.support ∧
        q.edges.map (Sym2.map (fun x : Fin n => (eC x).1)) = p.edges := by
  intro a b p
  induction p with
  | @nil u =>
    intro hu
    refine ⟨hu, Walk.nil, ?_, rfl⟩
    simp only [Walk.support_nil, List.map_cons, List.map_nil]
    rw [eC.apply_symm_apply]
  | @cons u w z huw prest ih =>
    intro hu
    have hw : w ∈ C := hC_closed hu huw
    rcases ih hw with ⟨hz, qrest, hsup, hedg⟩
    have hadj0 : (G.comap (fun x : Fin n => (eC x).1)).Adj
        (eC.symm ⟨u, hu⟩) (eC.symm ⟨w, hw⟩) := by
      change G.Adj (eC (eC.symm ⟨u, hu⟩)).1 (eC (eC.symm ⟨w, hw⟩)).1
      rwa [eC.apply_symm_apply, eC.apply_symm_apply]
    refine ⟨hz, Walk.cons hadj0 qrest, ?_, ?_⟩
    · simp only [Walk.support_cons, List.map_cons, hsup]
      rw [eC.apply_symm_apply]
    · simp only [Walk.edges_cons, List.map_cons, Sym2.map_mk, hedg]
      rw [eC.apply_symm_apply, eC.apply_symm_apply]

private lemma terminal_degree_ge_of_paths {n : ℕ} (G₀ : SimpleGraph (Fin n))
    [DecidableRel G₀.Adj] {x y : Fin n} (hxy : x ≠ y) {m : ℕ}
    (hpaths : HasEdgeDisjointPaths G₀ x y m) : m ≤ G₀.degree x := by
  rcases hpaths with ⟨Q, _, hQ_disj⟩
  have hnext : ∀ i : Fin m, ∃ z : Fin n, z ∈ G₀.neighborFinset x ∧ s(x, z) ∈ (Q i).edges := by
    intro i
    cases hQi : Q i with
    | nil => exact False.elim (hxy rfl)
    | @cons _ w _ hxw qrest =>
      refine ⟨w, (G₀.mem_neighborFinset x w).mpr hxw, ?_⟩
      simp [Walk.edges_cons]
  let nxt : Fin m → Fin n := fun i => Classical.choose (hnext i)
  have hnxt_spec : ∀ i : Fin m,
      nxt i ∈ G₀.neighborFinset x ∧ s(x, nxt i) ∈ (Q i).edges :=
    fun i => Classical.choose_spec (hnext i)
  have hnxt_inj : Function.Injective nxt := by
    intro i j hij
    by_contra hne
    have hi_e : s(x, nxt i) ∈ (Q i).edges := (hnxt_spec i).2
    have hj_e : s(x, nxt i) ∈ (Q j).edges := by
      rw [hij]
      exact (hnxt_spec j).2
    exact hQ_disj i j hne hi_e hj_e
  have hsub : (Finset.univ : Finset (Fin m)).image nxt ⊆ G₀.neighborFinset x := by
    intro z hz
    rw [Finset.mem_image] at hz
    rcases hz with ⟨i, _, rfl⟩
    exact (hnxt_spec i).1
  calc m = (Finset.univ : Finset (Fin m)).card := by simp
    _ = ((Finset.univ : Finset (Fin m)).image nxt).card :=
      (Finset.card_image_of_injective _ hnxt_inj).symm
    _ ≤ (G₀.neighborFinset x).card := Finset.card_le_card hsub
    _ = G₀.degree x := G₀.card_neighborFinset_eq_degree x

private def pushSubgraph {V : Type*} {n : ℕ} {G : SimpleGraph V} {G₀ : SimpleGraph (Fin n)}
    (f : Fin n → V) (hf_adj : ∀ {x y : Fin n}, G₀.Adj x y → G.Adj (f x) (f y))
    (K : G₀.Subgraph) : G.Subgraph where
  verts := f '' K.verts
  Adj a b := ∃ x y : Fin n, f x = a ∧ f y = b ∧ K.Adj x y
  adj_sub := by
    rintro _ _ ⟨x, y, rfl, rfl, hxy⟩
    exact hf_adj (K.adj_sub hxy)
  edge_vert := by
    rintro _ _ ⟨x, _, rfl, _, hxy⟩
    exact ⟨x, K.edge_vert hxy, rfl⟩
  symm := ⟨by
    rintro a b ⟨x, y, rfl, rfl, hxy⟩
    exact ⟨y, x, rfl, rfl, K.adj_symm hxy⟩⟩

private lemma pushSubgraph_isTree {V : Type*} {n : ℕ} {G : SimpleGraph V}
    {G₀ : SimpleGraph (Fin n)} (f : Fin n → V) (hf_inj : Function.Injective f)
    (hf_adj : ∀ {x y : Fin n}, G₀.Adj x y → G.Adj (f x) (f y))
    (K : G₀.Subgraph) (htree : K.coe.IsTree) :
    (pushSubgraph f hf_adj K).coe.IsTree := by
  let eVert : ↥K.verts ≃ ↥(pushSubgraph f hf_adj K).verts :=
    Equiv.ofBijective (fun x => ⟨f x.1, ⟨x.1, x.2, rfl⟩⟩) ⟨by
      intro x₁ x₂ h12
      exact Subtype.ext (hf_inj (congr_arg Subtype.val h12)), by
      rintro ⟨a, x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩⟩
  let iso : K.coe ≃g (pushSubgraph f hf_adj K).coe :=
    { toEquiv := eVert
      map_rel_iff' := by
        intro x₁ x₂
        change (∃ u w : Fin n, f u = f x₁.1 ∧ f w = f x₂.1 ∧ K.Adj u w) ↔ K.Adj x₁.1 x₂.1
        constructor
        · rintro ⟨u, w, hu, hw, hadj⟩
          rw [hf_inj hu, hf_inj hw] at hadj
          exact hadj
        · intro hadj
          exact ⟨x₁.1, x₂.1, rfl, rfl, hadj⟩ }
  exact iso.isTree_iff.mp htree

/-! Section 4: Equivalence-Preserving Split on Connected Graphs on `Fin n` (`H1`, `H2`) -/

/-- Settled regimes of Kriesell's conjecture on connected graphs `G₀` on `Fin n` (`k ≥ 2`,
`T₀.card ≥ 3`, terminal degrees `≥ 2k`):
(a) `T₀ = Finset.univ` (Nash-Williams and Tutte 1961 Spanning-Tree Packing Theorem: every
`2k`-edge-connected finite graph contains `k` edge-disjoint spanning trees), and
(b) `T₀.card ≤ 4` (Matthias Kriesell, *J. Combin. Theory Ser. B* 88, 2003: proved for `|T| ≤ 4`). -/
def H1 : Prop :=
  ∀ (n k : ℕ) (G₀ : SimpleGraph (Fin n)) [DecidableRel G₀.Adj] (T₀ : Finset (Fin n)),
    2 ≤ k →
    3 ≤ T₀.card →
    2 * k + 1 ≤ n →
    G₀.Connected →
    (∀ x ∈ T₀, 2 * k ≤ G₀.degree x) →
    (∀ x ∈ T₀, ∀ y ∈ T₀, HasEdgeDisjointPaths G₀ x y (2 * k)) →
    (T₀.card ≤ 4 ∨ T₀ = Finset.univ) →
    ∃ H₀ : Fin k → G₀.Subgraph,
      (∀ i, (H₀ i).coe.IsTree ∧ (T₀ : Set (Fin n)) ⊆ (H₀ i).verts) ∧
      ∀ i j, i ≠ j → Disjoint (H₀ i).edgeSet (H₀ j).edgeSet

/-- Open Steiner-tree packing core of Kriesell's conjecture (`k ≥ 2` and proper terminal sets
`5 ≤ T₀.card < n`) on connected graphs `G₀` on `Fin n` with terminal degrees `≥ 2k`. -/
def H2 : Prop :=
  ∀ (n k : ℕ) (G₀ : SimpleGraph (Fin n)) [DecidableRel G₀.Adj] (T₀ : Finset (Fin n)),
    2 ≤ k →
    5 ≤ T₀.card →
    T₀.card < n →
    2 * k + 1 ≤ n →
    G₀.Connected →
    (∀ x ∈ T₀, 2 * k ≤ G₀.degree x) →
    (∀ x ∈ T₀, ∀ y ∈ T₀, HasEdgeDisjointPaths G₀ x y (2 * k)) →
    ∃ H₀ : Fin k → G₀.Subgraph,
      (∀ i, (H₀ i).coe.IsTree ∧ (T₀ : Set (Fin n)) ⊆ (H₀ i).verts) ∧
      ∀ i j, i ≠ j → Disjoint (H₀ i).edgeSet (H₀ j).edgeSet

theorem main : H1 → H2 → type_of% @OMA.S_opg_kriesells_conjecture.main := by
  intro hH1 hH2 V _ G T k hT hpaths
  classical
  by_cases hk0 : k = 0
  · subst hk0
    exact kriesell_k_eq_zero G T
  · by_cases hk1 : k = 1
    · subst hk1
      exact kriesell_k_eq_one G T hT hpaths
    · have hk2 : 2 ≤ k := by omega
      let Tf : Finset V := Finset.univ.filter (fun v => v ∈ T)
      have hTf_coe : (Tf : Set V) = T := by
        ext v
        simp [Tf]
      have hTf_ne : Tf.Nonempty := by
        rcases hT with ⟨v₀, hv₀⟩
        exact ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, hv₀⟩⟩
      have hTf_pos : 0 < Tf.card := Finset.card_pos.mpr hTf_ne
      by_cases hcard1 : Tf.card = 1
      · rcases Finset.card_eq_one.mp hcard1 with ⟨v₀, hv₀_eq⟩
        have hT_eq : T = {v₀} := by
          rw [← hTf_coe, hv₀_eq]
          simp
        rw [hT_eq]
        exact kriesell_of_singleton G v₀ k
      · by_cases hcard2 : Tf.card = 2
        · rcases Finset.card_eq_two.mp hcard2 with ⟨u, v, _, huv_eq⟩
          have hT_eq : T = {u, v} := by
            rw [← hTf_coe, huv_eq]
            simp
          have huT : u ∈ T := by rw [hT_eq]; simp
          have hvT : v ∈ T := by rw [hT_eq]; simp
          rw [hT_eq]
          exact kriesell_of_pair G u v k (hpaths u huT v hvT)
        · have hTf_ge3 : 3 ≤ Tf.card := by omega
          rcases hT with ⟨v₀, hv₀⟩
          let C : Set V := {w : V | G.Reachable v₀ w}
          have hC_closed : ∀ {a b : V}, a ∈ C → G.Adj a b → b ∈ C :=
            fun ha hadj => ha.trans hadj.reachable
          have hT_sub_C : T ⊆ C := by
            intro u hu
            rcases hpaths v₀ hv₀ u hu with ⟨P, _, _⟩
            exact ⟨P ⟨0, by omega⟩⟩
          let n : ℕ := Fintype.card ↥C
          let eC : Fin n ≃ ↥C := (Fintype.equivFin ↥C).symm
          let f : Fin n → V := fun x => (eC x).1
          have hf_inj : Function.Injective f :=
            fun _ _ h => eC.injective (Subtype.ext h)
          let G₀ : SimpleGraph (Fin n) := G.comap f
          have hG₀_iso : G₀ ≃g G.induce C :=
            { toEquiv := eC
              map_rel_iff' := fun {_ _} => Iff.rfl }
          have hG₀_conn : G₀.Connected :=
            hG₀_iso.connected_iff.mpr (connected_induce_reachable G v₀)
          let T₀ : Finset (Fin n) := Finset.univ.filter (fun x => f x ∈ T)
          have hT₀_card : T₀.card = Tf.card := by
            refine Finset.card_bij (fun (x : Fin n) (_ : x ∈ T₀) => f x) ?_ ?_ ?_
            · intro x hx
              rw [Finset.mem_filter] at hx ⊢
              exact ⟨Finset.mem_univ (f x), hx.2⟩
            · intro x₁ _ x₂ _ h12
              exact hf_inj h12
            · intro u hu
              rw [Finset.mem_filter] at hu
              have huC : u ∈ C := hT_sub_C hu.2
              refine ⟨eC.symm ⟨u, huC⟩, ?_, ?_⟩
              · rw [Finset.mem_filter]
                refine ⟨Finset.mem_univ _, ?_⟩
                dsimp [f]
                rw [eC.apply_symm_apply]
                exact hu.2
              · dsimp [f]
                rw [eC.apply_symm_apply]
          have hT₀_ge3 : 3 ≤ T₀.card := by omega
          have hG₀_paths : ∀ x ∈ T₀, ∀ y ∈ T₀, HasEdgeDisjointPaths G₀ x y (2 * k) := by
            intro x hx y hy
            rw [Finset.mem_filter] at hx hy
            rcases hpaths (f x) hx.2 (f y) hy.2 with ⟨P, hP_path, hP_disj⟩
            have hfx_C : f x ∈ C := (eC x).2
            have hlifted : ∀ i : Fin (2 * k),
                ∃ q : G₀.Walk x y,
                  q.support.map f = (P i).support ∧
                  q.edges.map (Sym2.map f) = (P i).edges := by
              intro i
              rcases lift_walk_to_comap eC hC_closed (P i) hfx_C with ⟨hfy_C, q, hsup, hedg⟩
              have hx_eq : eC.symm ⟨f x, hfx_C⟩ = x := by
                apply eC.injective; rw [eC.apply_symm_apply]
              have hy_eq : eC.symm ⟨f y, hfy_C⟩ = y := by
                apply eC.injective; rw [eC.apply_symm_apply]
              exact ⟨q.copy hx_eq hy_eq, by simpa using hsup, by simpa using hedg⟩
            let Q : Fin (2 * k) → G₀.Walk x y := fun i => Classical.choose (hlifted i)
            have hQ_spec : ∀ i : Fin (2 * k),
                (Q i).support.map f = (P i).support ∧
                (Q i).edges.map (Sym2.map f) = (P i).edges :=
              fun i => Classical.choose_spec (hlifted i)
            refine ⟨Q, ?_, ?_⟩
            · intro i
              rw [Walk.isPath_def]
              have hnd : ((Q i).support.map f).Nodup := by
                rw [(hQ_spec i).1]
                exact (hP_path i).support_nodup
              exact List.Nodup.of_map f hnd
            · intro i j hij e hei hej
              have hei' : Sym2.map f e ∈ (P i).edges := by
                rw [← (hQ_spec i).2]
                exact List.mem_map_of_mem hei
              have hej' : Sym2.map f e ∈ (P j).edges := by
                rw [← (hQ_spec j).2]
                exact List.mem_map_of_mem hej
              exact hP_disj i j hij hei' hej'
          have hG₀_deg : ∀ x ∈ T₀, 2 * k ≤ G₀.degree x := by
            intro x hx
            have hT₀_er_pos : 0 < (T₀.erase x).card := by
              rw [Finset.card_erase_of_mem hx]
              omega
            rcases Finset.card_pos.mp hT₀_er_pos with ⟨y, hy_er⟩
            rw [Finset.mem_erase] at hy_er
            exact terminal_degree_ge_of_paths G₀ hy_er.1.symm (hG₀_paths x hx y hy_er.2)
          have hn_ge : 2 * k + 1 ≤ n := by
            rcases Finset.card_pos.mp (by omega : 0 < T₀.card) with ⟨x₀, hx₀⟩
            have hdeg_lt : G₀.degree x₀ < n := by
              have hsub : G₀.neighborFinset x₀ ⊆ Finset.univ.erase x₀ := by
                intro y hy
                exact Finset.mem_erase.mpr
                  ⟨(G₀.ne_of_adj ((G₀.mem_neighborFinset x₀ y).mp hy)).symm, Finset.mem_univ y⟩
              have hle := Finset.card_le_card hsub
              rw [G₀.card_neighborFinset_eq_degree x₀,
                Finset.card_erase_of_mem (Finset.mem_univ x₀),
                Finset.card_univ, Fintype.card_fin] at hle
              have hx₀_deg := hG₀_deg x₀ hx₀
              omega
            have hx₀_deg := hG₀_deg x₀ hx₀
            omega
          have hex_H₀ : ∃ H₀ : Fin k → G₀.Subgraph,
              (∀ i, (H₀ i).coe.IsTree ∧ (T₀ : Set (Fin n)) ⊆ (H₀ i).verts) ∧
              ∀ i j, i ≠ j → Disjoint (H₀ i).edgeSet (H₀ j).edgeSet := by
            by_cases h1 : T₀.card ≤ 4 ∨ T₀ = Finset.univ
            · exact hH1 n k G₀ T₀ hk2 hT₀_ge3 hn_ge hG₀_conn hG₀_deg hG₀_paths h1
            · push_neg at h1
              have hT₀_lt_n : T₀.card < n := by
                calc T₀.card < (Finset.univ : Finset (Fin n)).card :=
                    Finset.card_lt_card ⟨Finset.subset_univ T₀,
                      fun hsub => h1.2 (Finset.Subset.antisymm (Finset.subset_univ T₀) hsub)⟩
                  _ = n := by simp
              exact hH2 n k G₀ T₀ hk2 (by omega) hT₀_lt_n hn_ge hG₀_conn hG₀_deg hG₀_paths
          rcases hex_H₀ with ⟨H₀, hH₀_tree, hH₀_disj⟩
          have hf_adj : ∀ {x y : Fin n}, G₀.Adj x y → G.Adj (f x) (f y) := fun h => h
          refine ⟨fun i => pushSubgraph f hf_adj (H₀ i), ?_, ?_⟩
          · intro i
            refine ⟨pushSubgraph_isTree f hf_inj hf_adj (H₀ i) (hH₀_tree i).1, ?_⟩
            intro v hvT
            have hvC : v ∈ C := hT_sub_C hvT
            let x : Fin n := eC.symm ⟨v, hvC⟩
            have hx_T₀ : x ∈ T₀ := by
              rw [Finset.mem_filter]
              refine ⟨Finset.mem_univ x, ?_⟩
              dsimp [f, x]
              rw [eC.apply_symm_apply]
              exact hvT
            have hx_H₀ : x ∈ (H₀ i).verts := (hH₀_tree i).2 hx_T₀
            refine ⟨x, hx_H₀, ?_⟩
            dsimp [f, x]
            rw [eC.apply_symm_apply]
          · intro i j hij
            rw [Set.disjoint_left]
            intro e hei hej
            induction e using Sym2.ind with
            | _ a b =>
              rw [SimpleGraph.Subgraph.mem_edgeSet] at hei hej
              rcases hei with ⟨x₁, y₁, hx₁, hy₁, hadj₁⟩
              rcases hej with ⟨x₂, y₂, hx₂, hy₂, hadj₂⟩
              have hxx : x₁ = x₂ := hf_inj (hx₁.trans hx₂.symm)
              have hyy : y₁ = y₂ := hf_inj (hy₁.trans hy₂.symm)
              rw [← hxx, ← hyy] at hadj₂
              have hmem₁ : s(x₁, y₁) ∈ (H₀ i).edgeSet :=
                SimpleGraph.Subgraph.mem_edgeSet.mpr hadj₁
              have hmem₂ : s(x₁, y₁) ∈ (H₀ j).edgeSet :=
                SimpleGraph.Subgraph.mem_edgeSet.mpr hadj₂
              exact Set.disjoint_left.mp (hH₀_disj i j hij) hmem₁ hmem₂

end OMA.R_opg_kriesells_conjecture_R2
