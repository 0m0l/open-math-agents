import OMAReductions.R_wp_conway_s_thrackle_conjecture_that_thrackles_cannot_have_more_edges_than_vertices_R1_H2_R1

/-!
# The two degree-three vertices give a theta or a dumbbell

Credit: @skoll43. Adapted from the Apache-2.0 LeanPool contribution by buncho fais,
Copyright (c) 2026 buncho fais, with AI assistance.
https://github.com/LeanPool/lean-pool/tree/4b84d02d8b6f4205d74041a5d00ef529aa3bfe8a/LeanPool/BicyclicCores
Changes to CycleDecomposition and CoreClassification: specialize to two branch vertices,
inline the graph of each walk and express both shapes as existential propositions.
The topological exclusions remain open as H1 and H2.
-/

namespace OMA.R_wp_conway_s_thrackle_conjecture_that_thrackles_cannot_have_more_edges_than_vertices_R1_H2_R1_H2_R1

open OMA.S_wp_conway_s_thrackle_conjecture_that_thrackles_cannot_have_more_edges_than_vertices
open SimpleGraph
open scoped BigOperators

variable {V : Type} {G : SimpleGraph V}

private theorem spanning_neighbors (H : G.Subgraph) (v : V) :
    H.spanningCoe.neighborSet v = H.neighborSet v := rfl

theorem walkGraph_le {a b : V} (p : G.Walk a b) : p.toSubgraph.spanningCoe ≤ G :=
  p.toSubgraph.spanningCoe_le

theorem walkGraph_degree_zero {a b v : V} (p : G.Walk a b)
    (hv : v ∉ p.support) : ((p.toSubgraph.spanningCoe).neighborSet v).ncard = 0 := by
  have he : p.toSubgraph.neighborSet v = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro w hw
    exact hv (p.mem_verts_toSubgraph.mp (p.toSubgraph.edge_vert hw))
  rw [spanning_neighbors, he, Set.ncard_empty]

theorem cycle_degree {a v : V} {p : G.Walk a a} (hp : p.IsCycle)
    (hv : v ∈ p.support) : ((p.toSubgraph.spanningCoe).neighborSet v).ncard = 2 :=
  hp.ncard_neighborSet_toSubgraph_eq_two hv

theorem path_degree_internal {a b v : V} {p : G.Walk a b} (hp : p.IsPath)
    (hv : v ∈ p.support) (ha : v ≠ a) (hb : v ≠ b) :
    ((p.toSubgraph.spanningCoe).neighborSet v).ncard = 2 := by
  obtain ⟨i, hi, hle⟩ := p.mem_support_iff_exists_getVert.mp hv
  have h0 : i ≠ 0 := by intro h; subst h; exact ha (by simpa using hi.symm)
  have hlt : i < p.length := by
    by_contra hn
    have he : i = p.length := by omega
    subst he
    exact hb (by simpa using hi.symm)
  rw [← hi]
  exact hp.ncard_neighborSet_toSubgraph_internal_eq_two h0 hlt

theorem path_degree_start {a b : V} {p : G.Walk a b} (hp : p.IsPath)
    (hab : a ≠ b) : ((p.toSubgraph.spanningCoe).neighborSet a).ncard = 1 := by
  rw [spanning_neighbors,
    hp.neighborSet_toSubgraph_startpoint (Walk.not_nil_of_ne hab)]
  simp

theorem path_degree_end {a b : V} {p : G.Walk a b} (hp : p.IsPath)
    (hab : a ≠ b) : ((p.toSubgraph.spanningCoe).neighborSet b).ncard = 1 := by
  rw [spanning_neighbors,
    hp.neighborSet_toSubgraph_endpoint (Walk.not_nil_of_ne hab)]
  simp

theorem degree_sdiff [Finite V] {H : SimpleGraph V} (hle : H ≤ G) (v : V) :
    ((G \ H).neighborSet v).ncard =
      (G.neighborSet v).ncard - (H.neighborSet v).ncard := by
  rw [neighborSet_sdiff]
  exact Set.ncard_sdiff (neighborSet_mono hle v)

/-- A subgraph using every neighbor at a vertex is locally the whole graph. -/
theorem saturated_neighbors [Finite V] {H : SimpleGraph V} (hle : H ≤ G) {v : V}
    (hcard : (G.neighborSet v).ncard ≤ (H.neighborSet v).ncard) :
    H.neighborSet v = G.neighborSet v :=
  Set.eq_of_subset_of_ncard_le (neighborSet_mono hle v) hcard

/-- Adjacency-closed sets contain every vertex reachable from one of their vertices. -/
theorem mem_of_reachable {S : Set V}
    (hclosed : ∀ ⦃v w⦄, v ∈ S → G.Adj v w → w ∈ S)
    {a b : V} (ha : a ∈ S) (hab : G.Reachable a b) : b ∈ S := by
  obtain ⟨p⟩ := hab
  induction p with
  | nil => exact ha
  | cons h p ih => exact ih (hclosed ha h)

theorem cycle_closed [Finite V] {a : V} {p : G.Walk a a} (hp : p.IsCycle)
    (hdeg : ∀ v ∈ p.support, (G.neighborSet v).ncard ≤ 2)
    {v w : V} (hv : v ∈ p.support) (hadj : G.Adj v w) : w ∈ p.support := by
  have he := saturated_neighbors (walkGraph_le p)
    ((hdeg v hv).trans_eq (cycle_degree hp hv).symm)
  have hm : w ∈ (p.toSubgraph.spanningCoe).neighborSet v := he.symm ▸ hadj
  have hm' : p.toSubgraph.Adj v w := hm
  exact p.mem_verts_toSubgraph.mp hm'.snd_mem

/-- A cycle whose vertices have degree two contains their whole connected component. -/
theorem cycle_contains_reachable [Finite V] {a b : V} {p : G.Walk a a} (hp : p.IsCycle)
    (hdeg : ∀ v ∈ p.support, (G.neighborSet v).ncard ≤ 2)
    (hab : G.Reachable a b) : b ∈ p.support :=
  mem_of_reachable (G := G) (S := {v | v ∈ p.support})
    (fun _ _ hv h => cycle_closed hp hdeg hv h) p.start_mem_support hab

/-- A vertex of degree two in a finite graph with degrees zero or two lies on a cycle. -/
theorem exists_cycle_at_of_zero_or_two [Finite V]
    (hdeg : ∀ v, (G.neighborSet v).ncard = 0 ∨ (G.neighborSet v).ncard = 2)
    (a : V) (ha : (G.neighborSet a).ncard = 2) :
    ∃ p : G.Walk a a, p.IsCycle := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let C := G.connectedComponentMk a
  let _ : DecidablePred (· ∈ C.supp) := fun _ => Classical.propDecidable _
  have hCa : a ∈ C.supp := rfl
  have htransfer (v : C) : C.toSimpleGraph.degree v = G.degree v :=
    G.degree_induce_of_neighborSet_subset
      (fun _ hw => C.mem_supp_of_adj_mem_supp v.property hw)
  have hapos : 0 < G.degree a := by rw [← G.card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard, ha]; omega
  obtain ⟨b, hab⟩ := (G.degree_pos_iff_exists_adj a).mp hapos
  have hCb := C.mem_supp_of_adj_mem_supp hCa hab
  let _ : Nontrivial C := ⟨⟨⟨a, hCa⟩, ⟨b, hCb⟩, fun h => hab.ne (congrArg Subtype.val h)⟩⟩
  have htwo (v : C) : C.toSimpleGraph.degree v = 2 := by
    have hpos := C.connected_toSimpleGraph.preconnected.degree_pos_of_nontrivial v
    rw [htransfer] at hpos ⊢
    rw [← G.card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard] at hpos ⊢
    rcases hdeg v with h | h
    · omega
    · exact h
  have hcount : Nat.card C ≤ C.toSimpleGraph.edgeSet.ncard := by
    have hsum := C.toSimpleGraph.sum_degrees_eq_twice_card_edges
    simp only [htwo, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      edgeFinset_card] at hsum
    simp only [Nat.card_eq_fintype_card, Set.ncard_eq_toFinset_card',
      Set.toFinset_card] at *
    omega
  have hcycle : ∃ u : C, ∃ c : C.toSimpleGraph.Walk u u, c.IsCycle := by
    by_contra noCycle
    have tree : C.toSimpleGraph.IsTree :=
      ⟨C.connected_toSimpleGraph, fun {v} c hc => noCycle ⟨v, c, hc⟩⟩
    have size := (isTree_iff_connected_and_card.mp tree).2
    change Nat.card C ≤ Nat.card C.toSimpleGraph.edgeSet at hcount
    omega
  obtain ⟨u, c, hc⟩ := hcycle
  let q := c.map C.toSimpleGraph_hom
  have hq : q.IsCycle := hc.map Subtype.val_injective
  have haq : a ∈ q.support := cycle_contains_reachable hq
    (fun v _ => by rcases hdeg v with h | h <;> omega)
    (C.reachable_of_mem_supp u.property hCa)
  exact ⟨q.rotate a haq, hq.rotate haq⟩

theorem walkGraph_mapLe {H : SimpleGraph V} (hle : H ≤ G)
    {a b : V} (p : H.Walk a b) : (p.mapLe hle).toSubgraph.spanningCoe = p.toSubgraph.spanningCoe := by
  ext v w
  exact Walk.adj_toSubgraph_mapLe hle

theorem degree_sup [Finite V] {H K : SimpleGraph V} (hd : Disjoint H K) (v : V) :
    ((H ⊔ K).neighborSet v).ncard =
      (H.neighborSet v).ncard + (K.neighborSet v).ncard := by
  rw [neighborSet_sup, Set.ncard_union_eq]
  exact (disjoint_neighborSet.mpr hd) v

/-- A nonempty locally saturated subgraph of a connected finite graph is the whole graph. -/
theorem eq_of_saturated [Finite V] (hconn : G.Connected) {H : SimpleGraph V}
    (hle : H ≤ G) (a : V) (ha : 0 < (H.neighborSet a).ncard)
    (hsat : ∀ v, 0 < (H.neighborSet v).ncard →
      (G.neighborSet v).ncard ≤ (H.neighborSet v).ncard) : G = H := by
  have hall (v : V) : 0 < (H.neighborSet v).ncard := by
    apply mem_of_reachable (G := G) (S := {v | 0 < (H.neighborSet v).ncard})
      (fun v w hv hadj => ?_) ha (hconn a v)
    have he := saturated_neighbors hle (hsat v hv)
    have hH : H.Adj v w := by
      change w ∈ H.neighborSet v
      rw [he]
      exact hadj
    change 0 < (H.neighborSet w).ncard
    rw [Set.ncard_pos]
    exact ⟨v, hH.symm⟩
  apply le_antisymm ?_ hle
  intro v w hvw
  change w ∈ H.neighborSet v
  rw [saturated_neighbors hle (hsat v (hall v))]
  exact hvw

theorem walkGraph_degree_pos_iff {a b v : V} {p : G.Walk a b}
    (hn : ¬ p.Nil) : 0 < ((p.toSubgraph.spanningCoe).neighborSet v).ncard ↔ v ∈ p.support := by
  rw [spanning_neighbors, Set.ncard_pos p.finite_neighborSet_toSubgraph]
  constructor
  · rintro ⟨w, hw⟩
    exact p.mem_verts_toSubgraph.mp (p.toSubgraph.edge_vert hw)
  · intro hv
    obtain ⟨e, he, hve⟩ := (p.mem_support_iff_exists_mem_edges_of_not_nil hn).mp hv
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hve
    exact ⟨w, p.adj_toSubgraph_iff_mem_edges.mpr he⟩

theorem vertices_of_cover_two {a b c d v : V}
    (p : G.Walk a b) (q : G.Walk c d) (hcover : G = p.toSubgraph.spanningCoe ⊔ q.toSubgraph.spanningCoe)
    (hpos : 0 < (G.neighborSet v).ncard) : v ∈ p.support ∨ v ∈ q.support := by
  obtain ⟨w, hw⟩ := Set.nonempty_of_ncard_ne_zero hpos.ne.symm
  have hadj : (p.toSubgraph.spanningCoe ⊔ q.toSubgraph.spanningCoe).Adj v w := by rw [← hcover]; exact hw
  rcases hadj with h | h
  · exact Or.inl (p.mem_verts_toSubgraph.mp (p.toSubgraph.edge_vert h))
  · exact Or.inr (q.mem_verts_toSubgraph.mp (q.toSubgraph.edge_vert h))

theorem vertices_of_cover_three {a b c d e f v : V}
    (p : G.Walk a b) (q : G.Walk c d) (r : G.Walk e f)
    (hcover : G = p.toSubgraph.spanningCoe ⊔ q.toSubgraph.spanningCoe ⊔ r.toSubgraph.spanningCoe)
    (hpos : 0 < (G.neighborSet v).ncard) : v ∈ p.support ∨ v ∈ q.support ∨ v ∈ r.support := by
  obtain ⟨w, hw⟩ := Set.nonempty_of_ncard_ne_zero hpos.ne.symm
  have hadj : (p.toSubgraph.spanningCoe ⊔ q.toSubgraph.spanningCoe ⊔ r.toSubgraph.spanningCoe).Adj v w := by
    rw [← hcover]; exact hw
  rcases hadj with (h | h) | h
  · exact Or.inl (p.mem_verts_toSubgraph.mp (p.toSubgraph.edge_vert h))
  · exact Or.inr (Or.inl (q.mem_verts_toSubgraph.mp (q.toSubgraph.edge_vert h)))
  · exact Or.inr (Or.inr (r.mem_verts_toSubgraph.mp (r.toSubgraph.edge_vert h)))

section
variable [Finite V]

omit [Finite V] in
private theorem disjoint_of_le_sdiff {H K : SimpleGraph V} (hk : K ≤ G \ H) :
    Disjoint H K := by
  apply disjoint_neighborSet.mp
  intro v
  apply Set.disjoint_left.mpr
  intro w hH hK
  exact (hk hK).2 hH

private theorem degree_mono {H K : SimpleGraph V} (hle : H ≤ K) (v : V) :
    (H.neighborSet v).ncard ≤ (K.neighborSet v).ncard :=
  Set.ncard_le_ncard (neighborSet_mono hle v)

private theorem two_le_degree_sup_of_pos {H K : SimpleGraph V} {v : V}
    (disjoint : Disjoint H K)
    (left : 0 < (H.neighborSet v).ncard → 2 ≤ (H.neighborSet v).ncard)
    (right : 0 < (K.neighborSet v).ncard → 2 ≤ (K.neighborSet v).ncard)
    (positive : 0 < ((H ⊔ K).neighborSet v).ncard) :
    2 ≤ ((H ⊔ K).neighborSet v).ncard := by
  rw [degree_sup disjoint] at positive ⊢
  by_cases leftPositive : 0 < (H.neighborSet v).ncard
  · have := left leftPositive
    omega
  · have := right (by omega)
    omega

omit [Finite V] in
private theorem two_le_walk_degree_of_pos {a b v : V} (p : G.Walk a b)
    (nonempty : ¬ p.Nil)
    (degree : v ∈ p.support → ((p.toSubgraph.spanningCoe).neighborSet v).ncard = 2)
    (positive : 0 < ((p.toSubgraph.spanningCoe).neighborSet v).ncard) :
    2 ≤ ((p.toSubgraph.spanningCoe).neighborSet v).ncard :=
  (degree ((walkGraph_degree_pos_iff nonempty).mp positive)).ge

/-- Joining the two degree-three vertices leaves either one cycle or two. -/
theorem theta_or_dumbbell_of_degree_three (hconn : G.Connected) (a b : V)
    (hab : a ≠ b) (ha : (G.neighborSet a).ncard = 3)
    (hb : (G.neighborSet b).ncard = 3)
    (hrest : ∀ v, v ≠ a → v ≠ b → (G.neighborSet v).ncard = 2) :
    (∃ (c : G.Walk a a) (p : G.Walk a b),
      c.IsCycle ∧ b ∈ c.support ∧ p.IsPath ∧
      (∀ v, v ∈ p.support → v ∈ c.support → v = a ∨ v = b) ∧
      Disjoint p.toSubgraph.spanningCoe c.toSubgraph.spanningCoe ∧
      G = p.toSubgraph.spanningCoe ⊔ c.toSubgraph.spanningCoe ∧
      ∀ v, v ∈ p.support ∨ v ∈ c.support) ∨
    (∃ (c : G.Walk a a) (d : G.Walk b b) (p : G.Walk a b),
      c.IsCycle ∧ d.IsCycle ∧ p.IsPath ∧
      (∀ v, v ∈ c.support → v ∉ d.support) ∧
      (∀ v, v ∈ p.support → v ∈ c.support → v = a) ∧
      (∀ v, v ∈ p.support → v ∈ d.support → v = b) ∧
      G = p.toSubgraph.spanningCoe ⊔ c.toSubgraph.spanningCoe ⊔ d.toSubgraph.spanningCoe ∧
      ∀ v, v ∈ p.support ∨ v ∈ c.support ∨ v ∈ d.support) := by
  classical
  obtain ⟨p, hp⟩ := hconn.exists_isPath a b
  let R := G \ p.toSubgraph.spanningCoe
  have hRG : R ≤ G := sdiff_le
  have hR (v : V) : (R.neighborSet v).ncard =
      (G.neighborSet v).ncard - ((p.toSubgraph.spanningCoe).neighborSet v).ncard :=
    degree_sdiff (walkGraph_le p) v
  have hRa : (R.neighborSet a).ncard = 2 := by
    rw [hR, ha, path_degree_start hp hab]
  have hRb : (R.neighborSet b).ncard = 2 := by
    rw [hR, hb, path_degree_end hp hab]
  have hRinternal (v : V) (hvp : v ∈ p.support) (hva : v ≠ a) (hvb : v ≠ b) :
      (R.neighborSet v).ncard = 0 := by
    rw [hR, hrest v hva hvb, path_degree_internal hp hvp hva hvb]
  have hRdeg (v : V) : (R.neighborSet v).ncard = 0 ∨ (R.neighborSet v).ncard = 2 := by
    by_cases hva : v = a
    · subst v; exact Or.inr hRa
    by_cases hvb : v = b
    · subst v; exact Or.inr hRb
    by_cases hvp : v ∈ p.support
    · exact Or.inl (hRinternal v hvp hva hvb)
    · right
      rw [hR, hrest v hva hvb, walkGraph_degree_zero p hvp]
  have hRle (v : V) : (R.neighborSet v).ncard ≤ 2 := by
    rcases hRdeg v with h | h <;> omega
  obtain ⟨cR, hcR⟩ := exists_cycle_at_of_zero_or_two hRdeg a hRa
  let c := cR.mapLe hRG
  have hc : c.IsCycle := hcR.mapLe hRG
  have hc_le : c.toSubgraph.spanningCoe ≤ R := by rw [walkGraph_mapLe]; exact walkGraph_le cR
  have hpc : Disjoint (p.toSubgraph.spanningCoe) (c.toSubgraph.spanningCoe) := disjoint_of_le_sdiff hc_le
  have hinter {u : V} (q : G.Walk u u) (hq : q.IsCycle) (hql : q.toSubgraph.spanningCoe ≤ R)
      (v : V) (hvp : v ∈ p.support) (hvq : v ∈ q.support) : v = a ∨ v = b := by
    by_contra hn
    have hva : v ≠ a := fun h => hn (Or.inl h)
    have hvb : v ≠ b := fun h => hn (Or.inr h)
    have hle := degree_mono hql v
    rw [cycle_degree hq hvq, hRinternal v hvp hva hvb] at hle
    omega
  by_cases hbc : b ∈ c.support
  · left
    have hcover : G = p.toSubgraph.spanningCoe ⊔ c.toSubgraph.spanningCoe := by
      apply eq_of_saturated hconn (sup_le (walkGraph_le p) (walkGraph_le c)) a
      · rw [degree_sup hpc, path_degree_start hp hab, cycle_degree hc c.start_mem_support]
        omega
      · intro v hpos
        by_cases hva : v = a
        · subst v
          rw [ha, degree_sup hpc, path_degree_start hp hab, cycle_degree hc c.start_mem_support]
        by_cases hvb : v = b
        · subst v
          rw [hb, degree_sup hpc, path_degree_end hp hab, cycle_degree hc hbc]
        rw [hrest v hva hvb]
        exact two_le_degree_sup_of_pos hpc
          (two_le_walk_degree_of_pos p (Walk.not_nil_of_ne hab)
            (fun hv => path_degree_internal hp hv hva hvb))
          (two_le_walk_degree_of_pos c hc.not_nil (cycle_degree hc)) hpos
    refine ⟨c, p, hc, hbc, hp, hinter c hc hc_le, hpc, hcover,
      fun v => vertices_of_cover_two p c hcover ?_⟩
    by_cases hva : v = a
    · subst v; rw [ha]; omega
    by_cases hvb : v = b
    · subst v; rw [hb]; omega
    · rw [hrest v hva hvb]; omega
  · right
    obtain ⟨dR, hdR⟩ := exists_cycle_at_of_zero_or_two hRdeg b hRb
    let d := dR.mapLe hRG
    have hd : d.IsCycle := hdR.mapLe hRG
    have hd_le : d.toSubgraph.spanningCoe ≤ R := by rw [walkGraph_mapLe]; exact walkGraph_le dR
    have hpd : Disjoint (p.toSubgraph.spanningCoe) (d.toSubgraph.spanningCoe) := disjoint_of_le_sdiff hd_le
    have hcd (v : V) (hvc : v ∈ c.support) (hvd : v ∈ d.support) : False := by
      have hvcR : v ∈ cR.support := by simpa only [c, Walk.support_mapLe_eq_support] using hvc
      have hvdR : v ∈ dR.support := by simpa only [d, Walk.support_mapLe_eq_support] using hvd
      have habR : R.Reachable a b :=
        (cR.takeUntil v hvcR).reachable.trans (dR.takeUntil v hvdR).reachable.symm
      have hbcR := cycle_contains_reachable hcR (fun v _ => hRle v) habR
      exact hbc (by simpa only [c, Walk.support_mapLe_eq_support] using hbcR)
    have hcdE : Disjoint (c.toSubgraph.spanningCoe) (d.toSubgraph.spanningCoe) := by
      apply disjoint_neighborSet.mp
      intro v
      apply Set.disjoint_left.mpr
      intro w hcw hdw
      exact hcd v (c.mem_verts_toSubgraph.mp (c.toSubgraph.edge_vert hcw))
        (d.mem_verts_toSubgraph.mp (d.toSubgraph.edge_vert hdw))
    have hpcd : Disjoint (p.toSubgraph.spanningCoe ⊔ c.toSubgraph.spanningCoe) (d.toSubgraph.spanningCoe) :=
      disjoint_sup_left.mpr ⟨hpd, hcdE⟩
    have hleft (v : V) (hvp : v ∈ p.support) (hvc : v ∈ c.support) : v = a := by
      rcases hinter c hc hc_le v hvp hvc with h | h
      · exact h
      · exact False.elim (hbc (h ▸ hvc))
    have hright (v : V) (hvp : v ∈ p.support) (hvd : v ∈ d.support) : v = b := by
      rcases hinter d hd hd_le v hvp hvd with h | h
      · exact False.elim (hcd a c.start_mem_support (h ▸ hvd))
      · exact h
    have hcover : G = p.toSubgraph.spanningCoe ⊔ c.toSubgraph.spanningCoe ⊔ d.toSubgraph.spanningCoe := by
      apply eq_of_saturated hconn
        (sup_le (sup_le (walkGraph_le p) (walkGraph_le c)) (walkGraph_le d)) a
      · rw [degree_sup hpcd, degree_sup hpc, path_degree_start hp hab,
          cycle_degree hc c.start_mem_support]
        omega
      · intro v hpos
        by_cases hva : v = a
        · subst v
          rw [ha, degree_sup hpcd, degree_sup hpc, path_degree_start hp hab,
            cycle_degree hc c.start_mem_support]
          omega
        by_cases hvb : v = b
        · subst v
          rw [hb, degree_sup hpcd, degree_sup hpc, path_degree_end hp hab,
            cycle_degree hd d.start_mem_support]
          omega
        rw [hrest v hva hvb]
        exact two_le_degree_sup_of_pos hpcd
          (two_le_degree_sup_of_pos hpc
            (two_le_walk_degree_of_pos p (Walk.not_nil_of_ne hab)
              (fun hv => path_degree_internal hp hv hva hvb))
            (two_le_walk_degree_of_pos c hc.not_nil (cycle_degree hc)))
          (two_le_walk_degree_of_pos d hd.not_nil (cycle_degree hd)) hpos
    refine ⟨c, d, p, hc, hd, hp, hcd, hleft, hright, hcover,
      fun v => vertices_of_cover_three p c d hcover ?_⟩
    by_cases hva : v = a
    · subst v; rw [ha]; omega
    by_cases hvb : v = b
    · subst v; rw [hb]; omega
    · rw [hrest v hva hvb]; omega

end

/-- No spanning theta: a cycle and a third path meeting it only at distinct ends. -/
def H1 : Prop :=
  ∀ (V : Type) [Finite V] (G : SimpleGraph V), IsThrackle G →
    ∀ a b : V, a ≠ b → ¬ (∃ (c : G.Walk a a) (p : G.Walk a b),
      c.IsCycle ∧ b ∈ c.support ∧ p.IsPath ∧
      (∀ v, v ∈ p.support → v ∈ c.support → v = a ∨ v = b) ∧
      Disjoint p.toSubgraph.spanningCoe c.toSubgraph.spanningCoe ∧
      G = p.toSubgraph.spanningCoe ⊔ c.toSubgraph.spanningCoe ∧
      ∀ v, v ∈ p.support ∨ v ∈ c.support)

/-- No spanning dumbbell: two vertex-disjoint cycles joined by a path. -/
def H2 : Prop :=
  ∀ (V : Type) [Finite V] (G : SimpleGraph V), IsThrackle G →
    ∀ a b : V, a ≠ b → ¬ (∃ (c : G.Walk a a) (d : G.Walk b b) (p : G.Walk a b),
      c.IsCycle ∧ d.IsCycle ∧ p.IsPath ∧
      (∀ v, v ∈ c.support → v ∉ d.support) ∧
      (∀ v, v ∈ p.support → v ∈ c.support → v = a) ∧
      (∀ v, v ∈ p.support → v ∈ d.support → v = b) ∧
      G = p.toSubgraph.spanningCoe ⊔ c.toSubgraph.spanningCoe ⊔ d.toSubgraph.spanningCoe ∧
      ∀ v, v ∈ p.support ∨ v ∈ c.support ∨ v ∈ d.support)

theorem main : H1 → H2 → OMA.R_wp_conway_s_thrackle_conjecture_that_thrackles_cannot_have_more_edges_than_vertices_R1_H2_R1.H2 := by
  intro noTheta noDumbbell V _ G drawing connected _ _ profile
  obtain ⟨a, b, different, da, db, rest⟩ := profile
  rcases theta_or_dumbbell_of_degree_three connected a b different da db rest with ht | hd
  · exact noTheta V G drawing a b different ht
  · exact noDumbbell V G drawing a b different hd

end OMA.R_wp_conway_s_thrackle_conjecture_that_thrackles_cannot_have_more_edges_than_vertices_R1_H2_R1_H2_R1
