-- Credit: @GusEllerm
import OMAReductions.R_random_cluster_connectivity_positive_correlation_R3

namespace OMA.P_random_cluster_connectivity_positive_correlation_R3_H1

open OMA.S_random_cluster_connectivity_positive_correlation
open Finset

/-! ## General graph and combinatorial helpers -/

/-- Sum of `t^|B|` over all subsets of a finite set equals `(1 + t)^|T|`. -/
private lemma sum_pow_card_powerset {α : Type*} [DecidableEq α] (T : Finset α) (t : ℝ) :
    ∑ B ∈ T.powerset, t ^ B.card = (1 + t) ^ T.card := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.card_insert_of_notMem ha, pow_succ, mul_add, mul_one, ih]
      rw [Finset.sum_image]
      · have h2 : ∑ x ∈ s.powerset, t ^ (insert a x).card = (∑ x ∈ s.powerset, t ^ x.card) * t := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x hx => ?_
          have hax : a ∉ x := fun h => ha (Finset.mem_powerset.mp hx h)
          rw [Finset.card_insert_of_notMem hax, pow_succ]
        rw [h2, ih]
      · intro x hx y hy hxy
        have hax : a ∉ x := fun h => ha (Finset.mem_powerset.mp hx h)
        have hay : a ∉ y := fun h => ha (Finset.mem_powerset.mp hy h)
        have := congrArg (fun u => u.erase a) hxy
        simpa [Finset.erase_insert hax, Finset.erase_insert hay] using this
    · rw [Finset.disjoint_left]
      intro B hB hB'
      rcases Finset.mem_image.mp hB' with ⟨C, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hB (Finset.mem_insert_self a C))

/-- Every vertex on a cycle has two distinct neighbors along edges of the cycle. -/
private lemma exists_two_neighbors_of_isCycle {V : Type*} {G : SimpleGraph V}
    {v u : V} {c : G.Walk v v} (hc : c.IsCycle) (hu : u ∈ c.support) :
    ∃ w₁ w₂ : V, w₁ ≠ w₂ ∧ G.Adj u w₁ ∧ G.Adj u w₂ ∧
      s(u, w₁) ∈ c.edges ∧ s(u, w₂) ∈ c.edges ∧ w₁ ∈ c.support ∧ w₂ ∈ c.support := by
  classical
  let c' := c.rotate u hu
  have hc' : c'.IsCycle := hc.rotate hu
  have hlen : 3 ≤ c'.length := hc'.three_le_length
  have hnodup : c'.edges.Nodup := hc'.edges_nodup
  have hrot_e : c'.edges ~r c.edges := c.rotate_edges u hu
  have hrot_s : ∀ z, z ∈ c'.support ↔ z ∈ c.support := fun z => c.mem_support_rotate_iff u hu
  cases hc'_eq : c' with
  | nil => rw [hc'_eq] at hlen; simp at hlen
  | @cons _ w₁ _ h1 q =>
    have hq_ne : ¬ q.Nil := by
      intro hqn
      have : q.length = 0 := SimpleGraph.Walk.Nil.length_eq_zero hqn
      rw [hc'_eq, SimpleGraph.Walk.length_cons, this] at hlen
      omega
    have hrev : q.reverse.length ≥ 1 := by
      rw [SimpleGraph.Walk.length_reverse]
      rw [hc'_eq, SimpleGraph.Walk.length_cons] at hlen
      omega
    cases hrev_eq : q.reverse with
    | nil => rw [hrev_eq] at hrev; simp at hrev
    | @cons _ w₂ _ h2 r =>
      have he1 : s(u, w₁) ∈ c'.edges := by
        rw [hc'_eq, SimpleGraph.Walk.edges_cons]
        exact List.mem_cons_self
      have he2_q : s(u, w₂) ∈ q.edges := by
        have hmem : s(u, w₂) ∈ q.reverse.edges := by
          rw [hrev_eq, SimpleGraph.Walk.edges_cons]
          exact List.mem_cons_self
        rwa [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at hmem
      have he2 : s(u, w₂) ∈ c'.edges := by
        rw [hc'_eq, SimpleGraph.Walk.edges_cons]
        exact List.mem_cons_of_mem _ he2_q
      have hne_e : s(u, w₁) ≠ s(u, w₂) := by
        rw [hc'_eq, SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnodup
        intro heq
        exact hnodup.1 (heq ▸ he2_q)
      have hne_w : w₁ ≠ w₂ := fun h => hne_e (by rw [h])
      have hw1_s : w₁ ∈ c'.support := by
        rw [hc'_eq, SimpleGraph.Walk.support_cons]
        exact List.mem_cons_of_mem _ q.start_mem_support
      have hw2_s : w₂ ∈ c'.support := by
        have hm : w₂ ∈ q.reverse.support := by
          rw [hrev_eq, SimpleGraph.Walk.support_cons]
          exact List.mem_cons_of_mem _ r.start_mem_support
        rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hm
        rw [hc'_eq, SimpleGraph.Walk.support_cons]
        exact List.mem_cons_of_mem _ hm
      exact ⟨w₁, w₂, hne_w, h1, h2, hrot_e.mem_iff.mp he1, hrot_e.mem_iff.mp he2,
        (hrot_s w₁).mp hw1_s, (hrot_s w₂).mp hw2_s⟩

/-- Adding a bridge edge (whose endpoints are in distinct components) decreases `componentCount` by 1. -/
private lemma componentCount_insert_bridge {V : Type*} [Fintype V] [DecidableEq V]
    (H : Finset (Sym2 V)) {x y : V}
    (hnot : ¬ (spanningGraph H).Reachable x y) :
    componentCount (insert s(x, y) H) + 1 = componentCount H := by
  classical
  have hxy : x ≠ y := fun h => hnot (h ▸ SimpleGraph.Reachable.refl x)
  have hle : spanningGraph H ≤ spanningGraph (insert s(x, y) H) :=
    SimpleGraph.fromEdgeSet_mono (fun _ he => Finset.mem_insert_of_mem he)
  let q : (spanningGraph H).ConnectedComponent → (spanningGraph (insert s(x, y) H)).ConnectedComponent :=
    SimpleGraph.ConnectedComponent.map (SimpleGraph.Hom.ofLE hle)
  have hsurj : Function.Surjective q :=
    SimpleGraph.ConnectedComponent.surjective_map_ofLE hle
  -- Exact reachability characterization in `insert s(x, y) H`
  have hreach_iff : ∀ a b : V,
      (spanningGraph (insert s(x, y) H)).Reachable a b ↔
        (spanningGraph H).Reachable a b ∨
        ((spanningGraph H).Reachable a x ∧ (spanningGraph H).Reachable y b) ∨
        ((spanningGraph H).Reachable a y ∧ (spanningGraph H).Reachable x b) := by
    intro a b
    constructor
    · rintro ⟨w⟩
      induction w with
      | nil => exact Or.inl (SimpleGraph.Reachable.refl _)
      | @cons u v w hadj _ ih =>
        rw [spanningGraph, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe, Finset.mem_insert] at hadj
        rcases hadj.1 with h_eq | h_mem
        · rw [Sym2.eq_iff] at h_eq
          rcases h_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rcases ih with h | ⟨_, h2⟩ | ⟨_, h2⟩
            · exact Or.inr (Or.inl ⟨SimpleGraph.Reachable.refl _, h⟩)
            · exact Or.inr (Or.inl ⟨SimpleGraph.Reachable.refl _, h2⟩)
            · exact Or.inl h2
          · rcases ih with h | ⟨_, h2⟩ | ⟨_, h2⟩
            · exact Or.inr (Or.inr ⟨SimpleGraph.Reachable.refl _, h⟩)
            · exact Or.inl h2
            · exact Or.inr (Or.inr ⟨SimpleGraph.Reachable.refl _, h2⟩)
        · have huv : (spanningGraph H).Reachable u v :=
            SimpleGraph.Adj.reachable ((SimpleGraph.fromEdgeSet_adj ..).mpr ⟨h_mem, hadj.2⟩)
          rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl (huv.trans h)
          · exact Or.inr (Or.inl ⟨huv.trans h1, h2⟩)
          · exact Or.inr (Or.inr ⟨huv.trans h1, h2⟩)
    · have hxy_ins : (spanningGraph (insert s(x, y) H)).Reachable x y :=
        SimpleGraph.Adj.reachable
          ((SimpleGraph.fromEdgeSet_adj ..).mpr ⟨Finset.mem_insert_self _ _, hxy⟩)
      rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact h.mono hle
      · exact (h1.mono hle).trans (hxy_ins.trans (h2.mono hle))
      · exact (h1.mono hle).trans (hxy_ins.symm.trans (h2.mono hle))
  let cx := (spanningGraph H).connectedComponentMk x
  let cy := (spanningGraph H).connectedComponentMk y
  have hcxy : cx ≠ cy := fun h => hnot (SimpleGraph.ConnectedComponent.exact h)
  have hqxy : q cx = q cy := by
    change (spanningGraph (insert s(x, y) H)).connectedComponentMk x =
           (spanningGraph (insert s(x, y) H)).connectedComponentMk y
    exact SimpleGraph.ConnectedComponent.eq.mpr
      ((hreach_iff x y).mpr (Or.inr (Or.inl ⟨SimpleGraph.Reachable.refl _, SimpleGraph.Reachable.refl _⟩)))
  let : Fintype (spanningGraph H).ConnectedComponent := Fintype.ofFinite _
  let : Fintype (spanningGraph (insert s(x, y) H)).ConnectedComponent := Fintype.ofFinite _
  let S_ne : Finset (spanningGraph H).ConnectedComponent := Finset.univ.erase cy
  have hbij : Finset.image q S_ne = Finset.univ := by
    ext c
    simp only [Finset.mem_image, Finset.mem_univ, iff_true]
    obtain ⟨d, rfl⟩ := hsurj c
    by_cases hdy : d = cy
    · exact ⟨cx, Finset.mem_erase.mpr ⟨hcxy, Finset.mem_univ _⟩, hdy ▸ hqxy⟩
    · exact ⟨d, Finset.mem_erase.mpr ⟨hdy, Finset.mem_univ _⟩, rfl⟩
  have hinj : Set.InjOn q (S_ne : Set (spanningGraph H).ConnectedComponent) := by
    intro c1 hc1 c2 hc2 hqeq
    have hc1' : c1 ≠ cy := (Finset.mem_erase.mp hc1).1
    have hc2' : c2 ≠ cy := (Finset.mem_erase.mp hc2).1
    induction c1 using SimpleGraph.ConnectedComponent.ind with | h a =>
    induction c2 using SimpleGraph.ConnectedComponent.ind with | h b =>
    have h_ab : (spanningGraph (insert s(x, y) H)).Reachable a b :=
      SimpleGraph.ConnectedComponent.exact hqeq
    rcases (hreach_iff a b).mp h_ab with h | ⟨_, h2⟩ | ⟨h1, _⟩
    · exact SimpleGraph.ConnectedComponent.eq.mpr h
    · exact absurd (SimpleGraph.ConnectedComponent.eq.mpr h2.symm) hc2'
    · exact absurd (SimpleGraph.ConnectedComponent.eq.mpr h1) hc1'
  unfold componentCount
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have hcard1 : Fintype.card (spanningGraph (insert s(x, y) H)).ConnectedComponent = S_ne.card := by
    rw [← Finset.card_univ, ← hbij, Finset.card_image_of_injOn hinj]
  have hcard2 : S_ne.card + 1 = Fintype.card (spanningGraph H).ConnectedComponent := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ cy), Finset.card_univ]
    have hpos : 0 < Fintype.card (spanningGraph H).ConnectedComponent :=
      Fintype.card_pos_iff.mpr ⟨cx⟩
    omega
  omega

/-! ## Subdivision construction for fixed `(n, G, g, L)` -/

section Build

variable (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (g : ℕ) (L : Sym2 (Fin n) → ℕ)

/-- Canonical endpoints of an edge of `G`. -/
private noncomputable def ep0 (e : {e : Sym2 (Fin n) // e ∈ G.edgeFinset}) : Fin n :=
  e.1.out.1

private noncomputable def ep1 (e : {e : Sym2 (Fin n) // e ∈ G.edgeFinset}) : Fin n :=
  e.1.out.2

private lemma ep_mk (e : {e : Sym2 (Fin n) // e ∈ G.edgeFinset}) :
    s(ep0 n G e, ep1 n G e) = e.1 := by
  exact Quot.out_eq e.1

private lemma ep_adj (e : {e : Sym2 (Fin n) // e ∈ G.edgeFinset}) :
    G.Adj (ep0 n G e) (ep1 n G e) := by
  have hm : s(ep0 n G e, ep1 n G e) ∈ G.edgeSet := by
    rw [ep_mk]
    exact SimpleGraph.mem_edgeFinset.mp e.2
  exact hm

private lemma ep_ne (e : {e : Sym2 (Fin n) // e ∈ G.edgeFinset}) :
    ep0 n G e ≠ ep1 n G e :=
  (ep_adj n G e).ne

/-- Vertices of the subdivided graph `W₀`: a length-`2n` path per vertex of `G`,
plus `L e - 1` internal vertices per edge `e` of `G`. -/
private inductive Vtx where
  | tree (u : Fin n) (j : Fin (2 * n + 1))
  | mid (e : {e : Sym2 (Fin n) // e ∈ G.edgeFinset}) (k : Fin (L e.1 - 1))

private noncomputable def vtxEquiv :
    Vtx n G L ≃ (Fin n × Fin (2 * n + 1)) ⊕
      Σ e : {e : Sym2 (Fin n) // e ∈ G.edgeFinset}, Fin (L e.1 - 1) where
  toFun
    | .tree u j => Sum.inl (u, j)
    | .mid e k => Sum.inr ⟨e, k⟩
  invFun
    | Sum.inl (u, j) => .tree u j
    | Sum.inr ⟨e, k⟩ => .mid e k
  left_inv := by rintro (⟨u, j⟩ | ⟨e, k⟩) <;> rfl
  right_inv := by rintro (⟨u, j⟩ | ⟨e, k⟩) <;> rfl

private noncomputable instance instFintypeVtx : Fintype (Vtx n G L) := by
  classical
  exact Fintype.ofEquiv _ (vtxEquiv n G L).symm

private noncomputable instance instDecidableEqVtx : DecidableEq (Vtx n G L) := by
  classical
  exact Classical.decEq _

private lemma card_vtx :
    Fintype.card (Vtx n G L) =
      n * (2 * n + 1) + ∑ e ∈ G.edgeFinset, (L e - 1) := by
  classical
  rw [Fintype.card_congr (vtxEquiv n G L), Fintype.card_sum, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Finset.sum_coe_sort G.edgeFinset (fun e => L e - 1)]

/-- Root embedding `u ↦ tree u 0`. -/
private def rootEmb : Fin n ↪ Vtx n G L where
  toFun u := .tree u ⟨0, by omega⟩
  inj' := by
    intro u v h
    cases h
    rfl

/-- Tree edge `(u, j) — (u, j + 1)` inside the path for vertex `u`. -/
private def treeEdge (u : Fin n) (j : Fin (2 * n)) : Sym2 (Vtx n G L) :=
  s(.tree u ⟨j.1, by omega⟩, .tree u ⟨j.1 + 1, by omega⟩)

private lemma treeEdge_not_isDiag (u : Fin n) (j : Fin (2 * n)) :
    ¬ (treeEdge n G L u j).IsDiag := by
  simp only [treeEdge, Sym2.mk_isDiag_iff]
  intro h
  have := congrArg (fun x => match x with | .tree _ i => i.1 | .mid _ _ => 0) h
  dsimp at this
  omega

private lemma treeEdge_inj :
    Function.Injective (fun p : Fin n × Fin (2 * n) => treeEdge n G L p.1 p.2) := by
  rintro ⟨u1, j1⟩ ⟨u2, j2⟩ h
  simp only [treeEdge, Sym2.eq_iff] at h
  rcases h with ⟨h1, _⟩ | ⟨h1, h2⟩
  · injection h1 with hu hj
    subst hu
    have hj' : j1 = j2 := Fin.ext (by simpa using congrArg Fin.val hj)
    subst hj'
    rfl
  · injection h1 with _ hj1
    injection h2 with _ hj2
    have h1v := congrArg Fin.val hj1
    have h2v := congrArg Fin.val hj2
    dsimp at h1v h2v
    omega

/-- The `k`-th vertex (`0 ≤ k ≤ L e`) along the subdivided path for edge `e`. -/
private noncomputable def pathVtx (e : {e : Sym2 (Fin n) // e ∈ G.edgeFinset})
    (k : Fin (L e.1 + 1)) : Vtx n G L :=
  if h0 : k.1 = 0 then
    .tree (ep0 n G e) ⟨2 * (ep1 n G e).1, by omega⟩
  else if hL' : k.1 = L e.1 then
    .tree (ep1 n G e) ⟨2 * (ep0 n G e).1, by omega⟩
  else
    .mid e ⟨k.1 - 1, by omega⟩

private lemma pathVtx_zero (e : {e : Sym2 (Fin n) // e ∈ G.edgeFinset}) :
    pathVtx n G L e ⟨0, by omega⟩ = .tree (ep0 n G e) ⟨2 * (ep1 n G e).1, by omega⟩ := by
  simp [pathVtx]

private lemma pathVtx_last (e : {e : Sym2 (Fin n) // e ∈ G.edgeFinset}) (hL2 : 2 ≤ L e.1) :
    pathVtx n G L e ⟨L e.1, by omega⟩ = .tree (ep1 n G e) ⟨2 * (ep0 n G e).1, by omega⟩ := by
  have hne : L e.1 ≠ 0 := by omega
  simp [pathVtx, hne]

private lemma pathVtx_mid (e : {e : Sym2 (Fin n) // e ∈ G.edgeFinset})
    (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k < L e.1) :
    pathVtx n G L e ⟨k, by omega⟩ = .mid e ⟨k - 1, by omega⟩ := by
  have h0 : k ≠ 0 := by omega
  have hL' : k ≠ L e.1 := by omega
  simp [pathVtx, h0, hL']

private lemma pathVtx_inj (e : {e : Sym2 (Fin n) // e ∈ G.edgeFinset}) :
    Function.Injective (pathVtx n G L e) := by
  intro a b hab
  unfold pathVtx at hab
  split_ifs at hab <;> first
    | exact Fin.ext (by omega)
    | cases hab
    | (injection hab with hu _; exact absurd hu (ep_ne n G e))
    | (injection hab with hu _; exact absurd hu.symm (ep_ne n G e))
    | (injection hab with _ hk; have hkv := congrArg Fin.val hk; dsimp at hkv; exact Fin.ext (by omega))

/-- The `k`-th edge (`0 ≤ k < L e`) along the subdivided path for edge `e`. -/
private noncomputable def pathEdge (e : {e : Sym2 (Fin n) // e ∈ G.edgeFinset})
    (k : Fin (L e.1)) : Sym2 (Vtx n G L) :=
  s(pathVtx n G L e ⟨k.1, by omega⟩, pathVtx n G L e ⟨k.1 + 1, by omega⟩)

private lemma pathEdge_not_isDiag (e : {e : Sym2 (Fin n) // e ∈ G.edgeFinset})
    (k : Fin (L e.1)) : ¬ (pathEdge n G L e k).IsDiag := by
  simp only [pathEdge, Sym2.mk_isDiag_iff]
  intro h
  have := pathVtx_inj n G L e h
  have hv := congrArg Fin.val this
  dsimp at hv
  omega

private lemma pathEdge_has_mid (e : {e : Sym2 (Fin n) // e ∈ G.edgeFinset})
    (hL2 : 2 ≤ L e.1) (k : Fin (L e.1)) :
    ∃ i : Fin (L e.1 - 1), Vtx.mid e i ∈ pathEdge n G L e k := by
  by_cases hk0 : k.1 = 0
  · refine ⟨⟨0, by omega⟩, ?_⟩
    rw [pathEdge, Sym2.mem_iff]
    right
    have := pathVtx_mid n G L e (k.1 + 1) (by omega) (by omega)
    simpa [hk0] using this.symm
  · refine ⟨⟨k.1 - 1, by omega⟩, ?_⟩
    rw [pathEdge, Sym2.mem_iff]
    left
    have := pathVtx_mid n G L e k.1 (by omega) k.2
    exact this.symm

private lemma pathEdge_inj (e : {e : Sym2 (Fin n) // e ∈ G.edgeFinset}) :
    Function.Injective (pathEdge n G L e) := by
  intro a b hab
  simp only [pathEdge, Sym2.eq_iff] at hab
  rcases hab with ⟨h1, _⟩ | ⟨h1, h2⟩
  · have := congrArg Fin.val (pathVtx_inj n G L e h1)
    exact Fin.ext this
  · have h1v := congrArg Fin.val (pathVtx_inj n G L e h1)
    have h2v := congrArg Fin.val (pathVtx_inj n G L e h2)
    dsimp at h1v h2v
    omega

private lemma pathEdge_ne_treeEdge (e : {e : Sym2 (Fin n) // e ∈ G.edgeFinset})
    (hL2 : 2 ≤ L e.1) (k : Fin (L e.1)) (u : Fin n) (j : Fin (2 * n)) :
    pathEdge n G L e k ≠ treeEdge n G L u j := by
  intro heq
  obtain ⟨i, hi⟩ := pathEdge_has_mid n G L e hL2 k
  rw [heq, treeEdge, Sym2.mem_iff] at hi
  rcases hi with h | h <;> cases h

private lemma pathEdge_ne_of_ne {e1 e2 : {e : Sym2 (Fin n) // e ∈ G.edgeFinset}}
    (hne : e1 ≠ e2) (hL1 : 2 ≤ L e1.1) (k1 : Fin (L e1.1)) (k2 : Fin (L e2.1)) :
    pathEdge n G L e1 k1 ≠ pathEdge n G L e2 k2 := by
  intro heq
  obtain ⟨i, hi⟩ := pathEdge_has_mid n G L e1 hL1 k1
  rw [heq, pathEdge, Sym2.mem_iff] at hi
  rcases hi with h | h <;> (unfold pathVtx at h; split_ifs at h; all_goals (try cases h); exact hne rfl)

/-- Finsets of tree edges `S₀`, path edges `pathEdges e`, and all edges `allEdges`. -/
private noncomputable def S₀ : Finset (Sym2 (Vtx n G L)) := by
  classical
  exact Finset.univ.image (fun p : Fin n × Fin (2 * n) => treeEdge n G L p.1 p.2)

private noncomputable def pathEdges (e : {e : Sym2 (Fin n) // e ∈ G.edgeFinset}) :
    Finset (Sym2 (Vtx n G L)) := by
  classical
  exact Finset.univ.image (pathEdge n G L e)

private noncomputable def allEdges : Finset (Sym2 (Vtx n G L)) := by
  classical
  exact S₀ n G L ∪ Finset.univ.biUnion (pathEdges n G L)

private noncomputable def W₀ : SimpleGraph (Vtx n G L) :=
  SimpleGraph.fromEdgeSet (allEdges n G L : Set (Sym2 (Vtx n G L)))

private noncomputable instance instDecidableRelW₀ : DecidableRel (W₀ n G L).Adj := by
  classical
  exact Classical.decRel _

private lemma card_S₀ : (S₀ n G L).card = 2 * n * n := by
  classical
  unfold S₀
  rw [Finset.card_image_of_injective _ (treeEdge_inj n G L), Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  ring

private lemma card_pathEdges (e : {e : Sym2 (Fin n) // e ∈ G.edgeFinset}) :
    (pathEdges n G L e).card = L e.1 := by
  classical
  unfold pathEdges
  rw [Finset.card_image_of_injective _ (pathEdge_inj n G L e), Finset.card_univ, Fintype.card_fin]

private lemma edgeFinset_W₀ : (W₀ n G L).edgeFinset = allEdges n G L := by
  classical
  ext f
  rw [SimpleGraph.mem_edgeFinset, W₀, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff,
      Finset.mem_coe]
  constructor
  · exact fun h => h.1
  · intro hf
    refine ⟨hf, ?_⟩
    change ¬ f.IsDiag
    unfold allEdges at hf
    rcases Finset.mem_union.mp hf with hS | hP
    · unfold S₀ at hS
      rcases Finset.mem_image.mp hS with ⟨⟨u, j⟩, _, rfl⟩
      exact treeEdge_not_isDiag n G L u j
    · rcases Finset.mem_biUnion.mp hP with ⟨e, _, he⟩
      unfold pathEdges at he
      rcases Finset.mem_image.mp he with ⟨k, _, rfl⟩
      exact pathEdge_not_isDiag n G L e k

private lemma disjoint_S₀_pathEdges (hL : ∀ e, Even (L e) ∧ g + 2 ≤ L e)
    (e : {e : Sym2 (Fin n) // e ∈ G.edgeFinset}) :
    Disjoint (S₀ n G L) (pathEdges n G L e) := by
  classical
  rw [Finset.disjoint_left]
  intro f hS hP
  rcases Finset.mem_image.mp hS with ⟨⟨u, j⟩, _, rfl⟩
  rcases Finset.mem_image.mp hP with ⟨k, _, hk⟩
  exact pathEdge_ne_treeEdge n G L e (by have := (hL e.1).2; omega) k u j hk

private lemma pairwiseDisjoint_pathEdges (hL : ∀ e, Even (L e) ∧ g + 2 ≤ L e) :
    Set.PairwiseDisjoint (Finset.univ : Finset {e : Sym2 (Fin n) // e ∈ G.edgeFinset})
      (pathEdges n G L) := by
  classical
  intro e1 _ e2 _ hne
  dsimp [Function.onFun]
  rw [Finset.disjoint_left]
  intro f h1 h2
  rcases Finset.mem_image.mp h1 with ⟨k1, _, rfl⟩
  rcases Finset.mem_image.mp h2 with ⟨k2, _, hk⟩
  exact pathEdge_ne_of_ne n G L hne (by have := (hL e1.1).2; omega) k1 k2 hk.symm

/-! ## Property 1: Bipartiteness -/

private def color : Vtx n G L → Bool
  | .tree _ j => decide (j.1 % 2 = 1)
  | .mid _ k => decide ((k.1 + 1) % 2 = 1)

private lemma color_pathVtx (hL : ∀ e, Even (L e) ∧ g + 2 ≤ L e)
    (e : {e : Sym2 (Fin n) // e ∈ G.edgeFinset})
    (k : Fin (L e.1 + 1)) :
    color n G L (pathVtx n G L e k) = decide (k.1 % 2 = 1) := by
  unfold pathVtx
  split_ifs with h0 hL'
  · simp [color, h0]
  · simp only [color, hL']
    have hev : Even (L e.1) := (hL e.1).1
    obtain ⟨t, ht⟩ := hev
    have hm1 : 2 * (ep0 n G e).1 % 2 = 0 := by omega
    have hm2 : L e.1 % 2 = 0 := by omega
    simp [hm1, hm2]
  · simp only [color]
    have hpos : 1 ≤ k.1 := by omega
    rw [Nat.sub_add_cancel hpos]

private lemma W₀_bipartite (hL : ∀ e, Even (L e) ∧ g + 2 ≤ L e) :
    ∃ b : Vtx n G L → Bool, ∀ x y, (W₀ n G L).Adj x y → b x ≠ b y := by
  classical
  refine ⟨color n G L, fun x y hadj => ?_⟩
  have hmem : s(x, y) ∈ allEdges n G L := by
    rw [← edgeFinset_W₀ n G L]
    exact SimpleGraph.mem_edgeFinset.mpr hadj
  unfold allEdges at hmem
  rcases Finset.mem_union.mp hmem with hS | hP
  · rcases Finset.mem_image.mp hS with ⟨⟨u, j⟩, _, hxy⟩
    simp only [treeEdge, Sym2.eq_iff] at hxy
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [color]; intro h; have := congrArg (· == true) h; simp at this; omega
    · simp only [color]; intro h; have := congrArg (· == true) h; simp at this; omega
  · rcases Finset.mem_biUnion.mp hP with ⟨e, _, he⟩
    rcases Finset.mem_image.mp he with ⟨k, _, hxy⟩
    simp only [pathEdge, Sym2.eq_iff] at hxy
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [color_pathVtx n G g L hL e, color_pathVtx n G g L hL e]
      intro h; have := congrArg (· == true) h; simp at this; omega
    · rw [color_pathVtx n G g L hL e, color_pathVtx n G g L hL e]
      intro h; have := congrArg (· == true) h; simp at this; omega

/-! ## Property 2: Subcubic (degree ≤ 3) and exact degree-2 characterization for `mid` -/

private lemma mid_adj_iff (hL : ∀ e, Even (L e) ∧ g + 2 ≤ L e)
    (e : {e : Sym2 (Fin n) // e ∈ G.edgeFinset}) (i : Fin (L e.1 - 1))
    (y : Vtx n G L) :
    (W₀ n G L).Adj (.mid e i) y ↔
      y = pathVtx n G L e ⟨i.1, by omega⟩ ∨ y = pathVtx n G L e ⟨i.1 + 2, by omega⟩ := by
  classical
  have hL2 : 2 ≤ L e.1 := by have := (hL e.1).2; omega
  have hmid_eq : Vtx.mid e i = pathVtx n G L e ⟨i.1 + 1, by omega⟩ :=
    (pathVtx_mid n G L e (i.1 + 1) (by omega) (by omega)).symm
  constructor
  · intro hadj
    have hmem : s(Vtx.mid e i, y) ∈ allEdges n G L := by
      rw [← edgeFinset_W₀ n G L]; exact SimpleGraph.mem_edgeFinset.mpr hadj
    unfold allEdges at hmem
    rcases Finset.mem_union.mp hmem with hS | hP
    · rcases Finset.mem_image.mp hS with ⟨⟨u, j⟩, _, heq⟩
      have h1 : Vtx.mid e i ∈ treeEdge n G L u j := by rw [heq]; exact Sym2.mem_mk_left _ _
      rw [treeEdge, Sym2.mem_iff] at h1
      rcases h1 with h | h <;> cases h
    · rcases Finset.mem_biUnion.mp hP with ⟨e', _, he'⟩
      rcases Finset.mem_image.mp he' with ⟨k, _, heq⟩
      have hee' : e' = e := by
        have h1 : Vtx.mid e i ∈ pathEdge n G L e' k := by rw [heq]; exact Sym2.mem_mk_left _ _
        rw [pathEdge, Sym2.mem_iff] at h1
        rcases h1 with h | h <;> (unfold pathVtx at h; split_ifs at h; all_goals (try cases h); rfl)
      subst e'
      simp only [pathEdge, hmid_eq, Sym2.eq_iff] at heq
      rcases heq with ⟨h1, rfl⟩ | ⟨rfl, h1⟩
      · have hk := congrArg Fin.val (pathVtx_inj n G L e h1)
        dsimp at hk
        right; congr 1; exact Fin.ext (by dsimp; omega)
      · have hk := congrArg Fin.val (pathVtx_inj n G L e h1)
        dsimp at hk
        left; congr 1; exact Fin.ext (by dsimp; omega)
  · rintro (rfl | rfl)
    · rw [← (W₀ n G L).mem_edgeSet, ← SimpleGraph.mem_edgeFinset, edgeFinset_W₀]
      apply Finset.mem_union_right
      refine Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ _, ?_⟩
      refine Finset.mem_image.mpr ⟨⟨i.1, by omega⟩, Finset.mem_univ _, ?_⟩
      rw [pathEdge, hmid_eq, Sym2.eq_swap]
    · rw [← (W₀ n G L).mem_edgeSet, ← SimpleGraph.mem_edgeFinset, edgeFinset_W₀]
      apply Finset.mem_union_right
      refine Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ _, ?_⟩
      refine Finset.mem_image.mpr ⟨⟨i.1 + 1, by omega⟩, Finset.mem_univ _, ?_⟩
      rw [pathEdge, hmid_eq]

private lemma W₀_subcubic (hL : ∀ e, Even (L e) ∧ g + 2 ≤ L e) :
    ∀ x : Vtx n G L, Nat.card {y // (W₀ n G L).Adj x y} ≤ 3 := by
  classical
  intro x
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  cases x with
  | mid e i =>
    let T : Finset (Vtx n G L) :=
      {pathVtx n G L e ⟨i.1, by omega⟩, pathVtx n G L e ⟨i.1 + 2, by omega⟩}
    calc
      (Finset.univ.filter fun y => (W₀ n G L).Adj (.mid e i) y).card
          ≤ T.card := by
            apply Finset.card_le_card
            intro y hy
            rw [Finset.mem_filter] at hy
            rcases (mid_adj_iff n G g L hL e i y).mp hy.2 with rfl | rfl <;> simp [T]
      _ ≤ 2 := Finset.card_le_two
      _ ≤ 3 := by omega
  | tree u j =>
    -- Split neighbors into tree neighbors (≤ 2) and path neighbors (≤ 1)!
    let N_tree : Finset (Vtx n G L) :=
      (Finset.univ.filter fun y => s(Vtx.tree u j, y) ∈ S₀ n G L)
    let N_path : Finset (Vtx n G L) :=
      (Finset.univ.filter fun y => ∃ e, s(Vtx.tree u j, y) ∈ pathEdges n G L e)
    have hsub : (Finset.univ.filter fun y => (W₀ n G L).Adj (.tree u j) y) ⊆ N_tree ∪ N_path := by
      intro y hy
      rw [Finset.mem_filter] at hy
      have hmem : s(Vtx.tree u j, y) ∈ allEdges n G L := by
        rw [← edgeFinset_W₀ n G L]; exact SimpleGraph.mem_edgeFinset.mpr hy.2
      unfold allEdges at hmem
      rcases Finset.mem_union.mp hmem with hS | hP
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩)
      · rcases Finset.mem_biUnion.mp hP with ⟨e, _, he⟩
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, he⟩)
    have htree_le : N_tree.card ≤ 2 := by
      let T : Finset (Vtx n G L) :=
        {Vtx.tree u ⟨j.1 - 1, by omega⟩, Vtx.tree u ⟨min (j.1 + 1) (2 * n), by omega⟩}
      calc
        N_tree.card ≤ T.card := by
          apply Finset.card_le_card
          intro y hy
          rw [Finset.mem_filter] at hy
          rcases Finset.mem_image.mp hy.2 with ⟨⟨u', j'⟩, _, heq⟩
          simp only [treeEdge, Sym2.eq_iff] at heq
          rcases heq with ⟨h1, rfl⟩ | ⟨rfl, h1⟩
          · injection h1 with hu hj
            subst hu
            have hj' : j'.1 < 2 * n := j'.2
            have hjv := congrArg Fin.val hj; dsimp at hjv
            have : min (j.1 + 1) (2 * n) = j'.1 + 1 := by omega
            simp only [T, Finset.mem_insert, Finset.mem_singleton]
            right; congr 1; exact Fin.ext this.symm
          · injection h1 with hu hj
            subst hu
            have hjv := congrArg Fin.val hj; dsimp at hjv
            simp only [T, Finset.mem_insert, Finset.mem_singleton]
            left; congr 1; exact Fin.ext (by dsimp; omega)
        _ ≤ 2 := Finset.card_le_two
    have hpath_le : N_path.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro y1 hy1 y2 hy2
      rcases (Finset.mem_filter.mp hy1).2 with ⟨e1, he1⟩
      rcases (Finset.mem_filter.mp hy2).2 with ⟨e2, he2⟩
      rcases Finset.mem_image.mp he1 with ⟨k1, _, hk1⟩
      rcases Finset.mem_image.mp he2 with ⟨k2, _, hk2⟩
      have hL1 : 2 ≤ L e1.1 := by have := (hL e1.1).2; omega
      have hL2 : 2 ≤ L e2.1 := by have := (hL e2.1).2; omega
      have hchar : ∀ (e : {e : Sym2 (Fin n) // e ∈ G.edgeFinset}) (hLe : 2 ≤ L e.1)
          (k : Fin (L e.1)) (y : Vtx n G L),
          pathEdge n G L e k = s(Vtx.tree u j, y) →
          (ep0 n G e = u ∧ j.1 = 2 * (ep1 n G e).1 ∧ k.1 = 0 ∧ y = pathVtx n G L e ⟨1, by omega⟩) ∨
          (ep1 n G e = u ∧ j.1 = 2 * (ep0 n G e).1 ∧ k.1 + 1 = L e.1 ∧ y = pathVtx n G L e ⟨L e.1 - 1, by omega⟩) := by
        intro e hLe k y hpe
        have hklt : k.1 < L e.1 := k.2
        simp only [pathEdge, Sym2.eq_iff] at hpe
        rcases hpe with ⟨h1, rfl⟩ | ⟨rfl, h1⟩
        · by_cases hk0 : k.1 = 0
          · have h1' : pathVtx n G L e ⟨0, by omega⟩ = Vtx.tree u j := by
              rw [show (⟨0, by omega⟩ : Fin (L e.1 + 1)) = ⟨k.1, by omega⟩ from Fin.ext hk0.symm]
              exact h1
            rw [pathVtx_zero] at h1'
            injection h1' with hu hj
            have hjv := congrArg Fin.val hj; dsimp at hjv
            left; exact ⟨hu, hjv.symm, hk0, congrArg (pathVtx n G L e) (Fin.ext (by dsimp; omega))⟩
          · have hm := pathVtx_mid n G L e k.1 (by omega) hklt
            rw [hm] at h1; cases h1
        · by_cases hkL : k.1 + 1 = L e.1
          · have h1' : pathVtx n G L e ⟨L e.1, by omega⟩ = Vtx.tree u j := by
              rw [show (⟨L e.1, by omega⟩ : Fin (L e.1 + 1)) = ⟨k.1 + 1, by omega⟩ from Fin.ext hkL.symm]
              exact h1
            rw [pathVtx_last n G L e hLe] at h1'
            injection h1' with hu hj
            have hjv := congrArg Fin.val hj; dsimp at hjv
            right; exact ⟨hu, hjv.symm, hkL, congrArg (pathVtx n G L e) (Fin.ext (by dsimp; omega))⟩
          · have hm := pathVtx_mid n G L e (k.1 + 1) (by omega) (by omega)
            rw [hm] at h1; cases h1
      rcases hchar e1 hL1 k1 y1 hk1 with ⟨hu1, hj1, _, rfl⟩ | ⟨hu1, hj1, _, rfl⟩ <;>
      rcases hchar e2 hL2 k2 y2 hk2 with ⟨hu2, hj2, _, rfl⟩ | ⟨hu2, hj2, _, rfl⟩
      · have hep1 : ep1 n G e1 = ep1 n G e2 := Fin.ext (by omega)
        have he_eq : e1 = e2 := Subtype.ext (by rw [← ep_mk n G e1, ← ep_mk n G e2, hu1, hu2, hep1])
        subst he_eq; rfl
      · have hep : ep1 n G e1 = ep0 n G e2 := Fin.ext (by omega)
        have he_eq : e1 = e2 := Subtype.ext (by
          rw [← ep_mk n G e1, ← ep_mk n G e2, hu1, hu2, hep, Sym2.eq_swap])
        subst he_eq
        exact absurd (hu1.trans hu2.symm) (ep_ne n G e1)
      · have hep : ep0 n G e1 = ep1 n G e2 := Fin.ext (by omega)
        have he_eq : e1 = e2 := Subtype.ext (by
          rw [← ep_mk n G e1, ← ep_mk n G e2, hu1, hu2, hep, Sym2.eq_swap])
        subst he_eq
        exact absurd (hu2.trans hu1.symm) (ep_ne n G e1)
      · have hep0 : ep0 n G e1 = ep0 n G e2 := Fin.ext (by omega)
        have he_eq : e1 = e2 := Subtype.ext (by rw [← ep_mk n G e1, ← ep_mk n G e2, hu1, hu2, hep0])
        subst he_eq; rfl
    calc
      (Finset.univ.filter fun y => (W₀ n G L).Adj (.tree u j) y).card
          ≤ (N_tree ∪ N_path).card := Finset.card_le_card hsub
      _ ≤ N_tree.card + N_path.card := Finset.card_union_le _ _
      _ ≤ 2 + 1 := Nat.add_le_add htree_le hpath_le

/-! ## Property 3: Girth ≥ `g` -/

private def treeHeight : Vtx n G L → ℕ
  | .tree _ j => j.1
  | .mid _ _ => 0

private lemma W₀_girth (hL : ∀ e, Even (L e) ∧ g + 2 ≤ L e) :
    ∀ (v : Vtx n G L) (c : (W₀ n G L).Walk v v), c.IsCycle → g ≤ c.length := by
  classical
  intro v c hc
  -- First show `c.edges` cannot be contained in `S₀`.
  have hnotS : ∃ f ∈ c.edges, f ∉ S₀ n G L := by
    by_contra hall
    push Not at hall
    have hsupp_ne : c.support.toFinset.Nonempty :=
      ⟨v, List.mem_toFinset.mpr c.start_mem_support⟩
    obtain ⟨xmax, hxmax_mem, hxmax_max⟩ :=
      Finset.exists_max_image c.support.toFinset (treeHeight n G L) hsupp_ne
    have hxmax_s : xmax ∈ c.support := List.mem_toFinset.mp hxmax_mem
    obtain ⟨w1, w2, hne, _, _, he1, he2, hw1_s, hw2_s⟩ :=
      exists_two_neighbors_of_isCycle hc hxmax_s
    have hS1 := hall _ he1
    have hS2 := hall _ he2
    rcases Finset.mem_image.mp hS1 with ⟨⟨u1, j1⟩, _, h1eq⟩
    rcases Finset.mem_image.mp hS2 with ⟨⟨u2, j2⟩, _, h2eq⟩
    have hmax1 : treeHeight n G L w1 ≤ treeHeight n G L xmax :=
      hxmax_max w1 (List.mem_toFinset.mpr hw1_s)
    have hmax2 : treeHeight n G L w2 ≤ treeHeight n G L xmax :=
      hxmax_max w2 (List.mem_toFinset.mpr hw2_s)
    simp only [treeEdge, Sym2.eq_iff] at h1eq h2eq
    rcases h1eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [treeHeight] at hmax1; omega
    · rcases h2eq with ⟨h2a, rfl⟩ | ⟨rfl, h2a⟩
      · simp only [treeHeight] at hmax2
        injection h2a with _ hj
        have := congrArg Fin.val hj; dsimp at this; omega
      · injection h2a with hu hj
        subst hu
        have hj' : j2 = j1 := Fin.ext (by have := congrArg Fin.val hj; dsimp at this; omega)
        subst hj'
        exact hne rfl
  obtain ⟨f, hf_c, hf_notS⟩ := hnotS
  have hf_all : f ∈ allEdges n G L := by
    rw [← edgeFinset_W₀ n G L, SimpleGraph.mem_edgeFinset]
    exact c.edges_subset_edgeSet hf_c
  unfold allEdges at hf_all
  have hf_P : f ∈ Finset.univ.biUnion (pathEdges n G L) :=
    (Finset.mem_union.mp hf_all).resolve_left hf_notS
  rcases Finset.mem_biUnion.mp hf_P with ⟨e, _, hf_e⟩
  rcases Finset.mem_image.mp hf_e with ⟨k0, _, rfl⟩
  have hL2 : 2 ≤ L e.1 := by have := (hL e.1).2; omega
  -- Step propagation across any internal vertex `mid e i`:
  have hstep : ∀ (i : ℕ) (hi : i + 1 < L e.1),
      (pathEdge n G L e ⟨i, by omega⟩ ∈ c.edges ↔
       pathEdge n G L e ⟨i + 1, hi⟩ ∈ c.edges) := by
    intro i hi
    let z : Vtx n G L := .mid e ⟨i, by omega⟩
    have hz_eq : z = pathVtx n G L e ⟨i + 1, by omega⟩ :=
      (pathVtx_mid n G L e (i + 1) (by omega) hi).symm
    have hboth : z ∈ c.support →
        pathEdge n G L e ⟨i, by omega⟩ ∈ c.edges ∧ pathEdge n G L e ⟨i + 1, hi⟩ ∈ c.edges := by
      intro hz_s
      obtain ⟨w1, w2, hne, ha1, ha2, he1, he2, _, _⟩ := exists_two_neighbors_of_isCycle hc hz_s
      have h1 := (mid_adj_iff n G g L hL e ⟨i, by omega⟩ w1).mp ha1
      have h2 := (mid_adj_iff n G g L hL e ⟨i, by omega⟩ w2).mp ha2
      rcases h1 with rfl | rfl <;> rcases h2 with h2' | h2'
      · exact absurd h2'.symm hne
      · subst h2'
        refine ⟨?_, ?_⟩
        · rw [pathEdge, ← hz_eq, Sym2.eq_swap]; exact he1
        · rw [pathEdge, ← hz_eq]; exact he2
      · subst h2'
        refine ⟨?_, ?_⟩
        · rw [pathEdge, ← hz_eq, Sym2.eq_swap]; exact he2
        · rw [pathEdge, ← hz_eq]; exact he1
      · exact absurd h2'.symm hne
    constructor
    · intro h
      have hz_s : z ∈ c.support :=
        c.snd_mem_support_of_mem_edges (by rw [pathEdge, ← hz_eq] at h; exact h)
      exact (hboth hz_s).2
    · intro h
      have hz_s : z ∈ c.support :=
        c.fst_mem_support_of_mem_edges (by rw [pathEdge, ← hz_eq] at h; exact h)
      exact (hboth hz_s).1
  -- Propagate from `k0` to every `k : Fin (L e.1)`!
  have hall_k : ∀ (k : ℕ) (hk : k < L e.1), pathEdge n G L e ⟨k, hk⟩ ∈ c.edges := by
    have hk0_lt : k0.1 < L e.1 := k0.2
    have hup : ∀ d (hk : k0.1 + d < L e.1), pathEdge n G L e ⟨k0.1 + d, hk⟩ ∈ c.edges := by
      intro d
      induction d with
      | zero => intro _; simpa using hf_c
      | succ d ih =>
        intro hk
        exact (hstep (k0.1 + d) hk).mp (ih (by omega))
    have hdn : ∀ d (hk : d ≤ k0.1), pathEdge n G L e ⟨k0.1 - d, by omega⟩ ∈ c.edges := by
      intro d
      induction d with
      | zero => intro _; simpa using hf_c
      | succ d ih =>
        intro hk
        have hprev := ih (by omega)
        have hmem : pathEdge n G L e ⟨k0.1 - (d + 1) + 1, by omega⟩ ∈ c.edges := by
          convert hprev using 2; exact Fin.ext (by dsimp; omega)
        exact (hstep (k0.1 - (d + 1)) (by omega)).mpr hmem
    intro k hk
    by_cases hle : k0.1 ≤ k
    · convert hup (k - k0.1) (by omega) using 2; exact Fin.ext (by dsimp; omega)
    · convert hdn (k0.1 - k) (by omega) using 2; exact Fin.ext (by dsimp; omega)
  have hsub : pathEdges n G L e ⊆ c.edges.toFinset := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
    exact List.mem_toFinset.mpr (hall_k k.1 k.2)
  calc
    g ≤ L e.1 := by have := (hL e.1).2; omega
    _ = (pathEdges n G L e).card := (card_pathEdges n G L e).symm
    _ ≤ c.edges.toFinset.card := Finset.card_le_card hsub
    _ ≤ c.edges.length := List.toFinset_card_le c.edges
    _ = c.length := c.length_edges

/-! ## Projection `π₀` and Generating-Function Factorization (Property 4) -/

private noncomputable def π₀ (F : Finset (Sym2 (Vtx n G L))) : Finset (Sym2 (Fin n)) := by
  classical
  exact (Finset.univ.filter fun e : {e : Sym2 (Fin n) // e ∈ G.edgeFinset} =>
    pathEdges n G L e ⊆ F).image Subtype.val

private lemma π₀_subset (F : Finset (Sym2 (Vtx n G L))) : π₀ n G L F ⊆ G.edgeFinset := by
  classical
  intro e he
  rcases Finset.mem_image.mp he with ⟨e', _, rfl⟩
  exact e'.2

private lemma mem_π₀_iff (F : Finset (Sym2 (Vtx n G L)))
    (e : {e : Sym2 (Fin n) // e ∈ G.edgeFinset}) :
    e.1 ∈ π₀ n G L F ↔ pathEdges n G L e ⊆ F := by
  classical
  unfold π₀
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨e', hsub, heq⟩
    have : e' = e := Subtype.ext heq
    exact this ▸ hsub
  · intro hsub
    exact ⟨e, hsub, rfl⟩

private lemma W₀_sum_pow (hL : ∀ e, Even (L e) ∧ g + 2 ≤ L e)
    (A : Finset (Sym2 (Fin n))) (hA : A ⊆ G.edgeFinset) (t : ℝ) :
    (∑ F ∈ (W₀ n G L).edgeFinset.powerset with S₀ n G L ⊆ F ∧ π₀ n G L F = A, t ^ F.card) =
      t ^ (S₀ n G L).card * ∏ e ∈ G.edgeFinset,
        if e ∈ A then t ^ L e else (1 + t) ^ L e - t ^ L e := by
  classical
  let E := {e : Sym2 (Fin n) // e ∈ G.edgeFinset}
  let choices : E → Finset (Finset (Sym2 (Vtx n G L))) := fun e =>
    if e.1 ∈ A then {pathEdges n G L e}
    else (pathEdges n G L e).powerset.erase (pathEdges n G L e)
  let assemble : (∀ _ : E, Finset (Sym2 (Vtx n G L))) → Finset (Sym2 (Vtx n G L)) :=
    fun B => S₀ n G L ∪ Finset.univ.biUnion B
  let LHS_set := (W₀ n G L).edgeFinset.powerset.filter (fun F => S₀ n G L ⊆ F ∧ π₀ n G L F = A)
  have hsum_eq :
      ∑ F ∈ LHS_set, t ^ F.card =
        ∑ B ∈ Fintype.piFinset choices, t ^ (assemble B).card := by
    refine Finset.sum_bij'
      (fun F _ e => F ∩ pathEdges n G L e)
      (fun B _ => assemble B)
      ?_ ?_ ?_ ?_ ?_
    · intro F hF
      rw [Fintype.mem_piFinset]
      intro e
      simp only [LHS_set, Finset.mem_filter, Finset.mem_powerset, edgeFinset_W₀] at hF
      dsimp [choices]
      by_cases heA : e.1 ∈ A
      · rw [if_pos heA, Finset.mem_singleton]
        have hsub : pathEdges n G L e ⊆ F := (mem_π₀_iff n G L F e).mp (hF.2.2 ▸ heA)
        exact Finset.inter_eq_right.mpr hsub
      · rw [if_neg heA, Finset.mem_erase, Finset.mem_powerset]
        refine ⟨?_, Finset.inter_subset_right⟩
        intro heq
        have hsub : pathEdges n G L e ⊆ F := heq ▸ Finset.inter_subset_left
        exact heA (hF.2.2 ▸ (mem_π₀_iff n G L F e).mpr hsub)
    · intro B hB
      rw [Fintype.mem_piFinset] at hB
      have hBsub : ∀ e : E, B e ⊆ pathEdges n G L e := by
        intro e
        have he := hB e
        dsimp [choices] at he
        split_ifs at he
        · rw [Finset.mem_singleton.mp he]
        · exact Finset.mem_powerset.mp (Finset.mem_erase.mp he).2
      simp only [LHS_set, Finset.mem_filter, Finset.mem_powerset, edgeFinset_W₀]
      refine ⟨?_, Finset.subset_union_left, ?_⟩
      · unfold assemble allEdges
        refine Finset.union_subset Finset.subset_union_left ?_
        refine Finset.biUnion_subset.mpr fun e _ => ?_
        intro x hx
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ _, hBsub e hx⟩)
      · ext x
        constructor
        · intro hx
          have hxG : x ∈ G.edgeFinset := π₀_subset n G L _ hx
          let e : E := ⟨x, hxG⟩
          have hsub : pathEdges n G L e ⊆ assemble B := (mem_π₀_iff n G L _ e).mp hx
          have hsubB : pathEdges n G L e ⊆ B e := by
            intro f hf
            have hf' := hsub hf
            rcases Finset.mem_union.mp hf' with hS | hU
            · exact absurd hf (Finset.disjoint_left.mp (disjoint_S₀_pathEdges n G g L hL e) hS)
            · rcases Finset.mem_biUnion.mp hU with ⟨e', _, hfe'⟩
              by_cases hee' : e' = e
              · exact hee' ▸ hfe'
              · exact absurd (hBsub e' hfe')
                  (Finset.disjoint_left.mp (pairwiseDisjoint_pathEdges n G g L hL
                    (Finset.mem_univ e) (Finset.mem_univ e') (Ne.symm hee')) hf)
          by_contra hxA
          have he := hB e
          dsimp [choices] at he
          rw [if_neg hxA, Finset.mem_erase] at he
          exact he.1 (Finset.Subset.antisymm (hBsub e) hsubB)
        · intro hxA
          let e : E := ⟨x, hA hxA⟩
          have he := hB e
          dsimp [choices] at he
          rw [if_pos hxA, Finset.mem_singleton] at he
          exact (mem_π₀_iff n G L _ e).mpr (he ▸ (Finset.subset_biUnion_of_mem B (Finset.mem_univ e)).trans
            Finset.subset_union_right)
    · intro F hF
      simp only [LHS_set, Finset.mem_filter, Finset.mem_powerset, edgeFinset_W₀] at hF
      ext f
      simp only [assemble, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
                 Finset.mem_inter]
      constructor
      · rintro (hS | ⟨e, hf, _⟩)
        · exact hF.2.1 hS
        · exact hf
      · intro hf
        have hfall := hF.1 hf
        unfold allEdges at hfall
        rcases Finset.mem_union.mp hfall with hS | hP
        · exact Or.inl hS
        · rcases Finset.mem_biUnion.mp hP with ⟨e, _, hfe⟩
          exact Or.inr ⟨e, hf, hfe⟩
    · intro B hB
      rw [Fintype.mem_piFinset] at hB
      have hBsub : ∀ e : E, B e ⊆ pathEdges n G L e := by
        intro e
        have he := hB e
        dsimp [choices] at he
        split_ifs at he
        · rw [Finset.mem_singleton.mp he]
        · exact Finset.mem_powerset.mp (Finset.mem_erase.mp he).2
      funext e
      ext f
      simp only [assemble, Finset.mem_inter, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ,
                 true_and]
      constructor
      · rintro ⟨hS | ⟨e', hfe'⟩, hfe⟩
        · exact absurd hfe (Finset.disjoint_left.mp (disjoint_S₀_pathEdges n G g L hL e) hS)
        · by_cases hee' : e' = e
          · exact hee' ▸ hfe'
          · exact absurd (hBsub e' hfe')
              (Finset.disjoint_left.mp (pairwiseDisjoint_pathEdges n G g L hL
                (Finset.mem_univ e) (Finset.mem_univ e') (Ne.symm hee')) hfe)
      · intro hfe
        exact ⟨Or.inr ⟨e, hfe⟩, hBsub e hfe⟩
    · intro F hF
      simp only [LHS_set, Finset.mem_filter, Finset.mem_powerset, edgeFinset_W₀] at hF
      congr 1
      -- F = assemble (fun e => F ∩ pathEdges e)
      have hFeq : F = assemble (fun e => F ∩ pathEdges n G L e) := by
        ext f
        simp only [assemble, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
                   Finset.mem_inter]
        constructor
        · intro hf
          rcases Finset.mem_union.mp (hF.1 hf) with hS | hP
          · exact Or.inl hS
          · rcases Finset.mem_biUnion.mp hP with ⟨e, _, hfe⟩
            exact Or.inr ⟨e, hf, hfe⟩
        · rintro (hS | ⟨e, hf, _⟩)
          · exact hF.2.1 hS
          · exact hf
      rw [← hFeq]
  rw [hsum_eq]
  -- Compute `(assemble B).card = S₀.card + ∑ e, (B e).card`
  have hcard : ∀ B ∈ Fintype.piFinset choices,
      t ^ (assemble B).card = t ^ (S₀ n G L).card * ∏ e : E, t ^ (B e).card := by
    intro B hB
    rw [Fintype.mem_piFinset] at hB
    have hBsub : ∀ e : E, B e ⊆ pathEdges n G L e := by
      intro e
      have he := hB e
      dsimp [choices] at he
      split_ifs at he
      · rw [Finset.mem_singleton.mp he]
      · exact Finset.mem_powerset.mp (Finset.mem_erase.mp he).2
    have hdisj1 : Disjoint (S₀ n G L) (Finset.univ.biUnion B) := by
      rw [Finset.disjoint_biUnion_right]
      intro e _
      exact (disjoint_S₀_pathEdges n G g L hL e).mono_right (hBsub e)
    have hdisj2 : Set.PairwiseDisjoint (Finset.univ : Finset E) B := by
      intro e1 _ e2 _ hne
      exact (pairwiseDisjoint_pathEdges n G g L hL (Finset.mem_univ e1) (Finset.mem_univ e2) hne).mono
        (hBsub e1) (hBsub e2)
    unfold assemble
    rw [Finset.card_union_of_disjoint hdisj1, Finset.card_biUnion hdisj2, pow_add,
        Finset.prod_pow_eq_pow_sum]
  rw [Finset.sum_congr rfl hcard, ← Finset.mul_sum]
  congr 1
  have hps : (∏ e : E, ∑ B ∈ choices e, t ^ B.card) =
      ∑ B ∈ Fintype.piFinset choices, ∏ e : E, t ^ (B e).card := by
    simp only [Finset.prod_attach_univ, Finset.prod_sum, Finset.sum_univ_pi]
  rw [← hps]
  rw [← Finset.prod_coe_sort G.edgeFinset (fun e => if e ∈ A then t ^ L e else (1 + t) ^ L e - t ^ L e)]
  refine Finset.prod_congr rfl fun e _ => ?_
  dsimp [choices]
  by_cases heA : e.1 ∈ A
  · rw [if_pos heA, if_pos heA, Finset.sum_singleton, card_pathEdges n G L e]
  · rw [if_neg heA, if_neg heA,
        Finset.sum_erase_eq_sub (Finset.mem_powerset_self _),
        sum_pow_card_powerset, card_pathEdges n G L e]

/-! ## Property 5: Connectivity Equivalence and Cycle-Rank Identity -/

private lemma tree_reachable_root {F : Finset (Sym2 (Vtx n G L))} (hSF : S₀ n G L ⊆ F)
    (u : Fin n) (j : Fin (2 * n + 1)) :
    (spanningGraph F).Reachable (.tree u j) (rootEmb n G L u) := by
  classical
  rcases j with ⟨k, hk⟩
  induction k with
  | zero => exact SimpleGraph.Reachable.refl _
  | succ k ih =>
    have hadj : (spanningGraph F).Adj (.tree u ⟨k + 1, hk⟩) (.tree u ⟨k, by omega⟩) := by
      rw [spanningGraph, SimpleGraph.fromEdgeSet_adj]
      refine ⟨?_, ?_⟩
      · rw [Finset.mem_coe, Sym2.eq_swap]
        apply hSF
        exact Finset.mem_image.mpr ⟨(u, ⟨k, by omega⟩), Finset.mem_univ _, rfl⟩
      · intro h; injection h with _ hj; have := congrArg Fin.val hj; dsimp at this; omega
    exact hadj.reachable.trans (ih (by omega))

private lemma path_reachable_endpoints {F : Finset (Sym2 (Vtx n G L))}
    (e : {e : Sym2 (Fin n) // e ∈ G.edgeFinset}) (hpe : pathEdges n G L e ⊆ F)
    (k : Fin (L e.1 + 1)) :
    (spanningGraph F).Reachable (pathVtx n G L e k) (pathVtx n G L e ⟨0, by omega⟩) := by
  classical
  rcases k with ⟨m, hm⟩
  induction m with
  | zero => exact SimpleGraph.Reachable.refl _
  | succ m ih =>
    have hadj : (spanningGraph F).Adj (pathVtx n G L e ⟨m + 1, hm⟩) (pathVtx n G L e ⟨m, by omega⟩) := by
      rw [spanningGraph, SimpleGraph.fromEdgeSet_adj]
      refine ⟨?_, ?_⟩
      · rw [Finset.mem_coe, Sym2.eq_swap]
        apply hpe
        exact Finset.mem_image.mpr ⟨⟨m, by omega⟩, Finset.mem_univ _, rfl⟩
      · intro h; have := congrArg Fin.val (pathVtx_inj n G L e h); dsimp at this; omega
    exact hadj.reachable.trans (ih (by omega))

private lemma W₀_connectivity (hL : ∀ e, Even (L e) ∧ g + 2 ≤ L e)
    {F : Finset (Sym2 (Vtx n G L))}
    (hFW : F ⊆ (W₀ n G L).edgeFinset) (hSF : S₀ n G L ⊆ F) (u v : Fin n) :
    connectivityEvent (rootEmb n G L u) (rootEmb n G L v) F ↔
      connectivityEvent u v (π₀ n G L F) := by
  classical
  unfold connectivityEvent
  let E := {e : Sym2 (Fin n) // e ∈ G.edgeFinset}
  let A := π₀ n G L F
  constructor
  · -- Build projection `proj : Vtx → Fin n` using a missing edge `k*(e)` for each `e ∉ A`!
    have hmiss : ∀ e : E, e.1 ∉ A → ∃ k : Fin (L e.1), pathEdge n G L e k ∉ F := by
      intro e heA
      have hnsub : ¬ pathEdges n G L e ⊆ F := fun h => heA ((mem_π₀_iff n G L F e).mpr h)
      obtain ⟨f, hfe, hfF⟩ := Finset.not_subset.mp hnsub
      rcases Finset.mem_image.mp hfe with ⟨k, _, rfl⟩
      exact ⟨k, hfF⟩
    let proj : Vtx n G L → Fin n := fun x =>
      match x with
      | .tree w _ => w
      | .mid e i =>
        if h : e.1 ∈ A then ep0 n G e
        else if i.1 < (Classical.choose (hmiss e h)).1 then ep0 n G e else ep1 n G e
    have hedge : ∀ x y : Vtx n G L, (spanningGraph F).Adj x y →
        (spanningGraph A).Reachable (proj x) (proj y) := by
      intro x y hadj
      rw [spanningGraph, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe] at hadj
      have hmem : s(x, y) ∈ allEdges n G L := by
        rw [← edgeFinset_W₀ n G L]; exact hFW hadj.1
      unfold allEdges at hmem
      rcases Finset.mem_union.mp hmem with hS | hP
      · rcases Finset.mem_image.mp hS with ⟨⟨w, j⟩, _, hxy⟩
        simp only [treeEdge, Sym2.eq_iff] at hxy
        rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact SimpleGraph.Reachable.refl _
      · rcases Finset.mem_biUnion.mp hP with ⟨e, _, he⟩
        rcases Finset.mem_image.mp he with ⟨k, _, hxy⟩
        have hL2 : 2 ≤ L e.1 := by have := (hL e.1).2; omega
        by_cases heA : e.1 ∈ A
        · have h_in : ∀ idx : Fin (L e.1 + 1),
              proj (pathVtx n G L e idx) = ep0 n G e ∨ proj (pathVtx n G L e idx) = ep1 n G e := by
            intro idx
            unfold pathVtx
            split_ifs <;> simp [proj, heA]
          have hab : (spanningGraph A).Adj (ep0 n G e) (ep1 n G e) := by
            rw [spanningGraph, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe, ep_mk n G e]
            exact ⟨heA, ep_ne n G e⟩
          have hpair : ∀ a b : Fin n,
              (a = ep0 n G e ∨ a = ep1 n G e) → (b = ep0 n G e ∨ b = ep1 n G e) →
              (spanningGraph A).Reachable a b := by
            rintro a b (rfl | rfl) (rfl | rfl)
            · exact SimpleGraph.Reachable.refl _
            · exact hab.reachable
            · exact hab.symm.reachable
            · exact SimpleGraph.Reachable.refl _
          simp only [pathEdge, Sym2.eq_iff] at hxy
          rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hpair _ _ (h_in _) (h_in _)
          · exact hpair _ _ (h_in _) (h_in _)
        · let kstar := Classical.choose (hmiss e heA)
          have hkstar_not : pathEdge n G L e kstar ∉ F := Classical.choose_spec (hmiss e heA)
          have hk_ne : k ≠ kstar := fun h => hkstar_not (h ▸ (hxy.symm ▸ hadj.1))
          have hproj_vtx : ∀ idx : Fin (L e.1 + 1),
              proj (pathVtx n G L e idx) = if idx.1 ≤ kstar.1 then ep0 n G e else ep1 n G e := by
            intro idx
            have hidx_le : idx.1 ≤ L e.1 := Nat.lt_succ_iff.mp idx.2
            by_cases h0 : idx.1 = 0
            · have hp0 : pathVtx n G L e idx = Vtx.tree (ep0 n G e) ⟨2 * (ep1 n G e).1, by omega⟩ := by
                rw [← pathVtx_zero n G L e]; congr 1; exact Fin.ext h0
              rw [hp0]; simp [proj, h0]
            · by_cases hL' : idx.1 = L e.1
              · have hpL : pathVtx n G L e idx = Vtx.tree (ep1 n G e) ⟨2 * (ep0 n G e).1, by omega⟩ := by
                  rw [← pathVtx_last n G L e hL2]; congr 1; exact Fin.ext hL'
                have hklt : ¬ L e.1 ≤ kstar.1 := by have := kstar.2; omega
                rw [hpL]; simp [proj, hL', hklt]
              · have hpm : pathVtx n G L e idx = Vtx.mid e ⟨idx.1 - 1, by omega⟩ := by
                  rw [← pathVtx_mid n G L e idx.1 (by omega) (by omega)]
                rw [hpm]
                simp only [proj, dif_neg heA]
                have hiff : idx.1 - 1 < kstar.1 ↔ idx.1 ≤ kstar.1 := by omega
                by_cases hle : idx.1 ≤ kstar.1
                · rw [if_pos (hiff.mpr hle), if_pos hle]
                · rw [if_neg (fun h => hle (hiff.mp h)), if_neg hle]
          have hsame : proj (pathVtx n G L e ⟨k.1, by omega⟩) =
                       proj (pathVtx n G L e ⟨k.1 + 1, by omega⟩) := by
            rw [hproj_vtx, hproj_vtx]
            have hne_val : k.1 ≠ kstar.1 := fun h => hk_ne (Fin.ext h)
            have hiff : k.1 ≤ kstar.1 ↔ k.1 + 1 ≤ kstar.1 := by omega
            by_cases hle : k.1 ≤ kstar.1
            · rw [if_pos hle, if_pos (hiff.mp hle)]
            · rw [if_neg hle, if_neg (fun h => hle (hiff.mpr h))]
          simp only [pathEdge, Sym2.eq_iff] at hxy
          rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [hsame]
          · rw [← hsame]
    have hreach_gen : ∀ x y : Vtx n G L, (spanningGraph F).Reachable x y →
        (spanningGraph A).Reachable (proj x) (proj y) := by
      rintro x y ⟨w⟩
      induction w with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons a b c hab _ ih => exact (hedge a b hab).trans ih
    intro h
    simpa [proj, rootEmb] using hreach_gen (rootEmb n G L u) (rootEmb n G L v) h
  · rintro ⟨w⟩
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons a b c hab _ ih =>
      rw [spanningGraph, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe] at hab
      let e : E := ⟨s(a, b), π₀_subset n G L F hab.1⟩
      have hpe : pathEdges n G L e ⊆ F := (mem_π₀_iff n G L F e).mp hab.1
      have hL2 : 2 ≤ L e.1 := by have := (hL e.1).2; omega
      have h01 : (spanningGraph F).Reachable
          (rootEmb n G L (ep0 n G e)) (rootEmb n G L (ep1 n G e)) := by
        have h1 : (spanningGraph F).Reachable (rootEmb n G L (ep0 n G e))
            (pathVtx n G L e ⟨0, by omega⟩) := by
          rw [pathVtx_zero]; exact (tree_reachable_root n G L hSF _ _).symm
        have h2 : (spanningGraph F).Reachable (pathVtx n G L e ⟨0, by omega⟩)
            (pathVtx n G L e ⟨L e.1, by omega⟩) :=
          (path_reachable_endpoints n G L e hpe ⟨L e.1, by omega⟩).symm
        have h3 : (spanningGraph F).Reachable (pathVtx n G L e ⟨L e.1, by omega⟩)
            (rootEmb n G L (ep1 n G e)) := by
          rw [pathVtx_last n G L e hL2]; exact tree_reachable_root n G L hSF _ _
        exact h1.trans (h2.trans h3)
      have hab_eq : s(ep0 n G e, ep1 n G e) = s(a, b) := ep_mk n G e
      rw [Sym2.eq_iff] at hab_eq
      have hstep : (spanningGraph F).Reachable (rootEmb n G L a) (rootEmb n G L b) := by
        rcases hab_eq with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · rw [← ha, ← hb]; exact h01
        · rw [← hb, ← ha]; exact h01.symm
      exact hstep.trans ih

private lemma W₀_cycle_rank (hL : ∀ e, Even (L e) ∧ g + 2 ≤ L e)
    {F : Finset (Sym2 (Vtx n G L))}
    (hFW : F ⊆ (W₀ n G L).edgeFinset) (hSF : S₀ n G L ⊆ F) :
    componentCount F + F.card =
      (Fintype.card (Vtx n G L) - n) + (componentCount (π₀ n G L F) + (π₀ n G L F).card) := by
  classical
  let E := {e : Sym2 (Fin n) // e ∈ G.edgeFinset}
  let A := π₀ n G L F
  let F₀ : Finset (Sym2 (Vtx n G L)) :=
    S₀ n G L ∪ (Finset.univ.filter fun e : E => e.1 ∈ A).biUnion (pathEdges n G L)
  have hSF0 : S₀ n G L ⊆ F₀ := Finset.subset_union_left
  have hF0F : F₀ ⊆ F := by
    refine Finset.union_subset hSF ?_
    refine Finset.biUnion_subset.mpr fun e he => ?_
    exact (mem_π₀_iff n G L F e).mp (Finset.mem_filter.mp he).2
  have hπF0 : π₀ n G L F₀ = A := by
    ext x
    constructor
    · intro hx
      have hxG := π₀_subset n G L F₀ hx
      exact (mem_π₀_iff n G L F ⟨x, hxG⟩).mpr
        (((mem_π₀_iff n G L F₀ ⟨x, hxG⟩).mp hx).trans hF0F)
    · intro hxA
      let e : E := ⟨x, π₀_subset n G L F hxA⟩
      exact (mem_π₀_iff n G L F₀ e).mpr
        ((Finset.subset_biUnion_of_mem (pathEdges n G L)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ e, hxA⟩)).trans Finset.subset_union_right)
  -- Step 1: Base identity for `F₀` via explicit equivalence of connected components!
  let Isolated := Σ e : {e : E // e.1 ∉ A}, Fin (L e.1.1 - 1)
  let fwdV : Vtx n G L → (spanningGraph A).ConnectedComponent ⊕ Isolated := fun x =>
    match x with
    | .tree u _ => Sum.inl ((spanningGraph A).connectedComponentMk u)
    | .mid e i =>
      if h : e.1 ∈ A then Sum.inl ((spanningGraph A).connectedComponentMk (ep0 n G e))
      else Sum.inr ⟨⟨e, h⟩, i⟩
  have hfwd_adj : ∀ x y : Vtx n G L, (spanningGraph F₀).Adj x y → fwdV x = fwdV y := by
    intro x y hadj
    rw [spanningGraph, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe] at hadj
    rcases Finset.mem_union.mp hadj.1 with hS | hP
    · rcases Finset.mem_image.mp hS with ⟨⟨u, j⟩, _, hxy⟩
      simp only [treeEdge, Sym2.eq_iff] at hxy
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    · rcases Finset.mem_biUnion.mp hP with ⟨e, heF, he⟩
      have heA : e.1 ∈ A := (Finset.mem_filter.mp heF).2
      rcases Finset.mem_image.mp he with ⟨k, _, hxy⟩
      have h_eq : ∀ idx : Fin (L e.1 + 1),
          fwdV (pathVtx n G L e idx) = Sum.inl ((spanningGraph A).connectedComponentMk (ep0 n G e)) := by
        intro idx
        unfold pathVtx
        split_ifs with h0 hL'
        · rfl
        · dsimp [fwdV]
          congr 1
          apply SimpleGraph.ConnectedComponent.eq.mpr
          exact SimpleGraph.Adj.reachable
            ((SimpleGraph.fromEdgeSet_adj ..).mpr ⟨by rw [Finset.mem_coe, Sym2.eq_swap, ep_mk]; exact heA, (ep_ne n G e).symm⟩)
        · simp [fwdV, heA]
      simp only [pathEdge, Sym2.eq_iff] at hxy
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [h_eq, h_eq]
  have hfwd_reach : ∀ x y : Vtx n G L, (spanningGraph F₀).Reachable x y → fwdV x = fwdV y := by
    intro x y ⟨w⟩
    induction w with
    | nil => rfl
    | cons h _ ih => exact (hfwd_adj _ _ h).trans ih
  let fwd : (spanningGraph F₀).ConnectedComponent → (spanningGraph A).ConnectedComponent ⊕ Isolated :=
    fun C => C.lift fwdV (fun _ _ w _ => hfwd_reach _ _ ⟨w⟩)
  let bwd : (spanningGraph A).ConnectedComponent ⊕ Isolated → (spanningGraph F₀).ConnectedComponent
    | Sum.inl C => C.lift (fun u => (spanningGraph F₀).connectedComponentMk (rootEmb n G L u)) (by
        intro u v w _
        apply SimpleGraph.ConnectedComponent.eq.mpr
        have hF0W : F₀ ⊆ (W₀ n G L).edgeFinset := hF0F.trans hFW
        exact (W₀_connectivity n G g L hL hF0W hSF0 u v).mpr (hπF0.symm ▸ ⟨w⟩))
    | Sum.inr ⟨⟨e, _⟩, i⟩ => (spanningGraph F₀).connectedComponentMk (.mid e i)
  have hequiv : (spanningGraph F₀).ConnectedComponent ≃
      (spanningGraph A).ConnectedComponent ⊕ Isolated :=
    { toFun := fwd
      invFun := bwd
      left_inv := by
        intro C
        induction C using SimpleGraph.ConnectedComponent.ind with | h x =>
        cases x with
        | tree u j =>
          change (spanningGraph F₀).connectedComponentMk (rootEmb n G L u) =
                 (spanningGraph F₀).connectedComponentMk (.tree u j)
          exact SimpleGraph.ConnectedComponent.eq.mpr (tree_reachable_root n G L hSF0 u j).symm
        | mid e i =>
          dsimp [fwd, fwdV]
          by_cases heA : e.1 ∈ A
          · simp only [dif_pos heA, bwd, SimpleGraph.ConnectedComponent.lift_mk]
            apply SimpleGraph.ConnectedComponent.eq.mpr
            have hL2 : 2 ≤ L e.1 := by have := (hL e.1).2; omega
            have hpe : pathEdges n G L e ⊆ F₀ :=
              (Finset.subset_biUnion_of_mem (pathEdges n G L)
                (Finset.mem_filter.mpr ⟨Finset.mem_univ e, heA⟩)).trans Finset.subset_union_right
            have h1 : (spanningGraph F₀).Reachable (rootEmb n G L (ep0 n G e))
                (pathVtx n G L e ⟨0, by omega⟩) := by
              rw [pathVtx_zero]; exact (tree_reachable_root n G L hSF0 _ _).symm
            have h2 : (spanningGraph F₀).Reachable (pathVtx n G L e ⟨0, by omega⟩)
                (.mid e i) := by
              have hm : Vtx.mid e i = pathVtx n G L e ⟨i.1 + 1, by omega⟩ :=
                (pathVtx_mid n G L e (i.1 + 1) (by omega) (by omega)).symm
              rw [hm]
              exact (path_reachable_endpoints n G L e hpe ⟨i.1 + 1, by omega⟩).symm
            exact h1.trans h2
          · simp [dif_neg heA, bwd]
      right_inv := by
        rintro (C | ⟨⟨e, heA⟩, i⟩)
        · induction C using SimpleGraph.ConnectedComponent.ind with | h u =>
          rfl
        · simp [bwd, fwd, fwdV, dif_neg heA] }
  have hcomp_F0 : componentCount F₀ = componentCount A +
      ∑ e ∈ Finset.univ.filter (fun e : E => e.1 ∉ A), (L e.1 - 1) := by
    let : Fintype (spanningGraph A).ConnectedComponent := Fintype.ofFinite _
    unfold componentCount
    rw [Nat.card_congr hequiv, Nat.card_eq_fintype_card, Fintype.card_sum,
        ← Nat.card_eq_fintype_card, Fintype.card_sigma]
    congr 1
    simp only [Fintype.card_fin]
    exact (Finset.sum_subtype (Finset.univ.filter fun e : E => e.1 ∉ A)
      (p := fun e : E => e.1 ∉ A) (fun _ => by simp) (fun e => L e.1 - 1)).symm
  have hcard_F0 : F₀.card = (S₀ n G L).card +
      ∑ e ∈ Finset.univ.filter (fun e : E => e.1 ∈ A), L e.1 := by
    unfold F₀
    have hd1 : Disjoint (S₀ n G L) ((Finset.univ.filter fun e : E => e.1 ∈ A).biUnion (pathEdges n G L)) := by
      rw [Finset.disjoint_biUnion_right]
      intro e _; exact disjoint_S₀_pathEdges n G g L hL e
    have hd2 : Set.PairwiseDisjoint (Finset.univ.filter fun e : E => e.1 ∈ A) (pathEdges n G L) :=
      (pairwiseDisjoint_pathEdges n G g L hL).subset (Finset.subset_univ _)
    rw [Finset.card_union_of_disjoint hd1, Finset.card_biUnion hd2]
    congr 1
    refine Finset.sum_congr rfl fun e _ => card_pathEdges n G L e
  have hA_card : A.card = (Finset.univ.filter fun e : E => e.1 ∈ A).card := by
    have hbij : (Finset.univ.filter fun e : E => e.1 ∈ A).image Subtype.val = A := by
      ext x
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨e, heA, rfl⟩; exact heA
      · intro hxA; exact ⟨⟨x, π₀_subset n G L F hxA⟩, hxA, rfl⟩
    calc
      A.card = ((Finset.univ.filter fun e : E => e.1 ∈ A).image Subtype.val).card := by rw [hbij]
      _ = (Finset.univ.filter fun e : E => e.1 ∈ A).card :=
          Finset.card_image_of_injective _ Subtype.val_injective
  have hsum_L : (∑ e ∈ Finset.univ.filter (fun e : E => e.1 ∈ A), L e.1) =
      (∑ e ∈ Finset.univ.filter (fun e : E => e.1 ∈ A), (L e.1 - 1)) + A.card := by
    calc
      ∑ e ∈ Finset.univ.filter (fun e : E => e.1 ∈ A), L e.1
          = ∑ e ∈ Finset.univ.filter (fun e : E => e.1 ∈ A), ((L e.1 - 1) + 1) :=
            Finset.sum_congr rfl fun e _ => by have := (hL e.1).2; omega
      _ = (∑ e ∈ Finset.univ.filter (fun e : E => e.1 ∈ A), (L e.1 - 1)) +
            (∑ _e ∈ Finset.univ.filter (fun e : E => e.1 ∈ A), 1) := Finset.sum_add_distrib
      _ = (∑ e ∈ Finset.univ.filter (fun e : E => e.1 ∈ A), (L e.1 - 1)) + A.card := by
            rw [Finset.sum_const, smul_eq_mul, mul_one, ← hA_card]
  have hsum_all : (∑ e ∈ Finset.univ.filter (fun e : E => e.1 ∈ A), (L e.1 - 1)) +
      (∑ e ∈ Finset.univ.filter (fun e : E => e.1 ∉ A), (L e.1 - 1)) =
      ∑ e ∈ G.edgeFinset, (L e - 1) := by
    rw [Finset.sum_filter_add_sum_filter_not, Finset.sum_coe_sort G.edgeFinset (fun e => L e - 1)]
  have hbase : componentCount F₀ + F₀.card =
      (Fintype.card (Vtx n G L) - n) + (componentCount A + A.card) := by
    have hcv := card_vtx n G L
    have hcs := card_S₀ n G L
    have hmn : Fintype.card (Vtx n G L) - n =
        (S₀ n G L).card + ∑ e ∈ G.edgeFinset, (L e - 1) := by
      rw [hcv, hcs]
      have : n * (2 * n + 1) = 2 * n * n + n := by ring
      omega
    rw [hcomp_F0, hcard_F0, hsum_L, hmn, ← hsum_all]
    omega
  -- Step 2: Bridge-addition induction over `F \ F₀`!
  have hind : ∀ D : Finset (Sym2 (Vtx n G L)), D ⊆ F \ F₀ →
      componentCount (F₀ ∪ D) + (F₀ ∪ D).card = componentCount F₀ + F₀.card := by
    intro D
    induction D using Finset.induction_on with
    | empty => intro _; simp
    | @insert f D hfD ih =>
      intro hsub
      have hDsub : D ⊆ F \ F₀ := (Finset.subset_insert f D).trans hsub
      have hf_mem : f ∈ F \ F₀ := hsub (Finset.mem_insert_self f D)
      have hfF : f ∈ F := (Finset.mem_sdiff.mp hf_mem).1
      have hfF0 : f ∉ F₀ := (Finset.mem_sdiff.mp hf_mem).2
      have hf_notH : f ∉ F₀ ∪ D := by
        rw [Finset.mem_union]; push Not; exact ⟨hfF0, hfD⟩
      have hH_sub_F : F₀ ∪ D ⊆ F := Finset.union_subset hF0F
        (fun x hx => (Finset.mem_sdiff.mp (hDsub hx)).1)
      -- `f` lies in `pathEdges e` for some `e : E` with `e.1 ∉ A`!
      have hf_all : f ∈ allEdges n G L := by rw [← edgeFinset_W₀ n G L]; exact hFW hfF
      have hf_notS : f ∉ S₀ n G L := fun h => hfF0 (hSF0 h)
      have hf_P : f ∈ Finset.univ.biUnion (pathEdges n G L) :=
        (Finset.mem_union.mp hf_all).resolve_left hf_notS
      rcases Finset.mem_biUnion.mp hf_P with ⟨e, _, hfe⟩
      rcases Finset.mem_image.mp hfe with ⟨k, _, rfl⟩
      have heA : e.1 ∉ A := by
        intro h
        exact hfF0 (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, h⟩, hfe⟩))
      -- Find a missing edge `k*` of `pathEdges e` not in `F`!
      have hnsub : ¬ pathEdges n G L e ⊆ F := fun h => heA ((mem_π₀_iff n G L F e).mpr h)
      obtain ⟨fstar, hfstar_e, hfstar_notF⟩ := Finset.not_subset.mp hnsub
      rcases Finset.mem_image.mp hfstar_e with ⟨kstar, _, rfl⟩
      have hk_ne : k ≠ kstar := fun h => hfstar_notF (h ▸ hfF)
      -- Show endpoints `x, y` of `pathEdge e k` are disconnected in `F₀ ∪ D` via an explicit cut!
      let x := pathVtx n G L e ⟨k.1, by omega⟩
      let y := pathVtx n G L e ⟨k.1 + 1, by omega⟩
      have hnot_reach : ¬ (spanningGraph (F₀ ∪ D)).Reachable x y := by
        let lo := min k.1 kstar.1
        let hi := max k.1 kstar.1
        let cut : Vtx n G L → Bool := fun z =>
          match z with
          | .mid e' i => decide (e' = e ∧ lo ≤ i.1 ∧ i.1 < hi)
          | .tree _ _ => false
        have hL2 : 2 ≤ L e.1 := by have := (hL e.1).2; omega
        have hcut_vtx : ∀ idx : Fin (L e.1 + 1),
            cut (pathVtx n G L e idx) = decide (lo < idx.1 ∧ idx.1 ≤ hi) := by
          intro idx
          unfold pathVtx
          split_ifs with h0 hL'
          · simp [cut, h0]
          · have hlt : ¬ idx.1 ≤ hi := by
              have := k.2; have := kstar.2; dsimp [hi]; omega
            simp [cut, hlt]
          · simp only [cut, true_and]
            have hiff : (lo ≤ idx.1 - 1 ∧ idx.1 - 1 < hi) ↔ (lo < idx.1 ∧ idx.1 ≤ hi) := by omega
            simp [hiff]
        have hcut_adj : ∀ a b : Vtx n G L, (spanningGraph (F₀ ∪ D)).Adj a b → cut a = cut b := by
          intro a b hab
          rw [spanningGraph, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe] at hab
          have hab_all : s(a, b) ∈ allEdges n G L := by
            rw [← edgeFinset_W₀ n G L]; exact hFW (hH_sub_F hab.1)
          rcases Finset.mem_union.mp hab_all with hS | hP
          · rcases Finset.mem_image.mp hS with ⟨⟨w, j⟩, _, hEq⟩
            simp only [treeEdge, Sym2.eq_iff] at hEq
            rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
          · rcases Finset.mem_biUnion.mp hP with ⟨e', _, he'⟩
            rcases Finset.mem_image.mp he' with ⟨j, _, hEq⟩
            by_cases hee' : e' = e
            · subst e'
              have hj_nek : j ≠ k := fun h => hf_notH (h ▸ (hEq.symm ▸ hab.1))
              have hj_nes : j ≠ kstar := fun h => hfstar_notF (hH_sub_F (h ▸ (hEq.symm ▸ hab.1)))
              have hne1 : j.1 ≠ lo := by
                dsimp [lo]; intro h
                rcases min_cases k.1 kstar.1 with ⟨hm, _⟩ | ⟨hm, _⟩
                · exact hj_nek (Fin.ext (h.trans hm))
                · exact hj_nes (Fin.ext (h.trans hm))
              have hne2 : j.1 ≠ hi := by
                dsimp [hi]; intro h
                rcases max_cases k.1 kstar.1 with ⟨hm, _⟩ | ⟨hm, _⟩
                · exact hj_nek (Fin.ext (h.trans hm))
                · exact hj_nes (Fin.ext (h.trans hm))
              have hsame : cut (pathVtx n G L e ⟨j.1, by omega⟩) =
                           cut (pathVtx n G L e ⟨j.1 + 1, by omega⟩) := by
                rw [hcut_vtx, hcut_vtx]
                have hiff : (lo < j.1 ∧ j.1 ≤ hi) ↔ (lo < j.1 + 1 ∧ j.1 + 1 ≤ hi) := by omega
                by_cases h1 : lo < j.1 ∧ j.1 ≤ hi
                · rw [decide_eq_true h1, decide_eq_true (hiff.mp h1)]
                · rw [decide_eq_false h1, decide_eq_false (fun h => h1 (hiff.mpr h))]
              simp only [pathEdge, Sym2.eq_iff] at hEq
              rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hsame
              · exact hsame.symm
            · have hfalse : ∀ idx : Fin (L e'.1 + 1), cut (pathVtx n G L e' idx) = false := by
                intro idx; unfold pathVtx; split_ifs <;> simp [cut, hee']
              simp only [pathEdge, Sym2.eq_iff] at hEq
              rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [hfalse, hfalse]
        have hcut_reach : ∀ a b : Vtx n G L, (spanningGraph (F₀ ∪ D)).Reachable a b → cut a = cut b := by
          rintro a b ⟨w⟩
          induction w with
          | nil => rfl
          | cons h _ ih => exact (hcut_adj _ _ h).trans ih
        intro hreach
        have hxy_cut : cut x = cut y := hcut_reach x y hreach
        have hlo_lt_hi : lo < hi := by
          have : k.1 ≠ kstar.1 := fun h => hk_ne (Fin.ext h)
          dsimp [lo, hi]; omega
        rw [hcut_vtx, hcut_vtx] at hxy_cut
        by_cases hklo : lo = k.1
        · have h1 : ¬ (lo < k.1 ∧ k.1 ≤ hi) := by omega
          have h2 : lo < k.1 + 1 ∧ k.1 + 1 ≤ hi := by omega
          rw [decide_eq_false h1, decide_eq_true h2] at hxy_cut
          exact Bool.false_ne_true hxy_cut
        · have hkhi : hi = k.1 := by dsimp [lo, hi] at hklo ⊢; omega
          have h1 : lo < k.1 ∧ k.1 ≤ hi := by omega
          have h2 : ¬ (lo < k.1 + 1 ∧ k.1 + 1 ≤ hi) := by omega
          rw [decide_eq_true h1, decide_eq_false h2] at hxy_cut
          exact Bool.false_ne_true hxy_cut.symm
      have hunion : F₀ ∪ insert (pathEdge n G L e k) D = insert s(x, y) (F₀ ∪ D) := by
        rw [Finset.union_insert]; rfl
      rw [hunion]
      have hbr := componentCount_insert_bridge (F₀ ∪ D) hnot_reach
      have hcrd : (insert s(x, y) (F₀ ∪ D)).card = (F₀ ∪ D).card + 1 :=
        Finset.card_insert_of_notMem hf_notH
      have hih := ih hDsub
      omega
  have hF_eq : F₀ ∪ (F \ F₀) = F := Finset.union_sdiff_of_subset hF0F
  have hfinal := hind (F \ F₀) (Finset.Subset.refl _)
  rw [hF_eq] at hfinal
  exact hfinal.trans hbase

end Build

end OMA.P_random_cluster_connectivity_positive_correlation_R3_H1

theorem OMA.solution : OMA.R_random_cluster_connectivity_positive_correlation_R3.H1 := by
  classical
  intro n G g
  refine ⟨2 * n * n, fun L hL => ?_⟩
  let V := OMA.P_random_cluster_connectivity_positive_correlation_R3_H1.Vtx n G L
  let m := Fintype.card V
  let eV : V ≃ Fin m := Fintype.equivFin V
  let W₀ := OMA.P_random_cluster_connectivity_positive_correlation_R3_H1.W₀ n G L
  let W : SimpleGraph (Fin m) := W₀.comap eV.symm
  let φ : W₀ ≃g W :=
    { toEquiv := eV
      map_rel_iff' := by
        intro a b
        change W₀.Adj (eV.symm (eV a)) (eV.symm (eV b)) ↔ W₀.Adj a b
        simp }
  let eSym : Sym2 V ≃ Sym2 (Fin m) :=
    { toFun := Sym2.map eV
      invFun := Sym2.map eV.symm
      left_inv := fun f => by rw [Sym2.map_map]; simp
      right_inv := fun f => by rw [Sym2.map_map]; simp }
  let S₀ := OMA.P_random_cluster_connectivity_positive_correlation_R3_H1.S₀ n G L
  let S : Finset (Sym2 (Fin m)) := S₀.map eSym.toEmbedding
  let π₀ := OMA.P_random_cluster_connectivity_positive_correlation_R3_H1.π₀ n G L
  let π : Finset (Sym2 (Fin m)) → Finset (Sym2 (Fin n)) :=
    fun F => π₀ (F.map eSym.symm.toEmbedding)
  let ι : Fin n ↪ Fin m :=
    (OMA.P_random_cluster_connectivity_positive_correlation_R3_H1.rootEmb n G L).trans eV.toEmbedding
  -- Helper: membership in `W.edgeSet` (completely instance-independent!)
  have hW_mem : ∀ f, f ∈ W.edgeSet ↔ f ∈ W₀.edgeFinset.map eSym.toEmbedding := by
    intro f
    simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    induction f using Sym2.ind with | _ a b =>
    constructor
    · intro hab
      refine ⟨s(eV.symm a, eV.symm b), SimpleGraph.mem_edgeFinset.mpr hab, ?_⟩
      simp [eSym]
    · rintro ⟨f0, hf0, hfeq⟩
      induction f0 using Sym2.ind with | _ x y =>
      rw [← hfeq]
      change W₀.Adj (eV.symm (eV x)) (eV.symm (eV y))
      simpa using SimpleGraph.mem_edgeFinset.mp hf0
  -- Helper: for any `F : Finset (Sym2 (Fin m))`, `spanningGraph (F.map eSym.symm)` is iso to `spanningGraph F` via `eV`
  let hspan_iso : ∀ F : Finset (Sym2 (Fin m)),
      OMA.S_random_cluster_connectivity_positive_correlation.spanningGraph (F.map eSym.symm.toEmbedding) ≃g
      OMA.S_random_cluster_connectivity_positive_correlation.spanningGraph F := fun F =>
    { toEquiv := eV
      map_rel_iff' := by
        intro a b
        simp only [OMA.S_random_cluster_connectivity_positive_correlation.spanningGraph,
          SimpleGraph.fromEdgeSet_adj, Finset.mem_coe, Finset.mem_map, Equiv.coe_toEmbedding]
        constructor
        · rintro ⟨hmem, hne⟩
          refine ⟨⟨s(eV a, eV b), hmem, ?_⟩, fun h => hne (congrArg eV h)⟩
          simp [eSym]
        · rintro ⟨⟨f, hf, hfeq⟩, hne⟩
          have hf_eq : f = s(eV a, eV b) := by
            rw [← eSym.apply_symm_apply f, hfeq]
            simp [eSym]
          exact ⟨hf_eq ▸ hf, fun h => hne (eV.injective h)⟩ }
  refine ⟨m, W, ι, S, π, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Subcubic
    intro v
    have hcard : Nat.card {u // W.Adj v u} = Nat.card {u // W₀.Adj (eV.symm v) u} := by
      refine Nat.card_congr
        { toFun := fun ⟨u, hu⟩ => ⟨eV.symm u, φ.map_rel_iff.mp (by simpa [φ] using hu)⟩
          invFun := fun ⟨u, hu⟩ => ⟨eV u, by simpa [φ] using φ.map_rel_iff.mpr hu⟩
          left_inv := fun ⟨u, _⟩ => by simp
          right_inv := fun ⟨u, _⟩ => by simp }
    rw [hcard]
    exact OMA.P_random_cluster_connectivity_positive_correlation_R3_H1.W₀_subcubic n G g L hL (eV.symm v)
  · -- Bipartite
    obtain ⟨b0, hb0⟩ := OMA.P_random_cluster_connectivity_positive_correlation_R3_H1.W₀_bipartite n G g L hL
    refine ⟨fun v => b0 (eV.symm v), fun u v huv => ?_⟩
    exact hb0 (eV.symm u) (eV.symm v) (φ.map_rel_iff.mp (by simpa [φ] using huv))
  · -- Girth ≥ g
    intro v p hp
    let p0 : W₀.Walk (eV.symm v) (eV.symm v) := p.map φ.symm.toHom
    have hp0 : p0.IsCycle := hp.map φ.symm.injective
    have hlen : p0.length = p.length := SimpleGraph.Walk.length_map _ _
    rw [← hlen]
    exact OMA.P_random_cluster_connectivity_positive_correlation_R3_H1.W₀_girth n G g L hL (eV.symm v) p0 hp0
  · -- S ⊆ W.edgeFinset
    intro f hf
    rw [SimpleGraph.mem_edgeFinset, hW_mem]
    rcases Finset.mem_map.mp hf with ⟨f0, hf0, rfl⟩
    refine Finset.mem_map.mpr ⟨f0, ?_, rfl⟩
    rw [OMA.P_random_cluster_connectivity_positive_correlation_R3_H1.edgeFinset_W₀]
    exact Finset.mem_union_left _ hf0
  · -- S.card ≤ 2 * n * n
    rw [Finset.card_map, OMA.P_random_cluster_connectivity_positive_correlation_R3_H1.card_S₀]
  · -- Connectivity + cycle-rank for every F ⊆ W.edgeFinset with S ⊆ F
    intro F hFW hSF
    let F0 := F.map eSym.symm.toEmbedding
    have hF0W : F0 ⊆ W₀.edgeFinset := by
      intro f hf
      rcases Finset.mem_map.mp hf with ⟨f', hf', rfl⟩
      have hf'W := (hW_mem f').mp (SimpleGraph.mem_edgeFinset.mp (hFW hf'))
      rcases Finset.mem_map.mp hf'W with ⟨f0, hf0, hf0eq⟩
      have : eSym.symm f' = f0 := by rw [← hf0eq]; simp
      exact this ▸ hf0
    have hSF0 : S₀ ⊆ F0 := by
      intro f hf
      have hfS : eSym f ∈ S := Finset.mem_map.mpr ⟨f, hf, rfl⟩
      exact Finset.mem_map.mpr ⟨eSym f, hSF hfS, by simp⟩
    refine ⟨OMA.P_random_cluster_connectivity_positive_correlation_R3_H1.π₀_subset n G L F0, ?_, ?_⟩
    · have hcc : OMA.S_random_cluster_connectivity_positive_correlation.componentCount F =
          OMA.S_random_cluster_connectivity_positive_correlation.componentCount F0 :=
        (Nat.card_congr (hspan_iso F).connectedComponentEquiv).symm
      have hcardF : F.card = F0.card := (Finset.card_map _).symm
      rw [hcc, hcardF]
      exact OMA.P_random_cluster_connectivity_positive_correlation_R3_H1.W₀_cycle_rank n G g L hL hF0W hSF0
    · intro u v
      have hcon : OMA.S_random_cluster_connectivity_positive_correlation.connectivityEvent (ι u) (ι v) F ↔
          OMA.S_random_cluster_connectivity_positive_correlation.connectivityEvent
            (OMA.P_random_cluster_connectivity_positive_correlation_R3_H1.rootEmb n G L u)
            (OMA.P_random_cluster_connectivity_positive_correlation_R3_H1.rootEmb n G L v) F0 := by
        unfold OMA.S_random_cluster_connectivity_positive_correlation.connectivityEvent
        let hiso := hspan_iso F
        constructor
        · rintro ⟨w⟩
          exact ⟨(w.map hiso.symm.toHom).copy (by simp [hiso, hspan_iso, ι]) (by simp [hiso, hspan_iso, ι])⟩
        · rintro ⟨w⟩
          exact ⟨(w.map hiso.toHom).copy (by simp [hiso, hspan_iso, ι]) (by simp [hiso, hspan_iso, ι])⟩
      rw [hcon]
      exact OMA.P_random_cluster_connectivity_positive_correlation_R3_H1.W₀_connectivity n G g L hL hF0W hSF0 u v
  · -- Generating-function factorization
    intro A hA t _
    trans (∑ F0 ∈ W₀.edgeFinset.powerset with S₀ ⊆ F0 ∧ π₀ F0 = A, t ^ F0.card)
    · refine Finset.sum_bij'
        (fun F _ => F.map eSym.symm.toEmbedding)
        (fun F0 _ => F0.map eSym.toEmbedding)
        ?_ ?_ ?_ ?_ ?_
      · intro F hF
        simp only [Finset.mem_filter, Finset.mem_powerset] at hF ⊢
        refine ⟨?_, ?_, hF.2.2⟩
        · intro f hf
          rcases Finset.mem_map.mp hf with ⟨f', hf', rfl⟩
          have hf'W := (hW_mem f').mp (SimpleGraph.mem_edgeFinset.mp (hF.1 hf'))
          rcases Finset.mem_map.mp hf'W with ⟨f0, hf0, hf0eq⟩
          have : eSym.symm f' = f0 := by rw [← hf0eq]; simp
          exact this ▸ hf0
        · intro f hf
          exact Finset.mem_map.mpr ⟨eSym f, hF.2.1 (Finset.mem_map.mpr ⟨f, hf, rfl⟩), by simp⟩
      · intro F0 hF0
        simp only [Finset.mem_filter, Finset.mem_powerset] at hF0 ⊢
        refine ⟨?_, ?_, ?_⟩
        · intro f hf
          rw [SimpleGraph.mem_edgeFinset, hW_mem]
          exact Finset.map_subset_map.mpr hF0.1 hf
        · exact Finset.map_subset_map.mpr hF0.2.1
        · dsimp [π]
          have hround : (F0.map eSym.toEmbedding).map eSym.symm.toEmbedding = F0 := by
            ext x; simp
          rw [hround]; exact hF0.2.2
      · intro F _; ext x; simp
      · intro F0 _; ext x; simp
      · intro F _; rw [Finset.card_map]
    · rw [Finset.card_map]
      convert OMA.P_random_cluster_connectivity_positive_correlation_R3_H1.W₀_sum_pow n G g L hL A hA t using 1
