import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
import Mathlib.Algebra.Ring.Parity
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Combinatorics.SimpleGraph.Tutte
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.Perm.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic
import Mathlib.Tactic.FinCases
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Sym.Sym2
import Mathlib.Data.Finset.Card
/-!
# Connected triangle-free cubic graphs of order 16

Every connected triangle-free cubic graph on 16 vertices either admits a Tait
3-edge-coloring or contains a cycle-separating edge cut of size at most 3.
If no small cycle-separating cut exists, the graph is bridgeless, hence admits a
2-factor by Tutte's theorem; any non-even-cycle 2-factor has shape `[5, 11]`,
`[7, 9]`, `[4, 5, 7]`, or `[5, 5, 6]`, each refuted by kernel-checked Tait-2-cover
and 3-cut branch-and-bound certificates.
-/

namespace H1Disconnected
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
def Native (ss : List (Finset (Sym2 V))) : Prop :=
  (∀ s ∈ ss, s ⊆ G.edgeFinset ∧ ∀ v, Even (s.filter (v ∈ ·)).card) ∧
  (∀ e ∈ G.edgeFinset, ∃ s ∈ ss, e ∈ s)

end H1Disconnected

namespace H1Dispatch
open SimpleGraph Finset

structure FactorRing {V : Type*} (F : SimpleGraph V) where
  root : V
  walk : F.Walk root root
  cyclic : walk.IsCycle

abbrev FactorRing.len {V : Type*} {F : SimpleGraph V} (p : FactorRing F) := p.walk.length
abbrev FactorRing.verts {V : Type*} {F : SimpleGraph V} (p : FactorRing F) := p.walk.toSubgraph.verts

def NoTwoEven {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ¬ ∃ S T : Finset (Sym2 V), S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧ S ∪ T = G.edgeFinset ∧
    (∀ v, Even (S.filter (v ∈ ·)).card) ∧ (∀ v, Even (T.filter (v ∈ ·)).card)

abbrev NativeCover {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ ss, H1Disconnected.Native G ss ∧ 5 * (ss.map Finset.card).sum ≤ 7 * G.edgeFinset.card

end H1Dispatch

namespace H1Prefix.CycleIndex

open SimpleGraph

def polygonSucc {n : Nat} (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ (by have h := i.isLt; omega)⟩

def cycleVertex {V : Type*} {G : SimpleGraph V} {u : V}
    (p : G.Walk u u) (hc : p.IsCycle) : Fin p.length ↪ V where
  toFun i := p.getVert i.val
  inj' := by
    intro i j h
    apply Fin.ext
    apply hc.getVert_injOn'
    · change i.val ≤ p.length - 1
      have hi := i.isLt
      omega
    · change j.val ≤ p.length - 1
      have hj := j.isLt
      omega
    · exact h

theorem cycleVertex_range {V : Type*} {G : SimpleGraph V} {u : V}
    (p : G.Walk u u) (hc : p.IsCycle) :
    Set.range (cycleVertex p hc) = p.toSubgraph.verts := by
  ext v
  rw [Walk.mem_verts_toSubgraph]
  constructor
  · rintro ⟨i, rfl⟩
    exact Walk.getVert_mem_support p _
  · intro hv
    obtain ⟨i, hi, hb⟩ := Walk.mem_support_iff_exists_getVert.mp hv
    by_cases h : i < p.length
    · exact ⟨⟨i, h⟩, hi⟩
    · have hei : i = p.length := by omega
      have hn := hc.three_le_length
      refine ⟨⟨0, by omega⟩, ?_⟩
      change p.getVert 0 = v
      simpa [hei, Walk.getVert_length, Walk.getVert_zero] using hi

private theorem cycleVertex_succ {V : Type*} {G : SimpleGraph V} {u : V}
    (p : G.Walk u u) (hc : p.IsCycle) (i : Fin p.length) :
    cycleVertex p hc (polygonSucc i) = p.getVert (i.val + 1) := by
  change p.getVert ((i.val + 1) % p.length) = p.getVert (i.val + 1)
  by_cases h : i.val + 1 < p.length
  · rw [Nat.mod_eq_of_lt h]
  · have hi := i.isLt
    have he : i.val + 1 = p.length := by omega
    simp [he, Walk.getVert_length, Walk.getVert_zero]

theorem cycleVertex_adj {V : Type*} {G : SimpleGraph V} {u : V}
    (p : G.Walk u u) (hc : p.IsCycle) (i j : Fin p.length) :
    p.toSubgraph.Adj (cycleVertex p hc i) (cycleVertex p hc j) ↔
      j = polygonSucc i ∨ i = polygonSucc j := by
  constructor
  · intro h
    obtain ⟨k, he, hk⟩ := p.toSubgraph_adj_iff.mp h
    let a : Fin p.length := ⟨k, hk⟩
    change s(cycleVertex p hc a, p.getVert (a.val + 1)) =
      s(cycleVertex p hc i, cycleVertex p hc j) at he
    rw [← cycleVertex_succ p hc a, Sym2.eq_iff] at he
    rcases he with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · have ha := (cycleVertex p hc).injective h1
      have hb := (cycleVertex p hc).injective h2
      exact Or.inl (hb.symm.trans (congrArg polygonSucc ha))
    · have ha := (cycleVertex p hc).injective h1
      have hb := (cycleVertex p hc).injective h2
      exact Or.inr (hb.symm.trans (congrArg polygonSucc ha))
  · rintro (h | h)
    · rw [h, cycleVertex_succ p hc i]
      exact p.toSubgraph_adj_getVert i.isLt
    · rw [h, cycleVertex_succ p hc j]
      exact (p.toSubgraph_adj_getVert j.isLt).symm

theorem orderedPentagon {V : Type*} {G : SimpleGraph V} {u : V}
    (p : G.Walk u u) (hc : p.IsCycle) (hl : p.length = 5) :
    ∃ f : Fin 5 ↪ V, Set.range f = p.toSubgraph.verts ∧
      ∀ i j, p.toSubgraph.Adj (f i) (f j) ↔ j = i + 1 ∨ i = j + 1 := by
  let e : Fin 5 ≃ Fin p.length := finCongr hl.symm
  let f : Fin 5 ↪ V := e.toEmbedding.trans (cycleVertex p hc)
  refine ⟨f, ?_, ?_⟩
  · rw [← cycleVertex_range p hc]
    ext v
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨e i, rfl⟩
    · rintro ⟨i, rfl⟩
      obtain ⟨j, rfl⟩ := e.surjective i
      exact ⟨j, rfl⟩
  · intro i j
    have hs (a : Fin 5) : polygonSucc (e a) = e (a+1) := by
      apply Fin.ext
      change (a.val+1) % p.length = (a+1).val
      rw [hl]
      simp [Fin.val_add]
    change p.toSubgraph.Adj (cycleVertex p hc (e i)) (cycleVertex p hc (e j)) ↔ _
    rw [cycleVertex_adj, hs i, hs j, e.injective.eq_iff, e.injective.eq_iff]

end H1Prefix.CycleIndex

namespace H1Prefix.FourSevenSeven
open Finset SimpleGraph
noncomputable def supportCut {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V) : Finset (Sym2 V) := by
  classical
  exact G.edgeFinset.filter fun e => ∃ a b : V, e = s(a,b) ∧ a ∈ S ∧ b ∉ S

def noSmallCyclicCut {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ S : Set V, (∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.toSubgraph.verts ⊆ S) →
    (∃ (v : V) (q : G.Walk v v), q.IsCycle ∧ q.toSubgraph.verts ⊆ Sᶜ) →
    4 ≤ (supportCut G S).card

end H1Prefix.FourSevenSeven


namespace H1Dispatch

def boundedParts : Nat → Nat → Nat → List (List Nat)
  | 0, _, _ => [[]]
  | fuel+1, lo, budget => [] :: ((List.range (budget+1)).filter (fun k => decide (lo ≤ k))).flatMap
      (fun k => (boundedParts fuel k (budget-k)).map (k :: ·))

theorem boundedParts_complete (fuel lo b : Nat) (p : List Nat)
    (hf : p.length ≤ fuel) (hs : p.sum ≤ b) (hlo : ∀ k ∈ p, lo ≤ k)
    (hp : p.Pairwise (· ≤ ·)) : p ∈ boundedParts fuel lo b := by
  induction fuel generalizing lo b p with
  | zero =>
    have h : p = [] := List.length_eq_zero_iff.mp (by omega)
    simp [h,boundedParts]
  | succ f ih =>
    cases p with
    | nil => simp [boundedParts]
    | cons k p =>
      have hk : lo ≤ k := hlo k (by simp)
      have hsum : k + p.sum ≤ b := hs
      have hf' : p.length ≤ f := by simpa using hf
      have hs' : p.sum ≤ b-k := by omega
      obtain ⟨hkl,hp'⟩ := List.pairwise_cons.mp hp
      have hi := ih k (b-k) p hf' hs' hkl hp'
      apply List.mem_cons_of_mem
      apply List.mem_flatMap.mpr
      exact ⟨k,List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),by simpa using hk⟩,
        List.mem_map.mpr ⟨p,hi,rfl⟩⟩

def potentialH1Parts : List (List Nat) :=
  (boundedParts 4 4 18).filter (fun p =>
    decide (p.sum % 2 = 0 ∧ 2 ≤ (p.filter (fun k => k%2==1)).length))

def shapeTable : List (List Nat) :=
  [[4,4,5,5],[4,5,5],[4,5,7],[4,5,9],[4,7,7],
   [5,5],[5,5,6],[5,5,8],[5,6,7],[5,7],[5,9],[5,11],[5,13],
   [7,7],[7,9],[7,11],[9,9]]

theorem potentialH1Parts_eq : potentialH1Parts = shapeTable := by decide +kernel

theorem sum_at_least_of_each (l : List Nat) (k : Nat) (h : ∀ x ∈ l, k ≤ x) :
    k*l.length ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := h a (by simp)
    have hi := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.length_cons,Nat.mul_add,Nat.mul_one,List.sum_cons]
    omega

theorem triangleFree_h1_shapes (p : List Nat) (hs : p.sum ≤ 18) (he : p.sum % 2 = 0)
    (hk : ∀ k ∈ p, 4 ≤ k) (hn : 2 ≤ (p.filter (fun k => k%2==1)).length)
    (hp : p.Pairwise (· ≤ ·)) : p ∈ shapeTable := by
  rw [← potentialH1Parts_eq]
  have hlen : p.length ≤ 4 := by have hh := sum_at_least_of_each p 4 hk; omega
  exact List.mem_filter.mpr ⟨boundedParts_complete 4 4 18 p hlen hs hk hp,by simp [he,hn]⟩

theorem dispatch_shape {P : List Nat → Prop} (p : List Nat) (hs : p.sum ≤ 18)
    (he : p.sum % 2 = 0) (hk : ∀ k ∈ p, 4 ≤ k)
    (hn : 2 ≤ (p.filter (fun k => k%2==1)).length)
    (hp : p.Pairwise (· ≤ ·)) (branches : ∀ s ∈ shapeTable, P s) : P p :=
  branches p (triangleFree_h1_shapes p hs he hk hn hp)

end H1Dispatch




namespace H1CoreFactorComponents
open SimpleGraph

/-- Ambient vertices really split as disjoint exhaustive component supports. -/
def componentsEquiv {V : Type*} (R : SimpleGraph V) :
    (Σ c : R.ConnectedComponent, c.supp) ≃ V where
  toFun C := C.2.1
  invFun v := ⟨R.connectedComponentMk v,⟨v,(ConnectedComponent.mem_supp_iff _ _).mpr rfl⟩⟩
  left_inv := by
    rintro ⟨c,v,hv⟩
    have he := (c.mem_supp_iff v).mp hv
    subst c
    rfl
  right_inv _ := rfl

theorem component_card_sum {V : Type*} [Fintype V] [DecidableEq V]
    (R : SimpleGraph V) [DecidableRel R.Adj] [Fintype R.ConnectedComponent] :
    (∑ c : R.ConnectedComponent, Nat.card c.supp) = Fintype.card V := by
  classical
  let (c : R.ConnectedComponent) : Fintype c.supp := Fintype.ofFinite _
  simp_rw [Nat.card_eq_fintype_card]
  rw [← Fintype.card_sigma]
  exact Fintype.card_congr (componentsEquiv R)

end H1CoreFactorComponents

namespace H1Dispatch
open SimpleGraph Finset

theorem core_cubic_order_at_h1 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hc : ∀ v, G.degree v = 3)
    (hs : G.edgeFinset.card < 30) :
    Fintype.card V ≤ 18 ∧ Fintype.card V % 2 = 0 := by
  have hf : 2 * G.edgeFinset.card = 3 * Fintype.card V := by
    rw [← G.sum_degrees_eq_twice_card_edges]
    simp [hc,Nat.mul_comm]
  omega

theorem core_triangle_free_factor_ring_min {V : Type*} (G F : SimpleGraph V)
    (hFG : F ≤ G) (hf : G.CliqueFree 3) {u : V}
    (p : F.Walk u u) (hp : p.IsCycle) : 4 ≤ p.length := by
  have h3 := hp.three_le_length
  by_contra! h
  have hlen : p.length = 3 := by omega
  obtain ⟨s,hs⟩ := (is3Clique_iff_exists_cycle_length_three (G := F)).mpr ⟨u,p,hp,hlen⟩
  exact hf s (hs.mono hFG)

theorem core_odd_rings_count_mod_two (p : List Nat) :
    (p.filter (fun k => k%2==1)).length % 2 = p.sum % 2 := by
  induction p with
  | nil => rfl
  | cons n p ih =>
    simp only [List.filter_cons,List.sum_cons]
    by_cases h : n%2=1
    · simp only [h,beq_self_eq_true,if_true,List.length_cons]
      omega
    · have h0 : n%2=0 := by omega
      simp [h0]
      omega

theorem core_min_two_odd_rings (p : List Nat) (he : p.sum%2=0)
    (ho : ∃ n ∈ p, n%2=1) : 2 ≤ (p.filter (fun k => k%2==1)).length := by
  obtain ⟨n,hn,hmod⟩ := ho
  have hmem : n ∈ p.filter (fun k => k%2==1) := List.mem_filter.mpr ⟨hn,by simp [hmod]⟩
  have hne : p.filter (fun k => k%2==1) ≠ [] := by intro h; simp [h] at hmem
  have hlen := List.length_pos_iff.mpr hne
  have hpar := core_odd_rings_count_mod_two p
  omega

theorem core_cubic_factor_to_mate {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hc : ∀ v, G.degree v = 3)
    (J : Finset (Sym2 V)) (hJ : J ⊆ G.edgeFinset) (h2 : ∀ v, (J.filter (v∈·)).card = 2) :
    ∃ (F : SimpleGraph V) (mate : V → V), F ≤ G ∧
      (∀ a, (F.neighborSet a).ncard = 2) ∧ Function.Involutive mate ∧
      (∀ a, mate a ≠ a) ∧ (∀ a, ¬ F.Adj a (mate a)) ∧
      ∀ a b, G.Adj a b ↔ F.Adj a b ∨ mate a = b := by
  classical
  let F := fromEdgeSet (J : Set (Sym2 V))
  let K := fromEdgeSet ((G.edgeFinset \ J : Finset (Sym2 V)) : Set (Sym2 V))
  have sf (a b : V) : F.Adj a b ↔ s(a,b) ∈ J := by
    rw [fromEdgeSet_adj]
    exact ⟨And.left,fun h => ⟨h,(mem_edgeFinset.mp (hJ h)).ne⟩⟩
  have sk (a b : V) : K.Adj a b ↔ G.Adj a b ∧ ¬ F.Adj a b := by
    rw [fromEdgeSet_adj]
    simp only [Finset.mem_coe,Finset.mem_sdiff,mem_edgeFinset,sf]
    exact ⟨And.left,fun h => ⟨h,h.1.ne⟩⟩
  have hFL : F ≤ G := fun a b hab => mem_edgeFinset.mp (hJ ((sf a b).mp hab))
  have hF : F.edgeFinset = J := by
    ext e
    induction e using Sym2.inductionOn with
    | hf a b => exact mem_edgeFinset.trans (sf a b)
  have hK : K.edgeFinset = G.edgeFinset \ J := by
    ext e
    induction e using Sym2.inductionOn with
    | hf a b => simp [sk,sf]
  have hFdeg (v : V) : F.degree v = 2 := by
    rw [← card_incidenceFinset_eq_degree,incidenceFinset_eq_filter,hF]
    exact h2 v
  have hKdeg (v : V) : K.degree v = 1 := by
    have hfilt : ((G.edgeFinset \ J).filter (v∈·)) =
        G.edgeFinset.filter (v∈·) \ J.filter (v∈·) := by ext e; simp [Finset.mem_sdiff]; tauto
    rw [← card_incidenceFinset_eq_degree,incidenceFinset_eq_filter,hK,hfilt]
    have hsub : J.filter (v∈·) ⊆ G.edgeFinset.filter (v∈·) := filter_subset_filter _ hJ
    rw [card_sdiff_of_subset hsub,h2 v,← incidenceFinset_eq_filter,card_incidenceFinset_eq_degree,hc v]
  have huniq (a : V) : ∃ b, K.Adj a b ∧ ∀ c, K.Adj a c → c = b := by
    have hh : (K.neighborFinset a).card = 1 := by rw [card_neighborFinset_eq_degree,hKdeg]
    obtain ⟨b,hb⟩ := card_eq_one.mp hh
    exact ⟨b,by rw [← mem_neighborFinset,hb]; simp,
      fun c hc => by simpa [hb] using ((mem_neighborFinset K a c).mpr hc : c ∈ K.neighborFinset a)⟩
  choose mate hm hu using huniq
  have hfN (v : V) : (F.neighborSet v).ncard = 2 := by
    rw [← F.coe_neighborFinset v,Set.ncard_coe_finset,card_neighborFinset_eq_degree,hFdeg v]
  refine ⟨F,mate,hFL,hfN,fun v => (hu _ _ (hm v).symm).symm,
    fun a => (hm a).ne.symm,fun a => ((sk a _).mp (hm a)).2,?_⟩
  intro a b
  constructor
  · intro h
    by_cases hr : F.Adj a b
    · exact Or.inl hr
    · exact Or.inr (hu _ _ ((sk a b).mpr ⟨h,hr⟩)).symm
  · rintro (h | h)
    · exact hFL h
    · exact ((sk a b).mp (h ▸ hm a)).1

end H1Dispatch

namespace H1Dispatch
open SimpleGraph Finset

theorem core_component_ring {V : Type*} [Fintype V] [DecidableEq V] (F : SimpleGraph V)
    (hF : ∀ a, (F.neighborSet a).ncard = 2) (c : F.ConnectedComponent) :
    ∃ r : FactorRing F, r.verts = c.supp ∧ r.len = Nat.card c.supp := by
  classical
  let : Fintype c.supp := Fintype.ofFinite _
  obtain ⟨v,hv⟩ := c.nonempty_supp
  have hcyc : F.IsCycles := fun _ _ => hF _
  have hn : (F.neighborSet v).Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by rw [hF]; decide)
  obtain ⟨p,hp,hs⟩ := hcyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp hv hn
  have hsame : p.support.tail.toFinset = c.supp.toFinset := by
    ext a
    rw [List.mem_toFinset,Set.mem_toFinset,← hs,Walk.mem_verts_toSubgraph,← p.cons_tail_support]
    constructor
    · exact List.mem_cons_of_mem _
    · intro ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact p.end_mem_tail_support hp.not_nil
      · exact ha
  have hcard := congrArg Finset.card hsame
  rw [List.toFinset_card_of_nodup hp.support_nodup,Set.toFinset_card,List.length_tail,p.length_support,
    Nat.add_sub_cancel,← Nat.card_eq_fintype_card] at hcard
  exact ⟨⟨v,p,hp⟩,hs,hcard⟩

theorem core_sorted_factor_rings {V : Type*} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) (hF : ∀ a, (F.neighborSet a).ncard = 2) :
    ∃ rs : List (FactorRing F),
      rs.Pairwise (fun a b => Disjoint a.verts b.verts) ∧
      (∀ v, ∃ p ∈ rs, v ∈ p.verts) ∧
      (rs.map FactorRing.len).Pairwise (· ≤ ·) ∧
      (rs.map FactorRing.len).sum = Fintype.card V := by
  classical
  let : Fintype F.ConnectedComponent := Fintype.ofFinite _
  let : DecidableRel F.Adj := Classical.decRel _
  choose r hs hn using core_component_ring F hF
  let cs : List F.ConnectedComponent := univ.toList
  let le : F.ConnectedComponent → F.ConnectedComponent → Bool :=
    fun a b => decide ((r a).len ≤ (r b).len)
  let ord := cs.mergeSort le
  have hperm : ord.Perm cs := List.mergeSort_perm _ _
  have hd : ord.Nodup := hperm.nodup_iff.mpr (Finset.nodup_toList _)
  have hsort : ord.Pairwise (fun a b => (r a).len ≤ (r b).len) := by
    have ht : ∀ a b c, le a b → le b c → le a c := by
      intro a b c h1 h2
      simp only [le,decide_eq_true_eq] at h1 h2 ⊢
      exact h1.trans h2
    have hh : ∀ a b, le a b || le b a := by
      intro a b
      simp only [le,Bool.or_eq_true,decide_eq_true_eq]
      omega
    simpa [ord,le] using List.pairwise_mergeSort ht hh cs
  refine ⟨ord.map r,?_,?_,?_,?_⟩
  · apply List.pairwise_map.mpr
    exact hd.imp (fun {a b} hab => by
      rw [hs,hs]
      exact F.pairwise_disjoint_supp_connectedComponent hab)
  · intro v
    let c := F.connectedComponentMk v
    have hm : c ∈ ord := hperm.mem_iff.mpr (by simp [cs])
    exact ⟨r c,List.mem_map.mpr ⟨c,hm,rfl⟩,(hs c).symm ▸ (c.mem_supp_iff v).mpr rfl⟩
  · rw [List.map_map]
    exact List.pairwise_map.mpr hsort
  · rw [List.map_map]
    have hm := (hperm.map (FactorRing.len ∘ r)).sum_eq
    rw [hm]
    simpa [cs,Function.comp_def,Finset.sum_map_toList,hn] using (H1CoreFactorComponents.component_card_sum F)

end H1Dispatch


namespace H1Dispatch
open SimpleGraph Finset

/-- The output's case list is literally the list of actual walks, not a
    separately selected graph model, and all graph-facing common inputs are supplied. -/
theorem core_actual_factor_dispatch_data {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hc : ∀ v, G.degree v = 3)
    (hs : G.edgeFinset.card < 30) (htri : G.CliqueFree 3)
    (J : Finset (Sym2 V)) (hJ : J ⊆ G.edgeFinset)
    (h2 : ∀ v, (J.filter (v∈·)).card = 2) :
    ∃ (F : SimpleGraph V) (mate : V → V) (rs : List (FactorRing F)),
      F ≤ G ∧
      (∀ a, (F.neighborSet a).ncard = 2) ∧ Function.Involutive mate ∧
      (∀ a, mate a ≠ a) ∧ (∀ a, ¬ F.Adj a (mate a)) ∧
      (∀ a b, G.Adj a b ↔ F.Adj a b ∨ mate a = b) ∧
      rs.Pairwise (fun a b => Disjoint a.verts b.verts) ∧
      (∀ v, ∃ p ∈ rs, v ∈ p.verts) ∧
      ((∀ p ∈ rs, p.len%2=0) ∨ (rs.map FactorRing.len) ∈ shapeTable) := by
  obtain ⟨F,mate,hFG,hF,hmi,hmn,hsep,hmate⟩ := core_cubic_factor_to_mate G hc J hJ h2
  obtain ⟨rs,hdis,hcov,hsort,hsum⟩ := core_sorted_factor_rings F hF
  obtain ⟨hV,heV⟩ := core_cubic_order_at_h1 G hc hs
  refine ⟨F,mate,rs,hFG,hF,hmi,hmn,hsep,hmate,hdis,hcov,?_⟩
  by_cases he : ∀ p ∈ rs, p.len%2=0
  · exact Or.inl he
  · right
    push Not at he
    obtain ⟨q,hq,hodd⟩ := he
    have ho : ∃ n ∈ rs.map FactorRing.len, n%2=1 :=
      ⟨q.len,List.mem_map.mpr ⟨q,hq,rfl⟩,by omega⟩
    have hev : (rs.map FactorRing.len).sum%2=0 := hsum ▸ heV
    refine triangleFree_h1_shapes _ (hsum ▸ hV) hev ?_ (core_min_two_odd_rings _ hev ho) hsort
    intro n hn
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hn
    exact core_triangle_free_factor_ring_min G F hFG htri p.walk p.cyclic

end H1Dispatch

namespace H1Dispatch
open SimpleGraph Finset

def core_TwoActualRows {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ S T : Finset (Sym2 V), S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧
    S ∪ T = G.edgeFinset ∧ (∀ v, Even (S.filter (v∈·)).card) ∧
    (∀ v, Even (T.filter (v∈·)).card)


end H1Dispatch



namespace H1Dispatch
open SimpleGraph Finset H1Prefix.CycleIndex

private def alternatingPair {n : Nat} (hn : n%2=0) (i : Fin n) : Fin n :=
  ⟨if i.val%2=0 then i.val+1 else i.val-1, by
    have hi := i.isLt
    split <;> omega⟩

private theorem alternatingPair_involutive {n : Nat} (hn : n%2=0) :
    Function.Involutive (alternatingPair hn) := by
  intro i
  apply Fin.ext
  change (if ((alternatingPair hn i).val)%2=0 then (alternatingPair hn i).val+1
    else (alternatingPair hn i).val-1)=i.val
  by_cases he : i.val%2=0
  · have hodd : (i.val+1)%2≠0 := by omega
    simp [alternatingPair,he,hodd]
  · have heven : (i.val-1)%2=0 := by omega
    simp only [alternatingPair,he,if_false,heven,if_true]
    omega

private theorem alternatingPair_neighbor {n : Nat} (hn : n%2=0) (i : Fin n) :
    alternatingPair hn i = polygonSucc i ∨ i = polygonSucc (alternatingPair hn i) := by
  by_cases he : i.val%2=0
  · left
    apply Fin.ext
    have hh : i.val+1<n := by have hi := i.isLt; omega
    simp [alternatingPair,polygonSucc,he,Nat.mod_eq_of_lt hh]
  · right
    apply Fin.ext
    have h : i.val-1+1=i.val := by omega
    simp [alternatingPair,polygonSucc,he,h,Nat.mod_eq_of_lt i.isLt]

theorem core_actual_all_even_factor_two_rows {V : Type} [Fintype V] [DecidableEq V]
    (G F : SimpleGraph V) [DecidableRel G.Adj] (m : V → V)
    (_hmi : Function.Involutive m) (_hmn : ∀ v, m v≠v)
    (hsep : ∀ v, ¬ F.Adj v (m v)) (hAdj : ∀ a b, G.Adj a b ↔ F.Adj a b ∨ m a=b)
    (rs : List (FactorRing F)) (hdis : rs.Pairwise (fun a b => Disjoint a.verts b.verts))
    (hcov : ∀ v, ∃ r∈rs, v∈r.verts) (hF : ∀ v, (F.neighborSet v).ncard=2)
    (hEven : ∀ r∈rs, 4≤r.len ∧ r.len%2=0) : core_TwoActualRows G := by
  classical
  let : DecidableRel F.Adj := Classical.decRel _
  have hFG : F ≤ G := fun a b h => (hAdj a b).mpr (Or.inl h)
  have df (v : V) : F.degree v=2 := by
    rw [← card_neighborFinset_eq_degree]
    change (F.neighborSet v).toFinset.card=2
    rw [← Set.ncard_eq_toFinset_card',hF]
  have dg (v : V) : G.degree v=3 := by
    have hg : G.neighborFinset v = insert (m v) (F.neighborFinset v) := by
      ext a
      rw [mem_neighborFinset,mem_insert,mem_neighborFinset,hAdj]
      tauto
    have hd : m v∉F.neighborFinset v := fun h => hsep v ((mem_neighborFinset _ _ _).mp h)
    rw [← card_neighborFinset_eq_degree,hg,card_insert_of_notMem hd,card_neighborFinset_eq_degree,df]
  have sameRing (a b : FactorRing F) (ha : a∈rs) (hb : b∈rs) {v : V}
      (hva : v∈a.verts) (hvb : v∈b.verts) : a=b := by
    clear hcov hEven
    induction rs with
    | nil => simp at ha
    | cons r rs ih =>
      obtain ⟨head,tail⟩ := List.pairwise_cons.mp hdis
      rcases List.mem_cons.mp ha with rfl|haTail
      · rcases List.mem_cons.mp hb with rfl|hbTail
        · rfl
        · exact False.elim ((Set.disjoint_left.mp (head _ hbTail)) hva hvb)
      · rcases List.mem_cons.mp hb with rfl|hbTail
        · exact False.elim ((Set.disjoint_left.mp (head _ haTail)) hvb hva)
        · exact ih tail haTail hbTail
  let atVertex (r : FactorRing F) := cycleVertex r.walk r.cyclic
  have rmem (r : FactorRing F) (i : Fin r.len) : atVertex r i∈r.verts := by
    change atVertex r i ∈ r.walk.toSubgraph.verts
    rw [← cycleVertex_range r.walk r.cyclic]
    exact ⟨i,rfl⟩
  let rel (a b : V) := ∃ r, ∃ hr : r∈rs, ∃ i : Fin r.len,
    atVertex r i=a ∧ atVertex r (alternatingPair (hEven r hr).2 i)=b
  let M : F.Subgraph :=
    { verts := Set.univ
      Adj := rel
      adj_sub := by
        intro a b h
        obtain ⟨r,hr,i,rfl,rfl⟩ := h
        exact ((cycleVertex_adj r.walk r.cyclic i _).mpr
          (alternatingPair_neighbor (hEven r hr).2 i)).adj_sub
      edge_vert := fun _ => Set.mem_univ _
      symm := ⟨by
        intro a b h
        obtain ⟨r,hr,i,rfl,rfl⟩ := h
        exact ⟨r,hr,alternatingPair (hEven r hr).2 i,rfl,
          congrArg (atVertex r) (alternatingPair_involutive (hEven r hr).2 i)⟩⟩ }
  have hM : M.IsPerfectMatching := by
    apply Subgraph.isPerfectMatching_iff.mpr
    intro a
    obtain ⟨r,hr,ha⟩ := hcov a
    change a∈r.walk.toSubgraph.verts at ha
    rw [← cycleVertex_range r.walk r.cyclic] at ha
    obtain ⟨i,rfl⟩ := ha
    refine ⟨atVertex r (alternatingPair (hEven r hr).2 i),⟨r,hr,i,rfl,rfl⟩,?_⟩
    intro b hb
    obtain ⟨r',hr',j,hj,hbj⟩ := hb
    have eqr : r' = r := sameRing r' r hr' hr (hj ▸ rmem r' j) (rmem r i)
    subst r'
    have e := (atVertex r).injective hj
    subst j
    exact hbj.symm
  let K := M.spanningCoe
  let A := K.edgeFinset
  let S := F.edgeFinset
  let D := S \ A
  let T := G.edgeFinset \ D
  have hA : A⊆S := edgeFinset_mono M.spanningCoe_le
  have hS : S⊆G.edgeFinset := edgeFinset_mono hFG
  have hD : D⊆G.edgeFinset := sdiff_subset.trans hS
  have ds (X Y : Finset (Sym2 V)) (v : V) :
      (X\Y).filter (v∈·) = X.filter (v∈·) \ Y.filter (v∈·) := by
    ext e
    simp only [mem_filter,mem_sdiff]
    tauto
  have cs (v : V) : (S.filter (v∈·)).card=2 := by
    rw [← incidenceFinset_eq_filter,card_incidenceFinset_eq_degree,df]
  have ca (v : V) : (A.filter (v∈·)).card=1 := by
    rw [← incidenceFinset_eq_filter,card_incidenceFinset_eq_degree]
    exact SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr ((Subgraph.isPerfectMatching_iff.mp hM) v)
  have cd (v : V) : (D.filter (v∈·)).card=1 := by
    change ((S\A).filter (v∈·)).card=1
    rw [ds,card_sdiff_of_subset (filter_subset_filter _ hA),cs,ca]
  have ct (v : V) : (T.filter (v∈·)).card=2 := by
    change ((G.edgeFinset\D).filter (v∈·)).card=2
    rw [ds,card_sdiff_of_subset (filter_subset_filter _ hD),
      ← incidenceFinset_eq_filter,card_incidenceFinset_eq_degree,dg,cd]
  refine ⟨S,T,hS,sdiff_subset,?_,fun v => ⟨1,cs v⟩,fun v => ⟨1,ct v⟩⟩
  ext e
  simp only [T,D,mem_union,mem_sdiff]
  constructor
  · exact fun h => h.elim (fun hx => hS hx) And.left
  · intro he
    by_cases h : e∈S
    · exact Or.inl h
    · exact Or.inr ⟨he,fun h' => h h'.1⟩

end H1Dispatch


namespace H1Dispatch
open SimpleGraph Finset

theorem actual_factor_dispatch_no_two_even {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hc : ∀ v, G.degree v = 3)
    (hs : G.edgeFinset.card < 30) (htri : G.CliqueFree 3) (hN : NoTwoEven G)
    (J : Finset (Sym2 V)) (hJ : J ⊆ G.edgeFinset)
    (h2 : ∀ v, (J.filter (v∈·)).card = 2) :
    ∃ (F : SimpleGraph V) (mate : V → V) (rs : List (FactorRing F)),
      F ≤ G ∧
      (∀ a, (F.neighborSet a).ncard = 2) ∧ Function.Involutive mate ∧
      (∀ a, mate a ≠ a) ∧ (∀ a, ¬ F.Adj a (mate a)) ∧
      (∀ a b, G.Adj a b ↔ F.Adj a b ∨ mate a = b) ∧
      rs.Pairwise (fun a b => Disjoint a.verts b.verts) ∧
      (∀ v, ∃ p ∈ rs, v ∈ p.verts) ∧
      (rs.map FactorRing.len) ∈ shapeTable := by
  obtain ⟨F,m,rs,hFG,hF,hm,hn,hmsep,hmG,hd,hu,hshape⟩ :=
    core_actual_factor_dispatch_data G hc hs htri J hJ h2
  have hl (p : FactorRing F) (_ : p ∈ rs) : 4 ≤ p.len :=
    core_triangle_free_factor_ring_min G F hFG htri p.walk p.cyclic
  have hNotEven : ¬ (∀ p ∈ rs, p.len%2=0) := by
    intro he
    exact hN (core_actual_all_even_factor_two_rows G F m hm hn hmsep hmG rs hd hu hF
      (fun r hr => ⟨hl r hr, he r hr⟩))
  exact ⟨F,m,rs,hFG,hF,hm,hn,hmsep,hmG,hd,hu,hshape.resolve_left hNotEven⟩

end H1Dispatch


namespace H1Dispatch
open SimpleGraph Finset

theorem core_instantiate_small_factor {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hb : ∀ e ∈ G.edgeSet, ¬ G.IsBridge e)
    (hc : ∀ v, G.degree v = 3)
    (h2 : ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
      (∀ e ∈ H.edgeSet, ¬ H.IsBridge e) → (∀ v, H.degree v = 3) →
      ∀ p q, H.Adj p q →
      ∃ J : Finset (Sym2 W), J ⊆ H.edgeFinset ∧ s(p,q) ∈ J ∧ (∀ v, (J.filter (v ∈ ·)).card = 2)) :
    ∃ J : Finset (Sym2 V), J ⊆ G.edgeFinset ∧ (∀ v, (J.filter (v ∈ ·)).card = 2) := by
  classical
  let p : V := Classical.choice ‹Nonempty V›
  have hpos : 0 < (G.neighborFinset p).card := by rw [card_neighborFinset_eq_degree,hc]; decide
  obtain ⟨q,hq⟩ := Finset.card_pos.mp hpos
  obtain ⟨J,hJ,_,hJ2⟩ := h2 V G hb hc p q ((G.mem_neighborFinset p q).mp hq)
  exact ⟨J,hJ,hJ2⟩

end H1Dispatch



open Finset SimpleGraph



open Finset SimpleGraph

namespace H1ShapeProofBank.H2

private lemma walk_cross {V : Type} {G : SimpleGraph V} (S : Set V)
    {a b : V} (P : G.Walk a b) (ha : a ∈ S) (hb : b ∉ S) :
    ∃ x ∈ S, ∃ y ∉ S, s(x, y) ∈ P.edges := by
  revert ha
  induction P with
  | nil => intro h; exact (hb h).elim
  | cons h P ih =>
    rename_i u v w
    intro hu
    by_cases hv : v ∈ S
    · obtain ⟨x,hx,y,hy,he⟩ := ih hb hv
      exact ⟨x,hx,y,hy,by simp [SimpleGraph.Walk.edges_cons, he]⟩
    · exact ⟨u,hu,v,hv,by simp [SimpleGraph.Walk.edges_cons]⟩

private lemma opposite_card {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (h3 : ∀ v, G.degree v = 3) :
    ((S ×ˢ (univ \ S)).filter (fun p => G.Adj p.1 p.2)).card +
      2 * (G.induce (S : Set V)).edgeFinset.card = 3 * S.card := by
  classical
  let U := (S ×ˢ univ).filter (fun p => G.Adj p.1 p.2)
  let I := (S ×ˢ S).filter (fun p => G.Adj p.1 p.2)
  let B := (S ×ˢ (univ \ S)).filter (fun p => G.Adj p.1 p.2)
  have upart : B ∪ I = U := by
    ext p
    simp only [B,I,U,mem_union,mem_filter,mem_product,mem_sdiff,mem_univ,true_and]
    tauto
  have hdis : Disjoint B I := by
    rw [Finset.disjoint_left]
    intro p
    simp only [B,I,mem_filter,mem_product,mem_sdiff,mem_univ,true_and]
    tauto
  have ucard : U.card = 3 * S.card := by
    rw [show U = (S ×ˢ univ).filter (fun p => G.Adj p.1 p.2) by rfl, card_filter, sum_product]
    calc
      _ = ∑ x ∈ S, (G.neighborFinset x).card := by
        apply sum_congr rfl
        intro x _
        rw [← card_filter]
        congr 1
        ext y
        simp [SimpleGraph.mem_neighborFinset]
      _ = 3 * S.card := by simp [card_neighborFinset_eq_degree,h3,mul_comm]
  let J : Finset (↥(S : Set V) × ↥(S : Set V)) :=
    univ.filter (fun p => (G.induce (S : Set V)).Adj p.1 p.2)
  have icard : J.card = I.card := by
    apply Finset.card_bij (fun p _ => (p.1.val,p.2.val))
    · intro p hp
      exact mem_filter.mpr ⟨mem_product.mpr ⟨p.1.prop,p.2.prop⟩, (mem_filter.mp hp).2⟩
    · intro x hx y hy he
      exact Prod.ext (Subtype.ext (congrArg Prod.fst he)) (Subtype.ext (congrArg Prod.snd he))
    · intro p hp
      obtain ⟨hh,ha⟩ := mem_filter.mp hp
      obtain ⟨h1,h2⟩ := mem_product.mp hh
      exact ⟨(⟨p.1,h1⟩,⟨p.2,h2⟩), mem_filter.mpr ⟨mem_univ _,ha⟩,rfl⟩
  have hI : I.card = 2 * (G.induce (S : Set V)).edgeFinset.card :=
    icard.symm.trans ((G.induce (S : Set V)).two_mul_card_edgeFinset).symm
  change B.card + 2 * (G.induce (S : Set V)).edgeFinset.card = 3 * S.card
  rw [← hI, ← card_union_of_disjoint hdis, upart, ucard]

private lemma odd_boundary_three {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h3 : ∀ v, G.degree v = 3) (hb : G.IsBridgeless)
    (S : Finset V) (ho : Odd S.card) :
    3 ≤ ((S ×ˢ (univ \ S)).filter (fun p => G.Adj p.1 p.2)).card := by
  classical
  let B := (S ×ˢ (univ \ S)).filter (fun p => G.Adj p.1 p.2)
  have hB (p : V × V) : p ∈ B ↔ p.1 ∈ S ∧ p.2 ∉ S ∧ G.Adj p.1 p.2 := by
    simp [B,and_assoc]
  have hnot : B.card ≠ 1 := by
    intro hh
    obtain ⟨⟨a,b⟩,hab⟩ := card_eq_one.mp hh
    have ha := (hB (a,b)).mp (by rw [hab]; exact mem_singleton_self _)
    have hbridge : G.IsBridge s(a,b) := by
      rw [SimpleGraph.isBridge_iff_forall_walk_mem_edges]
      intro P
      obtain ⟨x,hx,y,hy,he⟩ := walk_cross (S : Set V) P ha.1 ha.2.1
      have hxy : G.Adj x y := G.mem_edgeSet.mp (P.edges_subset_edgeSet he)
      have hmem : (x,y) ∈ B := (hB _).mpr ⟨hx,hy,hxy⟩
      have heq : (x,y) = (a,b) := mem_singleton.mp (hab ▸ hmem)
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj heq
      exact he
    exact hb _ (G.mem_edgeSet.mpr ha.2.2) hbridge
  have hsum := opposite_card G S h3
  change B.card + 2 * _ = 3 * S.card at hsum
  change 3 ≤ B.card
  obtain ⟨k,hk⟩ := ho
  omega

private theorem pm_avoids {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h3 : ∀ v, G.degree v = 3) (hb : G.IsBridgeless)
    (p q : V) :
    ∃ M : (G.deleteEdges {s(p,q)}).Subgraph, M.IsPerfectMatching := by
  classical
  let H := G.deleteEdges {s(p,q)}
  change ∃ M : H.Subgraph, M.IsPerfectMatching
  rw [SimpleGraph.tutte]
  intro U hv
  let K := (⊤ : H.Subgraph).deleteVerts U
  let O := K.coe.oddComponents
  let C (c : O) : Set V := Subtype.val '' c.val.supp
  let B (c : O) : Finset (V × V) :=
    ((C c).toFinset ×ˢ (univ \ (C c).toFinset)).filter (fun p => G.Adj p.1 p.2)
  have hB (c : O) (a : V × V) : a ∈ B c ↔
      a.1 ∈ C c ∧ a.2 ∉ C c ∧ G.Adj a.1 a.2 := by
    simp [B,and_assoc]
  have cnot {c : O} {x : V} (hx : x ∈ C c) : x ∉ U := by
    obtain ⟨v,-,rfl⟩ := hx
    exact ((Set.mem_sdiff _).mp v.prop).2
  have cadj {c : O} {x y : V} (hx : x ∈ C c) (hy : y ∉ U)
      (hxy : H.Adj x y) : y ∈ C c := by
    obtain ⟨v,hv,rfl⟩ := hx
    have hyK : y ∈ K.verts := by simp [K,hy]
    let w : K.verts := ⟨y,hyK⟩
    have hh : K.coe.Adj v w := by
      change ((⊤ : H.Subgraph).deleteVerts U).Adj v.val y
      rw [Subgraph.deleteVerts_adj]
      exact ⟨by simp,cnot (c := c) ⟨v,hv,rfl⟩,by simp,hy,hxy⟩
    exact ⟨w,(ConnectedComponent.mem_supp_congr_adj c.val hh).mp hv,rfl⟩
  have lower (c : O) : 3 ≤ (B c).card := by
    apply odd_boundary_three G h3 hb
    rw [← Set.ncard_eq_toFinset_card',Set.ncard_image_of_injective _ Subtype.val_injective]
    exact c.prop
  have pairwise : Set.PairwiseDisjoint (↑(univ : Finset O)) B := by
    intro c _ d _ hcd
    change Disjoint (B c) (B d)
    rw [Finset.disjoint_left]
    intro a hc hd
    obtain ⟨v,hv,hve⟩ := ((hB c a).mp hc).1
    obtain ⟨w,hw,hwe⟩ := ((hB d a).mp hd).1
    have h : v = w := Subtype.ext (hve.trans hwe.symm)
    exact hcd (Subtype.ext (ConnectedComponent.eq_of_common_vertex hv (h ▸ hw)))
  let D : Finset (V × V) := U.toFinset.biUnion
    (fun y => (G.neighborFinset y).image (fun x => (x,y)))
  have hsub : (univ : Finset O).biUnion B ⊆ D ∪ {(p,q),(q,p)} := by
    intro a ha
    obtain ⟨c,-,hc⟩ := mem_biUnion.mp ha
    obtain ⟨hx,hy,he⟩ := (hB c a).mp hc
    by_cases hU : a.2 ∈ U
    · exact mem_union_left _ (mem_biUnion.mpr ⟨a.2,Set.mem_toFinset.mpr hU,
        mem_image.mpr ⟨a.1,(G.mem_neighborFinset _ _).mpr he.symm,Prod.eta a⟩⟩)
    · have heq : s(a.1,a.2) = s(p,q) := by
        by_contra hn
        apply hy (cadj hx hU ?_)
        rw [show H = G.deleteEdges {s(p,q)} by rfl, SimpleGraph.deleteEdges_adj]
        exact ⟨he, fun hf => hn (Set.mem_singleton_iff.mp hf)⟩
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1,h2⟩ | ⟨h1,h2⟩
      · exact mem_union_right _ (by rcases a with ⟨x,y⟩; simp_all)
      · exact mem_union_right _ (by rcases a with ⟨x,y⟩; simp_all)
  have hd : D.card ≤ 3 * U.ncard := by
    calc
      _ ≤ ∑ y ∈ U.toFinset, ((G.neighborFinset y).image (fun x => (x,y))).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ y ∈ U.toFinset, (G.neighborFinset y).card :=
        sum_le_sum (fun _ _ => card_image_le)
      _ = _ := by
        rw [sum_congr rfl (fun y _ => (card_neighborFinset_eq_degree G y).trans (h3 y))]
        rw [sum_const, smul_eq_mul, mul_comm, Set.ncard_eq_toFinset_card']
  have hpairs : ({(p,q),(q,p)} : Finset (V × V)).card ≤ 2 := by
    calc
      _ ≤ ({(q,p)} : Finset (V × V)).card + 1 := card_insert_le _ _
      _ = 2 := by simp
  have hl : 3 * Fintype.card O ≤ ((univ : Finset O).biUnion B).card := by
    rw [card_biUnion pairwise]
    simpa [mul_comm] using (sum_le_sum (s := (univ : Finset O)) (fun c _ => lower c))
  have hu : ((univ : Finset O).biUnion B).card ≤ 3 * U.ncard + 2 :=
    (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add hd hpairs))
  have ho : Fintype.card O = K.coe.oddComponents.ncard := by
    rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
  change U.ncard < K.coe.oddComponents.ncard at hv
  omega

/-- Deleting the prescribed edge leaves a perfect matching, whose complement is a 2-factor. -/
theorem main : OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro V _ _ G _ hb h3 p q hpq
  classical
  obtain ⟨M,hM⟩ := pm_avoids G h3 hb p q
  let N := M.spanningCoe
  have hNG : N ≤ G := fun _ _ h => (M.adj_sub h).1
  have hnot : s(p,q) ∉ N.edgeFinset := by
    intro he
    have h : (G.deleteEdges {s(p,q)}).Adj p q := M.adj_sub (mem_edgeFinset.mp he)
    exact ((SimpleGraph.deleteEdges_adj).mp h).2 (Set.mem_singleton _)
  refine ⟨G.edgeFinset \ N.edgeFinset,sdiff_subset,mem_sdiff.mpr ⟨mem_edgeFinset.mpr hpq,hnot⟩,?_⟩
  intro v
  have hNdeg : N.degree v = 1 := by
    apply SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr
    exact (Subgraph.isPerfectMatching_iff.mp hM) v
  have hFilt : ((G.edgeFinset \ N.edgeFinset).filter (v ∈ ·)) =
      G.edgeFinset.filter (v ∈ ·) \ N.edgeFinset.filter (v ∈ ·) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_sdiff]
    tauto
  have hSub : N.edgeFinset.filter (v ∈ ·) ⊆ G.edgeFinset.filter (v ∈ ·) := by
    intro e he
    exact mem_filter.mpr ⟨edgeFinset_mono hNG (mem_filter.mp he).1, (mem_filter.mp he).2⟩
  rw [hFilt, Finset.card_sdiff_of_subset hSub, ← incidenceFinset_eq_filter,
    ← incidenceFinset_eq_filter, card_incidenceFinset_eq_degree,
    card_incidenceFinset_eq_degree, h3, hNdeg]

end H1ShapeProofBank.H2

namespace SmallFinish
open Finset SimpleGraph H1Dispatch

theorem twoRows_tait {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hc : ∀ v, G.degree v = 3)
    (hr : core_TwoActualRows G) :
    ∃ c : Sym2 V → Fin 3, ∀ v, Set.InjOn c ↑(G.incidenceFinset v) := by
  classical
  obtain ⟨S,T,hS,hT,hST,heS,heT⟩ := hr
  let c : Sym2 V → Fin 3 := fun e => if e ∈ S then (if e ∈ T then 0 else 1) else 2
  refine ⟨c, fun v => ?_⟩
  let A := S.filter (v ∈ ·)
  let B := T.filter (v ∈ ·)
  let D := G.incidenceFinset v
  have hAD : A ⊆ D := by
    change A ⊆ G.incidenceFinset v
    rw [incidenceFinset_eq_filter]
    exact filter_subset_filter _ hS
  have hBD : B ⊆ D := by
    change B ⊆ G.incidenceFinset v
    rw [incidenceFinset_eq_filter]
    exact filter_subset_filter _ hT
  have hAB : A ∪ B = D := by
    change A ∪ B = G.incidenceFinset v
    rw [incidenceFinset_eq_filter, ← hST, Finset.filter_union]
  have hD : D.card = 3 := by rw [card_incidenceFinset_eq_degree, hc]
  have hA := card_le_card hAD
  have hB := card_le_card hBD
  obtain ⟨k,hk⟩ := heS v
  obtain ⟨l,hl⟩ := heT v
  change A.card = k+k at hk
  change B.card = l+l at hl
  have hh := Finset.card_union_add_card_inter A B
  rw [hAB,hD] at hh
  rw [hD] at hA hB
  have ha : A.card = 2 := by omega
  have hb : B.card = 2 := by omega
  have hi : (A ∩ B).card = 1 := by omega
  have ha' : (A \ B).card = 1 := by rw [Finset.card_sdiff, ha, Finset.inter_comm B A, hi]
  have hb' : (B \ A).card = 1 := by rw [Finset.card_sdiff, hb, hi]
  apply Finset.card_image_iff.mp
  change (D.image c).card = D.card
  apply le_antisymm
  · exact Finset.card_image_le
  rw [hD]
  suffices D.image c = univ by rw [this]; decide
  apply Finset.eq_univ_of_forall
  intro i
  fin_cases i
  · obtain ⟨e,he⟩ := Finset.card_pos.mp (by rw [hi]; decide)
    have heA := (Finset.mem_inter.mp he).1
    have heB := (Finset.mem_inter.mp he).2
    exact Finset.mem_image.mpr ⟨e,hAD heA,by simp [c,(Finset.mem_filter.mp heA).1,(Finset.mem_filter.mp heB).1]⟩
  · obtain ⟨e,he⟩ := Finset.card_pos.mp (by rw [ha']; decide)
    have heA := (Finset.mem_sdiff.mp he).1
    have heB := (Finset.mem_sdiff.mp he).2
    have hn : e ∉ T := fun h => heB (Finset.mem_filter.mpr ⟨h,(Finset.mem_filter.mp heA).2⟩)
    exact Finset.mem_image.mpr ⟨e,hAD heA,by simp [c,(Finset.mem_filter.mp heA).1,hn]⟩
  · obtain ⟨e,he⟩ := Finset.card_pos.mp (by rw [hb']; decide)
    have heB := (Finset.mem_sdiff.mp he).1
    have heA := (Finset.mem_sdiff.mp he).2
    have hn : e ∉ S := fun h => heA (Finset.mem_filter.mpr ⟨h,(Finset.mem_filter.mp heB).2⟩)
    exact Finset.mem_image.mpr ⟨e,hBD heB,by simp [c,hn]⟩


end SmallFinish

namespace BridgelessFromCut

open Finset SimpleGraph

lemma mem_edges_exists_getVert {V : Type*} {H : SimpleGraph V} :
    ∀ {a b : V} (q : H.Walk a b) {e : Sym2 V}, e ∈ q.edges →
      ∃ i < q.length, s(q.getVert i, q.getVert (i + 1)) = e
  | _, _, .nil, _, h => by cases h
  | _, _, .cons _ q', e, h => by
    simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at h
    rcases h with rfl | h'
    · exact ⟨0, by simp, by simp⟩
    · obtain ⟨i, hi, heq⟩ := mem_edges_exists_getVert q' h'
      exact ⟨i + 1, by simp; omega, by simpa [SimpleGraph.Walk.getVert_cons_succ] using heq⟩

lemma exists_cycle_of_min_deg_two {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (S : Set V) (u0 : V) (hu0 : u0 ∈ S)
    (hclosed : ∀ v ∈ S, ∀ w, H.Adj v w → w ∈ S)
    (hdeg2 : ∀ v ∈ S, 2 ≤ (H.neighborFinset v).card) :
    ∃ a, ∃ c : H.Walk a a, c.IsCycle ∧ c.toSubgraph.verts ⊆ S := by
  have hwalk : ∀ k : Nat,
      (∃ w ∈ S, ∃ p : H.Walk u0 w, p.IsPath ∧ p.length = k ∧ p.toSubgraph.verts ⊆ S) ∨
      (∃ a, ∃ c : H.Walk a a, c.IsCycle ∧ c.toSubgraph.verts ⊆ S) := by
    intro k
    induction k with
    | zero =>
      refine Or.inl ⟨u0, hu0, SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil, rfl, ?_⟩
      intro v hv
      simp only [SimpleGraph.Walk.mem_verts_toSubgraph, SimpleGraph.Walk.support_nil,
        List.mem_singleton] at hv
      rwa [hv]
    | succ k ih =>
      rcases ih with ⟨w, hwS, p, hp, hplen, hpS⟩ | hcyc
      · by_cases hk0 : k = 0
        · subst hk0
          have hw_eq : u0 = w := p.eq_of_length_eq_zero hplen
          subst hw_eq
          have hpos : 0 < (H.neighborFinset u0).card := by have := hdeg2 u0 hwS; omega
          obtain ⟨w', hw'⟩ := Finset.card_pos.mp hpos
          have hadj : H.Adj u0 w' := (H.mem_neighborFinset u0 w').mp hw'
          have hw'S : w' ∈ S := hclosed u0 hwS w' hadj
          refine Or.inl ⟨w', hw'S, SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil,
            SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [hadj.ne]), rfl, ?_⟩
          intro v hv
          simp only [SimpleGraph.Walk.mem_verts_toSubgraph, SimpleGraph.Walk.support_cons,
            SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl
          · exact hwS
          · exact hw'S
        · let prev : V := p.getVert (k - 1)
          have herase_pos : 0 < ((H.neighborFinset w).erase prev).card := by
            have h1 := Finset.pred_card_le_card_erase (s := H.neighborFinset w) (a := prev)
            have h2 := hdeg2 w hwS
            omega
          obtain ⟨w', hw'⟩ := Finset.card_pos.mp herase_pos
          have hw'_ne_prev : w' ≠ prev := (Finset.mem_erase.mp hw').1
          have hadj : H.Adj w w' := (H.mem_neighborFinset w w').mp (Finset.mem_erase.mp hw').2
          have hw'S : w' ∈ S := hclosed w hwS w' hadj
          by_cases hmem : w' ∈ p.support
          · right
            let q : H.Walk w' w := p.dropUntil w' hmem
            have hq_path : q.IsPath := hp.dropUntil hmem
            have hq_not_edge : s(w, w') ∉ q.edges := by
              intro hedge
              obtain ⟨i, hi, hget⟩ := mem_edges_exists_getVert q hedge
              have hnodup : q.support.Nodup := hq_path.support_nodup
              have hq_inj : ∀ a b, a ≤ q.length → b ≤ q.length → q.getVert a = q.getVert b → a = b := by
                intro a b ha hb hab
                have h1 := (q.getVert_eq_support_getElem ha).symm
                have h2 := (q.getVert_eq_support_getElem hb).symm
                have hlen := q.length_support
                have hidx := (List.nodup_iff_injective_getElem.mp hnodup)
                  (a₁ := ⟨a, by omega⟩) (a₂ := ⟨b, by omega⟩) (by simp only [h1, h2, hab])
                exact congrArg Fin.val hidx
              have hlast : q.getVert q.length = w := q.getVert_length
              rcases Sym2.eq_iff.mp hget with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · have := hq_inj i q.length (by omega) le_rfl (h1.trans hlast.symm)
                omega
              · have hi1 : i + 1 = q.length := hq_inj (i + 1) q.length (by omega) le_rfl (h2.trans hlast.symm)
                have hq_pos : 0 < q.length := by omega
                have hspec : (p.takeUntil w' hmem).append q = p := p.take_spec hmem
                have hlen_app : (p.takeUntil w' hmem).length + q.length = p.length := by
                  rw [← SimpleGraph.Walk.length_append, hspec]
                have hp_prev : p.getVert (p.length - 1) = q.getVert (q.length - 1) := by
                  have hgv := SimpleGraph.Walk.getVert_append (p.takeUntil w' hmem) q (p.length - 1)
                  rw [hspec] at hgv
                  rw [hgv, if_neg (by omega)]
                  congr 1; omega
                have hprev_eq : q.getVert i = prev := by
                  have hi_eq : i = q.length - 1 := by omega
                  rw [hi_eq, ← hp_prev, hplen]
                exact hw'_ne_prev (h1.symm.trans hprev_eq)
            refine ⟨w, SimpleGraph.Walk.cons hadj q,
              (SimpleGraph.Walk.cons_isCycle_iff q hadj).mpr ⟨hq_path, hq_not_edge⟩, ?_⟩
            intro v hv
            rw [SimpleGraph.Walk.mem_verts_toSubgraph, SimpleGraph.Walk.support_cons, List.mem_cons] at hv
            rcases hv with rfl | hvq
            · exact hwS
            · exact hpS ((SimpleGraph.Walk.mem_verts_toSubgraph p).mpr
                (SimpleGraph.Walk.support_dropUntil_subset_support p hmem hvq))
          · left
            refine ⟨w', hw'S, p.concat hadj, hp.concat hmem hadj, by rw [SimpleGraph.Walk.length_concat, hplen], ?_⟩
            intro v hv
            rw [SimpleGraph.Walk.mem_verts_toSubgraph, SimpleGraph.Walk.support_concat,
              List.mem_append, List.mem_singleton] at hv
            rcases hv with hvp | rfl
            · exact hpS ((SimpleGraph.Walk.mem_verts_toSubgraph p).mpr hvp)
            · exact hw'S
      · exact Or.inr hcyc
  rcases hwalk (Fintype.card V) with ⟨w, _, p, hp, hplen, _⟩ | hcyc
  · exfalso
    have hle : p.support.length ≤ Fintype.card V := hp.support_nodup.length_le_card
    have hlen : p.support.length = p.length + 1 := p.length_support
    omega
  · exact hcyc

theorem bridgeless_of_hcut {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3)
    (hcut : ∀ L : Set V,
      (∃ a, ∃ p : G.Walk a a, p.IsCycle ∧ p.toSubgraph.verts ⊆ L) →
      (∃ a, ∃ p : G.Walk a a, p.IsCycle ∧ p.toSubgraph.verts ⊆ Lᶜ) →
      4 ≤ ({f : Sym2 V | ∃ a b, f = s(a, b) ∧ a ∈ L ∧ b ∉ L ∧ G.Adj a b} : Set (Sym2 V)).ncard) :
    ∀ e ∈ G.edgeSet, ¬ G.IsBridge e := by
  classical
  intro e he hbr
  induction e using Sym2.ind with
  | _ u v =>
    have huv : G.Adj u v := he
    have hnotR : ¬ (G.deleteEdges {s(u, v)}).Reachable u v := SimpleGraph.isBridge_iff.mp hbr
    let H : SimpleGraph V := G.deleteEdges {s(u, v)}
    have hHG : H ≤ G := SimpleGraph.deleteEdges_le _
    let L : Set V := {w : V | H.Reachable u w}
    have huL : u ∈ L := SimpleGraph.Reachable.refl u
    have hvLc : v ∉ L := hnotR
    have hclosedL : ∀ x ∈ L, ∀ y, H.Adj x y → y ∈ L := fun x hx y hxy => hx.trans hxy.reachable
    have hclosedLc : ∀ x ∈ Lᶜ, ∀ y, H.Adj x y → y ∈ Lᶜ := fun x hx y hxy hyL =>
      hx (hyL.trans hxy.symm.reachable)
    have hdegH : ∀ x : V, 2 ≤ (H.neighborFinset x).card := by
      intro x
      have hG3 : (G.neighborFinset x).card = 3 := by rw [G.card_neighborFinset_eq_degree, hdeg x]
      have hsub : (G.neighborFinset x).erase (if x = u then v else u) ⊆ H.neighborFinset x := by
        intro y hy
        have hne := (Finset.mem_erase.mp hy).1
        have hadjG : G.Adj x y := (G.mem_neighborFinset x y).mp (Finset.mem_erase.mp hy).2
        rw [H.mem_neighborFinset]
        refine (SimpleGraph.deleteEdges_adj).mpr ⟨hadjG, ?_⟩
        intro hmem
        have hpair := Sym2.eq_iff.mp (Set.mem_singleton_iff.mp hmem)
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp at hne
        · simp [huv.ne.symm] at hne
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.pred_card_le_card_erase (s := G.neighborFinset x) (a := if x = u then v else u)
      omega
    obtain ⟨aL, cL, hcL, hcL_sub⟩ :=
      exists_cycle_of_min_deg_two H L u huL hclosedL (fun x _ => hdegH x)
    obtain ⟨aR, cR, hcR, hcR_sub⟩ :=
      exists_cycle_of_min_deg_two H Lᶜ v hvLc hclosedLc (fun x _ => hdegH x)
    have hPL : ∃ a, ∃ p : G.Walk a a, p.IsCycle ∧ p.toSubgraph.verts ⊆ L := by
      refine ⟨aL, cL.mapLe hHG, hcL.mapLe hHG, ?_⟩
      intro x hx
      rw [SimpleGraph.Walk.mem_verts_toSubgraph, SimpleGraph.Walk.mapLe,
        SimpleGraph.Walk.support_map] at hx
      rcases List.mem_map.mp hx with ⟨w, hw, rfl⟩
      exact hcL_sub ((SimpleGraph.Walk.mem_verts_toSubgraph cL).mpr hw)
    have hPLc : ∃ a, ∃ p : G.Walk a a, p.IsCycle ∧ p.toSubgraph.verts ⊆ Lᶜ := by
      refine ⟨aR, cR.mapLe hHG, hcR.mapLe hHG, ?_⟩
      intro x hx
      rw [SimpleGraph.Walk.mem_verts_toSubgraph, SimpleGraph.Walk.mapLe,
        SimpleGraph.Walk.support_map] at hx
      rcases List.mem_map.mp hx with ⟨w, hw, rfl⟩
      exact hcR_sub ((SimpleGraph.Walk.mem_verts_toSubgraph cR).mpr hw)
    have h4 := hcut L hPL hPLc
    have hsub_sing : ({f : Sym2 V | ∃ a b, f = s(a, b) ∧ a ∈ L ∧ b ∉ L ∧ G.Adj a b} : Set (Sym2 V)) ⊆
        {s(u, v)} := by
      intro f hf
      rcases hf with ⟨a, b, rfl, haL, hbLc, hab⟩
      by_contra hne
      have hHad : H.Adj a b := (SimpleGraph.deleteEdges_adj).mpr ⟨hab, hne⟩
      exact hbLc (hclosedL a haL b hHad)
    have hle1 : ({f : Sym2 V | ∃ a b, f = s(a, b) ∧ a ∈ L ∧ b ∉ L ∧ G.Adj a b} : Set (Sym2 V)).ncard ≤ 1 := by
      have h1 := Set.ncard_le_ncard hsub_sing (Set.finite_singleton _)
      simpa [Set.ncard_singleton] using h1
    omega

end BridgelessFromCut

namespace Snark16Common

open Finset SimpleGraph

structure V3 (α : Type) where
  a : α
  b : α
  c : α

abbrev Vec18 := V3 (V3 Nat) × V3 (V3 Nat)

def get3 {α : Type} (v : V3 α) : Nat → α
  | 0 => v.a
  | 1 => v.b
  | _ => v.c

def set3 {α : Type} (v : V3 α) : Nat → α → V3 α
  | 0, x => ⟨x, v.b, v.c⟩
  | 1, x => ⟨v.a, x, v.c⟩
  | _, x => ⟨v.a, v.b, x⟩

def getAt (m : Vec18) (x : Nat) : Nat :=
  if Nat.blt x 9 then
    get3 (get3 m.1 (x / 3)) (x % 3)
  else
    let r := x - 9
    get3 (get3 m.2 (r / 3)) (r % 3)

def setAt (m : Vec18) (x v : Nat) : Vec18 :=
  if Nat.blt x 9 then
    let q := x / 3
    let row := get3 m.1 q
    (set3 m.1 q (set3 row (x % 3) v), m.2)
  else
    let r := x - 9
    let q := r / 3
    let row := get3 m.2 q
    (m.1, set3 m.2 q (set3 row (r % 3) v))

def setPair (m : Vec18) (u v : Nat) : Vec18 :=
  setAt (setAt m u v) v u

def mEmpty : Vec18 :=
  let r : V3 Nat := ⟨16, 16, 16⟩
  let h : V3 (V3 Nat) := ⟨r, r, r⟩
  (h, h)

def pow3 : Nat → Nat
  | 0 => 14348907
  | 1 => 4782969
  | 2 => 1594323
  | 3 => 531441
  | 4 => 177147
  | 5 => 59049
  | 6 => 19683
  | 7 => 6561
  | 8 => 2187
  | 9 => 729
  | 10 => 243
  | 11 => 81
  | 12 => 27
  | 13 => 9
  | 14 => 3
  | _ => 1

def pow2 : Nat → Nat
  | 0 => 1
  | 1 => 2
  | 2 => 4
  | 3 => 8
  | 4 => 16
  | 5 => 32
  | 6 => 64
  | 7 => 128
  | 8 => 256
  | 9 => 512
  | 10 => 1024
  | 11 => 2048
  | 12 => 4096
  | 13 => 8192
  | 14 => 16384
  | _ => 32768

def bitB (mask x : Nat) : Bool := (mask / pow2 x) % 2 == 1

def allAssigned (m : Vec18) : Bool :=
  Nat.blt (getAt m 0) 16 && Nat.blt (getAt m 1) 16 && Nat.blt (getAt m 2) 16 &&
  Nat.blt (getAt m 3) 16 && Nat.blt (getAt m 4) 16 && Nat.blt (getAt m 5) 16 &&
  Nat.blt (getAt m 6) 16 && Nat.blt (getAt m 7) 16 && Nat.blt (getAt m 8) 16 &&
  Nat.blt (getAt m 9) 16 && Nat.blt (getAt m 10) 16 && Nat.blt (getAt m 11) 16 &&
  Nat.blt (getAt m 12) 16 && Nat.blt (getAt m 13) 16 && Nat.blt (getAt m 14) 16 &&
  Nat.blt (getAt m 15) 16

lemma get3_set3 {α : Type} (v : V3 α) (i j : Nat) (hi : i < 3) (hj : j < 3) (x : α) :
    get3 (set3 v i x) j = if j = i then x else get3 v j := by
  match i, j with
  | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 => rfl
  | i + 3, _ => omega
  | _, j + 3 => omega

lemma getAt_setAt (m : Vec18) (a0 v b0 : Nat) (ha : a0 < 18) (hb : b0 < 18) :
    getAt (setAt m a0 v) b0 = if b0 = a0 then v else getAt m b0 := by
  unfold getAt setAt
  by_cases ha9 : a0 < 9 <;> by_cases hb9 : b0 < 9
  · have ha9' : Nat.blt a0 9 = true := Nat.blt_eq.mpr ha9
    have hb9' : Nat.blt b0 9 = true := Nat.blt_eq.mpr hb9
    simp only [ha9', hb9', ↓reduceIte]
    rw [get3_set3 _ (a0 / 3) (b0 / 3) (by omega) (by omega)]
    by_cases hq : b0 / 3 = a0 / 3
    · rw [if_pos hq, get3_set3 _ (a0 % 3) (b0 % 3) (by omega) (by omega)]
      by_cases hr : b0 % 3 = a0 % 3
      · rw [if_pos hr, if_pos (by omega)]
      · rw [if_neg hr, if_neg (by omega), hq]
    · rw [if_neg hq, if_neg (by omega)]
  · have ha9' : Nat.blt a0 9 = true := Nat.blt_eq.mpr ha9
    have hb9' : Nat.blt b0 9 = false := Bool.eq_false_iff.mpr (fun h => hb9 (Nat.blt_eq.mp h))
    simp only [ha9', hb9', ↓reduceIte, Bool.false_eq_true, if_neg (show b0 ≠ a0 by omega)]
  · have ha9' : Nat.blt a0 9 = false := Bool.eq_false_iff.mpr (fun h => ha9 (Nat.blt_eq.mp h))
    have hb9' : Nat.blt b0 9 = true := Nat.blt_eq.mpr hb9
    simp only [ha9', hb9', ↓reduceIte, Bool.false_eq_true, if_neg (show b0 ≠ a0 by omega)]
  · have ha9' : Nat.blt a0 9 = false := Bool.eq_false_iff.mpr (fun h => ha9 (Nat.blt_eq.mp h))
    have hb9' : Nat.blt b0 9 = false := Bool.eq_false_iff.mpr (fun h => hb9 (Nat.blt_eq.mp h))
    simp only [ha9', hb9', ↓reduceIte, Bool.false_eq_true]
    rw [get3_set3 _ ((a0 - 9) / 3) ((b0 - 9) / 3) (by omega) (by omega)]
    by_cases hq : (b0 - 9) / 3 = (a0 - 9) / 3
    · rw [if_pos hq, get3_set3 _ ((a0 - 9) % 3) ((b0 - 9) % 3) (by omega) (by omega)]
      by_cases hr : (b0 - 9) % 3 = (a0 - 9) % 3
      · rw [if_pos hr, if_pos (by omega)]
      · rw [if_neg hr, if_neg (by omega), hq]
    · rw [if_neg hq, if_neg (by omega)]

lemma getAt_mEmpty (x : Fin 16) : getAt mEmpty x.val = 16 := by
  fin_cases x <;> rfl

def Agrees (mate : Fin 16 → Fin 16) (m : Vec18) : Prop :=
  (∀ x : Fin 16, getAt m x.val = 16 ∨ getAt m x.val = (mate x).val) ∧
  (∀ x y : Fin 16, getAt m x.val = y.val → getAt m y.val = x.val)

lemma agrees_setPair_raw {mate : Fin 16 → Fin 16} (hinvol : Function.Involutive mate)
    (hnoFix : ∀ x, mate x ≠ x) {m : Vec18} (hag : Agrees mate m) (u : Fin 16) :
    Agrees mate (setPair m u.val (mate u).val) := by
  have hget : ∀ x : Fin 16, getAt (setPair m u.val (mate u).val) x.val =
      if x = mate u then u.val else if x = u then (mate u).val else getAt m x.val := by
    intro x
    unfold setPair
    rw [getAt_setAt _ (mate u).val u.val x.val (by have := (mate u).isLt; omega) (by have := x.isLt; omega)]
    by_cases h1 : x = mate u
    · subst h1; simp
    · have h1v : x.val ≠ (mate u).val := fun hv => h1 (Fin.ext hv)
      rw [if_neg h1v, if_neg h1]
      rw [getAt_setAt m u.val (mate u).val x.val (by have := u.isLt; omega) (by have := x.isLt; omega)]
      by_cases h2 : x = u
      · subst h2; simp
      · have h2v : x.val ≠ u.val := fun hv => h2 (Fin.ext hv)
        rw [if_neg h2v, if_neg h2]
  refine ⟨?_, ?_⟩
  · intro x
    rw [hget x]
    split_ifs with h1 h2
    · subst h1; exact Or.inr (by rw [hinvol u])
    · subst h2; exact Or.inr rfl
    · exact hag.1 x
  · intro x y hxy
    rw [hget x] at hxy
    rw [hget y]
    split_ifs at hxy with hx1 hx2
    · subst hx1
      have hyu : y = u := Fin.ext hxy.symm
      subst hyu
      rw [if_neg (hnoFix y).symm, if_pos rfl]
    · subst hx2
      have hym : y = mate x := Fin.ext hxy.symm
      subst hym
      rw [if_pos rfl]
    · have hy1 : y ≠ mate u := by
        intro h; subst h
        have := hag.2 x (mate u) hxy
        have hmu := hag.1 (mate u)
        rw [this, hinvol u] at hmu
        rcases hmu with hN | hxu
        · exact absurd hN (by omega)
        · exact hx2 (Fin.ext hxu)
      have hy2 : y ≠ u := by
        intro h
        rw [h] at hxy
        have hsym := hag.2 x u hxy
        have hu := hag.1 u
        rw [hsym] at hu
        rcases hu with hN | hxm
        · exact absurd hN (by omega)
        · exact hx1 (Fin.ext hxm)
      rw [if_neg hy1, if_neg hy2]
      exact hag.2 x y hxy

lemma agrees_mEmpty {mate : Fin 16 → Fin 16} : Agrees mate mEmpty := by
  refine ⟨fun x => Or.inl (getAt_mEmpty x), fun x y hxy => ?_⟩
  rw [getAt_mEmpty x] at hxy
  have := y.isLt
  omega

lemma even_cover_of_two_matchings {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v = 3)
    (M₁ M₂ : V → V)
    (hi₁ : Function.Involutive M₁) (hi₂ : Function.Involutive M₂)
    (_hne₁ : ∀ x, M₁ x ≠ x) (hne₂ : ∀ x, M₂ x ≠ x) (hdisj : ∀ x, M₁ x ≠ M₂ x)
    (hadj₁ : ∀ x, G.Adj x (M₁ x)) (hadj₂ : ∀ x, G.Adj x (M₂ x)) :
    ∃ S T : Finset (Sym2 V), S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧
      S ∪ T = G.edgeFinset ∧ (∀ v, Even (S.filter (v ∈ ·)).card) ∧
      (∀ v, Even (T.filter (v ∈ ·)).card) := by
  let E₁ : Finset (Sym2 V) := Finset.univ.image (fun x => s(x, M₁ x))
  let E₂ : Finset (Sym2 V) := Finset.univ.image (fun x => s(x, M₂ x))
  have hE₁_sub : E₁ ⊆ G.edgeFinset := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨x, _, rfl⟩
    exact G.mem_edgeFinset.mpr (hadj₁ x)
  have hE₂_sub : E₂ ⊆ G.edgeFinset := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨x, _, rfl⟩
    exact G.mem_edgeFinset.mpr (hadj₂ x)
  have hE₁_filt : ∀ v, E₁.filter (v ∈ ·) = {s(v, M₁ v)} := by
    intro v
    ext e
    simp only [E₁, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    constructor
    · rintro ⟨⟨x, rfl⟩, hv⟩
      rcases Sym2.mem_iff.mp hv with rfl | rfl
      · rfl
      · rw [hi₁ x, Sym2.eq_swap]
    · rintro rfl
      exact ⟨⟨v, rfl⟩, Sym2.mem_mk_left v (M₁ v)⟩
  have hE₂_filt : ∀ v, E₂.filter (v ∈ ·) = {s(v, M₂ v)} := by
    intro v
    ext e
    simp only [E₂, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    constructor
    · rintro ⟨⟨x, rfl⟩, hv⟩
      rcases Sym2.mem_iff.mp hv with rfl | rfl
      · rfl
      · rw [hi₂ x, Sym2.eq_swap]
    · rintro rfl
      exact ⟨⟨v, rfl⟩, Sym2.mem_mk_left v (M₂ v)⟩
  refine ⟨E₁ ∪ E₂, G.edgeFinset \ E₂, Finset.union_subset hE₁_sub hE₂_sub,
    Finset.sdiff_subset, ?_, ?_, ?_⟩
  · ext e
    simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro ((h | h) | ⟨h, _⟩)
      · exact hE₁_sub h
      · exact hE₂_sub h
      · exact h
    · intro he
      by_cases h2 : e ∈ E₂
      · exact Or.inl (Or.inr h2)
      · exact Or.inr ⟨he, h2⟩
  · intro v
    have hfilt : (E₁ ∪ E₂).filter (v ∈ ·) = {s(v, M₁ v), s(v, M₂ v)} := by
      rw [Finset.filter_union, hE₁_filt v, hE₂_filt v]
      ext e; simp
    have hne : s(v, M₁ v) ≠ s(v, M₂ v) := by
      intro h
      rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hdisj v h2
      · exact (hne₂ v) h1.symm
    rw [hfilt, Finset.card_pair hne]
    exact ⟨1, rfl⟩
  · intro v
    have hfilt : (G.edgeFinset \ E₂).filter (v ∈ ·) =
        (G.edgeFinset.filter (v ∈ ·)) \ (E₂.filter (v ∈ ·)) := by
      ext e; simp only [Finset.mem_filter, Finset.mem_sdiff]; tauto
    have hsub : E₂.filter (v ∈ ·) ⊆ G.edgeFinset.filter (v ∈ ·) :=
      Finset.filter_subset_filter _ hE₂_sub
    have hinc_card : (G.edgeFinset.filter (v ∈ ·)).card = 3 := by
      have heq : G.edgeFinset.filter (v ∈ ·) = G.incidenceFinset v := by
        ext e
        simp only [Finset.mem_filter, G.mem_incidenceFinset, SimpleGraph.incidenceSet,
          Set.mem_ofPred_eq, G.mem_edgeFinset]
      rw [heq, G.card_incidenceFinset_eq_degree, hdeg v]
    have hsdiff : ((G.edgeFinset.filter (v ∈ ·)) \ (E₂.filter (v ∈ ·))).card +
        (E₂.filter (v ∈ ·)).card = (G.edgeFinset.filter (v ∈ ·)).card :=
      Finset.card_sdiff_add_card_eq_card hsub
    have hE₂_card : (E₂.filter (v ∈ ·)).card = 1 := by
      rw [hE₂_filt v, Finset.card_singleton]
    rw [hfilt]
    exact ⟨1, by omega⟩

lemma cycle_getVert_inj {V : Type*} {F : SimpleGraph V} {u0 : V} {c : F.Walk u0 u0}
    (hc : c.IsCycle) {i j : Nat} (hi : i < c.length) (hj : j < c.length)
    (heq : c.getVert i = c.getVert j) : i = j := by
  have hnodup : c.support.tail.Nodup := hc.support_nodup
  have hlen_supp : c.support.length = c.length + 1 := c.length_support
  have htail_get : ∀ k (hk0 : 0 < k) (hk : k ≤ c.length),
      c.support.tail[k - 1]'(by simp [hlen_supp]; omega) = c.getVert k := by
    intro k hk0 hk
    rw [List.getElem_tail]
    have hidx : k - 1 + 1 = k := by omega
    have hs := (c.getVert_eq_support_getElem hk).symm
    convert hs using 2
  by_cases hi0 : i = 0
  · subst hi0
    by_contra hj0
    have hlast : c.getVert c.length = c.getVert 0 := by
      rw [SimpleGraph.Walk.getVert_length, SimpleGraph.Walk.getVert_zero]
    have h1 := htail_get j (by omega) (by omega)
    have h2 := (htail_get c.length (by have := hc.three_le_length; omega) le_rfl).trans hlast
    have hidx := (List.nodup_iff_injective_getElem.mp hnodup)
      (a₁ := ⟨j - 1, by simp [hlen_supp]; omega⟩)
      (a₂ := ⟨c.length - 1, by simp [hlen_supp]; omega⟩)
      (by simp only [h1, h2, heq])
    have := congrArg Fin.val hidx; dsimp only at this; omega
  · by_cases hj0 : j = 0
    · subst hj0
      have hlast : c.getVert c.length = c.getVert 0 := by
        rw [SimpleGraph.Walk.getVert_length, SimpleGraph.Walk.getVert_zero]
      have h1 := htail_get i (by omega) (by omega)
      have h2 := (htail_get c.length (by have := hc.three_le_length; omega) le_rfl).trans hlast
      have hidx := (List.nodup_iff_injective_getElem.mp hnodup)
        (a₁ := ⟨i - 1, by simp [hlen_supp]; omega⟩)
        (a₂ := ⟨c.length - 1, by simp [hlen_supp]; omega⟩)
        (by simp only [h1, h2, heq])
      have := congrArg Fin.val hidx; dsimp only at this; omega
    · have h1 := htail_get i (by omega) (by omega)
      have h2 := htail_get j (by omega) (by omega)
      have hidx := (List.nodup_iff_injective_getElem.mp hnodup)
        (a₁ := ⟨i - 1, by simp [hlen_supp]; omega⟩)
        (a₂ := ⟨j - 1, by simp [hlen_supp]; omega⟩)
        (by simp only [h1, h2, heq])
      have := congrArg Fin.val hidx; dsimp only at this; omega

lemma mem_cycle_verts_iff {V : Type*} {F : SimpleGraph V} {u0 : V} {c : F.Walk u0 u0}
    (hc : c.IsCycle) (v : V) :
    v ∈ c.toSubgraph.verts ↔ ∃ i < c.length, c.getVert i = v := by
  rw [SimpleGraph.Walk.mem_verts_toSubgraph]
  constructor
  · intro hv
    rw [SimpleGraph.Walk.mem_support_iff_exists_getVert] at hv
    rcases hv with ⟨i, rfl, hi⟩
    by_cases hilt : i < c.length
    · exact ⟨i, hilt, rfl⟩
    · have hieq : i = c.length := by omega
      subst hieq
      refine ⟨0, Nat.lt_of_lt_of_le (by omega : 0 < 3) hc.three_le_length, ?_⟩
      rw [SimpleGraph.Walk.getVert_length, SimpleGraph.Walk.getVert_zero]
  · rintro ⟨i, _, rfl⟩
    exact SimpleGraph.Walk.getVert_mem_support c i

lemma cycle_adj_succ {V : Type*} {F : SimpleGraph V} {u0 : V} {c : F.Walk u0 u0}
    {i : Nat} (hi : i < c.length) :
    F.Adj (c.getVert i) (c.getVert ((i + 1) % c.length)) := by
  have hadj := c.adj_getVert_succ hi
  by_cases hlast : i + 1 < c.length
  · rwa [Nat.mod_eq_of_lt hlast]
  · have heq : i + 1 = c.length := by omega
    rw [heq, Nat.mod_self, SimpleGraph.Walk.getVert_zero]
    rwa [heq, SimpleGraph.Walk.getVert_length] at hadj

lemma even_card_of_invol_filter {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) (m : V → V) (hi : Function.Involutive m) (hnf : ∀ x, m x ≠ x)
    (hclosed : ∀ x ∈ S, m x ∈ S) : Even S.card := by
  classical
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | h k ih =>
    by_cases hemp : S = ∅
    · rw [hemp, Finset.card_empty] at hcard; rw [← hcard]; exact ⟨0, rfl⟩
    · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      have hmx : m x ∈ S := hclosed x hx
      let S' := (S.erase x).erase (m x)
      have hS'_card : S'.card + 2 = S.card := by
        have h1 : m x ∈ S.erase x := Finset.mem_erase.mpr ⟨hnf x, hmx⟩
        have h2 : S'.card + 1 = (S.erase x).card := Finset.card_erase_add_one h1
        have h3 : (S.erase x).card + 1 = S.card := Finset.card_erase_add_one hx
        omega
      have hS'_closed : ∀ y ∈ S', m y ∈ S' := by
        intro y hy
        simp only [S', Finset.mem_erase] at hy ⊢
        refine ⟨?_, ?_, hclosed y hy.2.2⟩
        · intro h; exact hy.2.1 (by rw [← hi y, h, hi x])
        · intro h; exact hy.1 (by rw [← hi y, h])
      have hev := ih S'.card (by omega) S' hS'_closed rfl
      rcases hev with ⟨r, hr⟩
      exact ⟨r + 1, by omega⟩

lemma sum_fin16_eq (f : Nat → Nat) :
    (∑ x : Fin 16, f x.val) =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 +
      f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, add_zero]
  simp only [Nat.add_assoc]

end Snark16Common

namespace Snark16_5_11

open Finset SimpleGraph Snark16Common

def m0 : Vec18 := setPair mEmpty 0 5

def prevF (x : Nat) : Nat :=
  if Nat.blt x 5 then (if x == 0 then 4 else x - 1)
  else (if x == 5 then 15 else x - 1)

def nextF (x : Nat) : Nat :=
  if Nat.blt x 5 then (if x == 4 then 0 else x + 1)
  else (if x == 15 then 5 else x + 1)

def adjFB (x y : Nat) : Bool :=
  y == prevF x || y == nextF x

def forbidB (x y : Nat) : Bool :=
  x == y || adjFB x y || adjFB (prevF x) y || adjFB (nextF x) y

def createsCross4 (m : Vec18) (u v : Nat) : Bool :=
  if Nat.blt u 5 && Nat.ble 5 v then
    let a0 := getAt m (prevF u)
    let b0 := getAt m (nextF u)
    (Nat.ble 5 a0 && Nat.blt a0 16 && (a0 == prevF v || a0 == nextF v)) ||
    (Nat.ble 5 b0 && Nat.blt b0 16 && (b0 == prevF v || b0 == nextF v))
  else if Nat.blt v 5 && Nat.ble 5 u then
    let a0 := getAt m (prevF v)
    let b0 := getAt m (nextF v)
    (Nat.ble 5 a0 && Nat.blt a0 16 && (a0 == prevF u || a0 == nextF u)) ||
    (Nat.ble 5 b0 && Nat.blt b0 16 && (b0 == prevF u || b0 == nextF u))
  else false

def countCrossPossible (m : Vec18) : Nat :=
  let c (u : Nat) : Nat :=
    let mu := getAt m u
    if mu == 16 || Nat.ble 5 mu then 1 else 0
  c 0 + c 1 + c 2 + c 3 + c 4

def evalChoice (m : Vec18) (p x : Nat) : Nat :=
  let t := (p / pow3 x) % 3
  if t == 0 then prevF x else if t == 1 then nextF x else getAt m x

def checkMatchAt (m : Vec18) (p1 p2 x : Nat) : Bool :=
  let y1 := evalChoice m p1 x
  let y2 := evalChoice m p2 x
  Nat.blt y1 16 && Nat.blt y2 16 &&
    !(y1 == x) && !(y2 == x) && !(y1 == y2) &&
    evalChoice m p1 y1 == x && evalChoice m p2 y2 == x

def checkMatchPair (m : Vec18) (p1 p2 : Nat) : Bool :=
  checkMatchAt m p1 p2 0 && checkMatchAt m p1 p2 1 && checkMatchAt m p1 p2 2 &&
  checkMatchAt m p1 p2 3 && checkMatchAt m p1 p2 4 && checkMatchAt m p1 p2 5 &&
  checkMatchAt m p1 p2 6 && checkMatchAt m p1 p2 7 && checkMatchAt m p1 p2 8 &&
  checkMatchAt m p1 p2 9 && checkMatchAt m p1 p2 10 && checkMatchAt m p1 p2 11 &&
  checkMatchAt m p1 p2 12 && checkMatchAt m p1 p2 13 && checkMatchAt m p1 p2 14 &&
  checkMatchAt m p1 p2 15

def adjM (m : Vec18) (x y : Nat) : Bool :=
  adjFB x y || getAt m x == y

def checkCutAt (m : Vec18) (mask x : Nat) : Nat :=
  (if bitB mask x != bitB mask (nextF x) then 1 else 0) +
  (if bitB mask x && !(bitB mask (getAt m x)) then 1 else 0)

def checkCutSum (m : Vec18) (mask : Nat) : Nat :=
  checkCutAt m mask 0 + checkCutAt m mask 1 + checkCutAt m mask 2 + checkCutAt m mask 3 +
  checkCutAt m mask 4 + checkCutAt m mask 5 + checkCutAt m mask 6 + checkCutAt m mask 7 +
  checkCutAt m mask 8 + checkCutAt m mask 9 + checkCutAt m mask 10 + checkCutAt m mask 11 +
  checkCutAt m mask 12 + checkCutAt m mask 13 + checkCutAt m mask 14 + checkCutAt m mask 15

def checkCut4 (m : Vec18) (mask u0 u1 u2 u3 : Nat) : Bool :=
  allAssigned m &&
  bitB mask 0 && bitB mask 1 && bitB mask 2 && bitB mask 3 && bitB mask 4 &&
  Nat.blt u0 16 && Nat.blt u1 16 && Nat.blt u2 16 && Nat.blt u3 16 &&
  !(u0 == u1) && !(u0 == u2) && !(u0 == u3) && !(u1 == u2) && !(u1 == u3) && !(u2 == u3) &&
  !(bitB mask u0) && !(bitB mask u1) && !(bitB mask u2) && !(bitB mask u3) &&
  adjM m u0 u1 && adjM m u1 u2 && adjM m u2 u3 && adjM m u3 u0 &&
  Nat.blt (checkCutSum m mask) 4

def isCand (m : Vec18) (u v : Nat) : Bool :=
  !(forbidB u v) && getAt m v == 16 && !(createsCross4 m u v)

def validCands (m : Vec18) (u : Nat) : List Nat :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15].filter (isCand m u)

inductive Cert where
  | C : Cert
  | M : Nat → Nat → Cert
  | CUT4 : Nat → Nat → Nat → Nat → Nat → Cert
  | B : Nat → List Cert → Cert

open Cert

def checkCert : Vec18 → Cert → Bool
  | m, C => Nat.blt (countCrossPossible m) 5
  | m, M p1 p2 => checkMatchPair m p1 p2
  | m, CUT4 mask u0 u1 u2 u3 => checkCut4 m mask u0 u1 u2 u3
  | m, B u cs =>
    Nat.blt u 16 && getAt m u == 16 &&
      checkChildren m u (validCands m u) cs
where
  checkChildren (m : Vec18) (u : Nat) : List Nat → List Cert → Bool
    | [], [] => true
    | v :: vs, c :: cs => checkCert (setPair m u v) c && checkChildren m u vs cs
    | _, _ => false

def cert7 : Cert :=
(B 2 [
  (B 10 [
    (B 13 [
      (B 6 [(M 34177170 16319971), (M 18116686 35038515), (M 18116656 35038515)]),
      (B 3 [
        (B 14 [(M 18136335 11395105), (M 19002841 34152465)]),
        (M 19002706 34152465),
        (M 18136335 35038505)]),
      (B 11 [
        (M 16319971 34177170),
        (B 6 [(M 19002691 34152465), (M 11392390 34155210)]),
        (B 12 [(M 14072934 16319971), (M 11412039 34177205)])])]),
    (M 11412039 18116956),
    (B 4 [
      (B 12 [
        (M 18136650 6045175),
        (M 11412354 18116686),
        (B 3 [(B 11 [(CUT4 511 10 13 14 11)]), (M 18136335 35041070), (M 18136335 6045460)])]),
      (B 3 [
        (B 14 [(M 18095101 11412039)]),
        (M 16364055 6045460),
        (B 6 [(M 16344406 34152465), (M 16344376 34152780)])]),
      (B 3 [(M 19002421 34152780), (M 18136335 6045460), (M 18136650 35038235)]),
      (B 3 [(M 19002391 34152780), (M 6089529 16319986), (M 18136650 6045175)])]),
    (B 4 [
      (B 13 [(M 18136335 6045460), (M 11412039 18116971)]),
      (B 3 [(B 13 [(M 18095101 11412039)]), (M 16364055 6045460), (M 6089429 16320076)]),
      (B 3 [(B 13 [(M 19002421 34155210)]), (B 6 [(M 16344406 34152465), (M 18116971 35038235)])]),
      (B 3 [(M 19002706 34152465), (M 16363965 6045550), (M 18136335 35038520)])]),
    (B 12 [
      (B 4 [(B 13 [(M 6045175 40388160)]), (B 6 [(M 16344376 34152770), (M 16344286 34152465)])]),
      (B 3 [(B 13 [(M 19002421 34155210)]), (M 18136640 6045145)]),
      (B 3 [
        (B 13 [(M 18136640 40385460), (M 18116686 11414784)]),
        (B 4 [(M 11392390 35040945), (M 16364055 34152770)]),
        (M 18136640 6045145)]),
      (B 4 [
        (M 16364055 34152770),
        (B 3 [(M 18094816 35062815), (M 18136335 6048010)]),
        (B 13 [(M 16319671 34177080)])])])]),
  (B 11 [
    (B 12 [
      (M 16344406 34152465),
      (B 15 [(M 11412039 35041070), (M 16364055 34156145)]),
      (B 15 [(M 19022510 34152465), (M 16364055 34156145)]),
      (M 16364055 34152500)]),
    (B 13 [
      (B 4 [(M 18091441 40388250), (B 14 [(M 6089439 16323316)])]),
      (B 3 [(M 42157290 6047875), (M 6089429 42157290)]),
      (B 3 [(M 34155210 14050000), (M 34155210 14049970), (M 34177170 14069549)]),
      (B 4 [
        (M 16322401 42157290),
        (M 16319701 34177170),
        (B 3 [(M 14073204 16319671), (M 18136650 6045175)])])]),
    (M 11414874 18091441),
    (B 4 [
      (B 13 [
        (M 6089439 18091546),
        (M 16322506 42157200),
        (B 6 [(B 12 [(CUT4 511 11 14 15 12)]), (M 16322401 34178025)])]),
      (B 6 [
        (M 19002691 34152465),
        (B 3 [(M 19002841 34152465), (M 19022375 34152465)]),
        (B 3 [(M 19002841 34152465), (M 19022375 34152465)])]),
      (B 3 [
        (B 8 [(M 18091546 11414784), (M 18091441 11414879)]),
        (B 15 [(M 16364900 6047980)]),
        (M 6089534 16319701)]),
      (B 3 [
        (M 35062815 18091546),
        (B 6 [(M 14053510 34152465), (M 34152465 16344421)]),
        (M 6089429 18091546)])]),
    (B 3 [
      (B 12 [
        (M 16364090 34152465),
        (M 34152465 11414909),
        (B 13 [(M 35063760 18091441), (M 18091441 11415729)])]),
      (B 4 [
        (M 16364090 34152465),
        (B 12 [(M 11412039 34177205), (M 16363965 6048820)]),
        (B 12 [(M 16319671 34177205), (M 16364060 6048820)])]),
      (B 4 [(M 11412039 35041070), (M 19022510 34152465), (M 16364060 6045175)]),
      (B 4 [
        (B 12 [(M 42157325 6089439), (M 6089439 16323346)]),
        (B 6 [(M 35063760 18091441), (M 19002706 34152465)])]),
      (M 18091441 6089534)])]),
  (B 10 [
    (B 12 [
      (M 11412039 18115876),
      (M 11412039 18094006),
      (B 15 [(M 18135525 35038505), (M 11412039 34155200)]),
      (B 8 [(M 14072079 16319971), (M 11412074 34155210), (M 11412074 18093976)])]),
    (M 11392660 18135525),
    (B 4 [
      (B 3 [(B 14 [(B 12 [(CUT4 511 9 14 13 10)])]), (M 18135525 6045460), (M 11412039 35040935)]),
      (B 3 [
        (B 14 [(M 35064030 18093976)]),
        (M 16364865 6045460),
        (B 6 [(M 16345216 34152780), (M 16345186 34152780)])]),
      (B 6 [(M 19001611 34152465), (M 16319701 34178295), (M 11412354 18115846)]),
      (B 3 [(M 19001581 34152780), (M 11412354 18979711), (M 6090339 16319986)])]),
    (B 4 [
      (B 3 [(B 13 [(B 12 [(CUT4 511 9 13 14 10)])]), (M 18135525 6045460), (M 6089429 18091546)]),
      (B 3 [(B 13 [(M 34155210 19002796)]), (M 16364865 6045460), (M 6089429 18091546)]),
      (B 6 [(M 19001611 34152465), (B 13 [(M 16345216 34155210)]), (M 16319701 34177080)]),
      (B 6 [(M 35062815 18091546), (M 16319986 34177980), (M 11412039 18115876)])]),
    (B 12 [
      (B 8 [
        (M 11412039 18979741),
        (B 3 [(M 34152465 19001611), (M 19022510 34152465), (M 11412039 18979756)]),
        (M 11412344 18093976)]),
      (M 11412039 18115876),
      (M 11412039 18094006),
      (B 4 [
        (B 13 [(M 6089439 16323346), (M 16322401 34178025)]),
        (M 16364910 34152770),
        (B 3 [(M 19001581 34152770), (M 18135525 6048820)])])])]),
  (B 11 [
    (B 8 [
      (M 11412039 18979741),
      (M 11414784 18091171),
      (B 3 [(M 18091171 35062905), (B 15 [(M 6090644 16322506)]), (M 14069279 16322506)]),
      (M 11412039 34155200)]),
    (M 11412039 18115876),
    (M 11412039 18094006),
    (B 4 [
      (B 3 [
        (B 9 [(B 10 [(CUT4 511 10 15 14 11)]), (B 10 [(CUT4 511 10 13 14 11)])]),
        (B 15 [(M 18136370 6045550)]),
        (M 6089534 18091171)]),
      (B 3 [(B 8 [(M 18094021 11412039), (M 34155200 11412039)]), (M 6089534 18091171)]),
      (B 3 [
        (B 8 [(M 18091171 11414784), (M 18091171 11414879)]),
        (B 15 [(M 16365170 6047980)]),
        (M 6089429 16320076)]),
      (B 8 [(M 11412039 18979756), (M 11412039 34155200)])]),
    (B 8 [
      (M 34152465 14072114),
      (B 3 [
        (B 9 [(B 10 [(CUT4 511 9 13 14 10)]), (B 10 [(CUT4 511 9 14 13 10)])]),
        (B 13 [(M 14069684 34177080), (M 18136380 6045445)]),
        (M 18135560 6045145)]),
      (M 11414784 18091171),
      (M 11414879 18091171)])]),
  (B 10 [
    (B 4 [
      (B 11 [
        (M 6045445 40388250),
        (M 18135435 6045550),
        (B 12 [(M 11392390 18135435), (M 18136380 6045445)])]),
      (B 6 [(M 16345216 14069559), (M 16344406 34152465), (M 18135435 11392360)]),
      (B 6 [(M 19002706 34152465), (M 34177170 18977191), (M 18135435 11392390)])]),
    (B 3 [
      (B 9 [
        (B 14 [(M 34152465 14052310), (M 19002841 34152465)]),
        (M 19002706 34152465),
        (M 16365170 34152465)]),
      (B 11 [
        (M 16319971 34177170),
        (M 14071989 16320076),
        (B 12 [(M 11412039 34177205), (M 18135435 6048820)])]),
      (B 8 [
        (M 11414874 35038505),
        (B 9 [(M 42160575 6089429), (M 6090344 16319971)]),
        (M 11412039 18093886)])]),
    (B 3 [
      (B 4 [(M 11392660 35041035), (M 16319701 14071989), (M 16319671 14071989)]),
      (B 4 [(B 14 [(M 18135435 6048790)]), (M 19022115 11392660), (M 19002706 34152465)]),
      (B 4 [
        (M 11392660 35041035),
        (M 16345486 34152465),
        (B 8 [(M 16319671 14072124), (M 34152465 11414774)])]),
      (B 9 [(M 16345486 34152465), (M 18136380 11392660), (M 18116971 11412039)])]),
    (B 4 [
      (B 3 [(B 11 [(B 9 [(CUT4 511 9 12 11 10)])]), (M 18135435 6045550), (M 11412039 35040935)]),
      (B 3 [(M 19002706 34152465), (M 18135435 6045550), (M 19022390 34152465)]),
      (B 6 [(M 35062905 18091456), (M 11412039 18116971), (M 16344406 34152465)]),
      (B 6 [(B 9 [(M 35063750 18091456)]), (M 11412039 18116971), (M 16319701 34177170)])]),
    (B 3 [
      (B 9 [
        (M 16364865 34152770),
        (B 4 [(B 11 [(CUT4 511 9 12 11 10)]), (M 16364055 34152770), (M 19001491 34152465)]),
        (B 11 [(M 16364055 34152770), (M 34152770 11414874)])]),
      (B 4 [(M 16364055 34152770), (M 14071989 16319701), (M 11412039 18979621)]),
      (B 4 [(M 16364055 34152770), (M 19022115 34152770), (M 6090644 16319671)]),
      (B 4 [(M 11412344 35041035), (M 16364865 34152770), (M 18135435 35038610)])])]),
  (B 10 [
    (B 4 [
      (B 11 [(M 6045445 40388250), (M 18135530 6045445)]),
      (B 6 [(B 13 [(M 16345216 34155210)]), (M 16344406 34152465), (M 34177080 16319701)]),
      (B 6 [(M 18116656 35038515), (M 18115846 35038515), (B 9 [(M 18136340 6045445)])])]),
    (B 3 [
      (B 11 [(B 13 [(M 19002706 34152465)]), (B 8 [(M 18091141 11414909), (M 18091141 11414784)])]),
      (B 11 [(M 16319971 34177170), (M 14072084 16319971)]),
      (B 6 [(M 16345486 34152465), (M 34177170 16319971), (M 18115756 11412039)])]),
    (B 13 [
      (B 3 [(M 11412039 18979621), (M 19002706 34152465), (M 16363965 14049970)]),
      (M 11412039 18093886),
      (M 11412039 18116971)]),
    (B 4 [
      (B 3 [
        (B 11 [(B 9 [(CUT4 511 9 12 13 10)])]),
        (M 6089529 18091456),
        (B 6 [(M 34177980 16322401), (M 11412354 18115846)])]),
      (B 3 [(M 19002391 34152780), (M 6089529 18091456), (M 16365180 6045175)]),
      (B 3 [(M 19001581 34152780), (M 11412354 18979711), (M 6090339 18091456)]),
      (B 3 [
        (B 9 [(M 16364900 34152780)]),
        (B 6 [(M 11412039 18116971), (M 16319701 34177170)]),
        (M 6090654 16319701)])]),
    (B 11 [
      (B 4 [(M 11412344 18979711), (M 16364865 34152770), (B 8 [(M 11412039 18979756)])]),
      (M 16364055 34152770),
      (M 11412344 18115846),
      (M 11412344 18093976)])]),
  (B 10 [
    (B 11 [(M 34177170 14069549), (M 34155300 14069549), (M 18135425 6045550)]),
    (B 11 [
      (M 16319971 34177170),
      (B 14 [(M 16319971 42159725), (B 12 [(M 18136340 6048010), (M 11392390 34155300)])]),
      (B 8 [
        (M 14071979 16320076),
        (B 3 [(B 9 [(CUT4 33023 8 12 13 9)]), (M 6089439 16320076)]),
        (B 3 [(B 9 [(CUT4 33023 8 13 12 9)]), (M 18135530 6045175)])])]),
    (B 11 [(M 42157190 6089529), (M 16364055 42157190), (M 11392660 34155300), (M 11392660 18135530)]),
    (B 3 [
      (B 9 [
        (B 12 [(B 11 [(CUT4 33023 10 13 14 11)])]),
        (B 4 [
          (B 11 [(CUT4 511 9 12 13 10)]),
          (B 8 [(CUT4 33023 9 12 13 10)]),
          (B 8 [(CUT4 33023 8 11 12 9)])]),
        (B 11 [(B 8 [(CUT4 33023 9 14 13 10)]), (B 4 [(CUT4 33023 8 11 10 9)])])]),
      (M 34152465 14071979),
      (B 4 [
        (B 6 [(M 16344406 34152465), (M 16344376 34152780)]),
        (M 6090654 16319701),
        (M 6090339 16319986)]),
      (B 4 [
        (B 12 [(M 42156920 6089529), (M 6089529 16323346)]),
        (B 6 [(M 16345216 34152780), (M 16345186 34152780)]),
        (M 6089529 16319986)]),
      (B 4 [
        (B 9 [(M 40389060 18135425), (M 18136655 6045175)]),
        (M 16365180 6045175),
        (B 8 [(M 14069279 16322506)])])]),
    (B 11 [
      (M 18135425 6045550),
      (B 8 [
        (M 14071979 16320076),
        (B 3 [(B 9 [(CUT4 33023 8 12 13 9)]), (M 16364055 6048820), (M 16364055 6045460)]),
        (B 3 [(B 9 [(CUT4 33023 8 13 12 9)]), (M 16364055 6049105)])]),
      (M 11392765 18135425),
      (B 4 [
        (B 12 [(M 16364865 6048010), (M 16345216 34155300)]),
        (B 3 [(B 9 [(CUT4 33023 8 11 10 9)]), (M 18135425 6049195)]),
        (B 3 [(B 9 [(CUT4 33023 8 11 12 9)]), (M 16363965 6049195)])])])])])

def cert8 : Cert :=
(B 2 [
  (B 11 [
    (B 12 [
      (M 18123976 6089529),
      (B 15 [(M 34152465 11414774), (B 13 [(M 34152770 16364910), (M 18115741 11415729)])]),
      (B 9 [
        (M 40356255 6089564),
        (B 4 [(B 10 [(CUT4 511 9 13 14 10)]), (M 16319671 6089564)]),
        (B 4 [(B 10 [(CUT4 511 9 14 13 10)]), (M 34152500 16363965)])])]),
    (B 12 [(M 40355445 18123976), (M 40355445 18116686), (M 16364055 34152500)]),
    (B 12 [(M 34152465 14052430), (M 16319701 42159720), (M 11414874 18116686), (M 11414874 34152500)]),
    (B 3 [
      (B 4 [
        (B 12 [(B 10 [(CUT4 511 10 13 14 11)])]),
        (B 13 [(M 42159630 16319701), (M 16319701 6090654)]),
        (B 10 [(M 14053510 34152465), (M 34152875 16363965)])]),
      (B 4 [
        (B 13 [(B 12 [(CUT4 511 11 14 15 12)])]),
        (B 7 [(M 6097944 18115846), (M 6097934 18115846)]),
        (M 6045550 16363965)]),
      (B 4 [
        (B 9 [(B 10 [(CUT4 511 10 15 14 11)]), (B 10 [(CUT4 511 10 13 14 11)])]),
        (M 40356255 18115741),
        (B 7 [(M 6097674 18115741), (M 6097664 18115846)])]),
      (B 4 [(B 10 [(B 9 [(CUT4 511 9 12 11 10)])]), (M 40356255 18115741), (M 16320076 6089439)]),
      (B 9 [
        (M 40356255 6089429),
        (B 4 [(B 10 [(CUT4 511 9 12 13 10)]), (M 16319971 6089534), (M 40355355 6090374)]),
        (B 10 [(M 16319971 6089534), (M 18115741 6098039)])])]),
    (B 12 [
      (B 9 [
        (M 40356255 6089564),
        (B 4 [(B 10 [(CUT4 511 9 13 14 10)]), (M 6045175 16365180), (M 6045175 16364060)]),
        (B 4 [(B 10 [(CUT4 511 9 14 13 10)]), (M 6045175 16365275)])]),
      (M 16364090 34152465),
      (M 11414909 34152465),
      (B 3 [
        (B 13 [(M 6045445 16364910), (M 18116686 6097944)]),
        (B 4 [(B 10 [(CUT4 511 9 12 11 10)]), (M 34152465 16365305)]),
        (B 4 [(B 10 [(CUT4 511 9 12 13 10)]), (M 6045145 16365305)])])])]),
  (B 11 [
    (B 12 [
      (M 16344406 34152465),
      (B 15 [(M 6097664 40355445), (M 16364055 42128030)]),
      (B 15 [(M 19022510 34152465), (M 11414774 34152465)]),
      (M 16364055 34152500)]),
    (B 13 [
      (B 4 [(M 18091441 40388250), (B 14 [(M 19022385 11395195)])]),
      (B 3 [(B 14 [(M 19029675 11363200)]), (B 7 [(M 18091441 40388295), (M 18124351 6089429)])]),
      (B 3 [(M 18143940 6069880), (M 18143940 6069850), (B 14 [(M 18091441 6090344)])]),
      (B 4 [(M 40388250 18091441), (M 16319701 34177170), (M 16344376 42128040)])]),
    (M 11414874 18091441),
    (B 4 [
      (B 3 [(B 15 [(M 18136745 6045175)]), (M 19029675 11362390), (M 19029665 11362390)]),
      (B 6 [
        (M 11362285 35063715),
        (B 13 [(M 18091546 6089439), (M 11362285 34185315)]),
        (B 3 [(B 12 [(CUT4 1951 11 14 15 12)]), (M 18091441 35063760), (M 18091441 6089534)])]),
      (B 3 [
        (B 7 [(M 16372200 6069745), (M 16372190 6069850)]),
        (B 15 [(M 18136640 11362390)]),
        (M 6089534 16319701)]),
      (B 3 [(M 18091546 35062815), (M 19029675 11362390), (M 6089429 18091546)])]),
    (B 3 [
      (B 7 [
        (M 34152465 11414909),
        (B 12 [(M 16372200 6069745), (M 18143940 6070690)]),
        (M 18144035 6069745)]),
      (B 12 [
        (M 16364090 34152465),
        (B 13 [(M 19029675 34177205), (M 18136650 6077980)]),
        (M 34152465 14073329)]),
      (B 4 [
        (B 13 [(M 19029800 34177080), (M 18136650 6045175)]),
        (M 19022510 34152465),
        (M 16364060 6045175)]),
      (B 4 [
        (B 12 [(M 16352506 6089439), (M 19029675 11363230)]),
        (B 6 [(M 18091441 35063760), (M 34152465 19002706)])]),
      (M 18091441 6089534)])]),
  (B 12 [
    (B 13 [
      (M 16319701 34177080),
      (B 10 [
        (B 14 [(M 6078265 18135525), (M 11363200 34185585)]),
        (M 11414784 18091546),
        (B 3 [(M 16372200 6069745), (M 19022510 34152465), (M 16372200 14019595)])]),
      (B 6 [(M 11362285 35063760), (M 16319701 34178295), (M 16345231 42126915)]),
      (B 6 [
        (M 34152465 19001611),
        (M 16319701 34178295),
        (B 7 [(M 6097944 18115846), (M 11414774 34152465)])])]),
    (B 15 [
      (B 9 [
        (M 40356255 6089429),
        (M 34178025 11362285),
        (B 4 [(M 18135525 35071040), (M 16319971 6090344), (M 40355355 6090344)])]),
      (M 11414774 34152465),
      (B 3 [
        (M 18135525 6077980),
        (B 4 [(M 6089439 16352506), (M 34152465 16365170)]),
        (M 34178015 14019595)]),
      (B 3 [
        (M 18135525 6077980),
        (M 42126915 6090644),
        (B 4 [(M 16352506 6089439), (M 34152465 16365170)]),
        (B 4 [(M 16372460 14019595), (M 6045145 16365170)])])]),
    (B 15 [
      (M 34152465 14072114),
      (B 3 [(M 18135525 6077980), (B 4 [(M 19029810 11362285)]), (B 4 [(M 16365170 6045145)])]),
      (B 4 [
        (M 16364865 34152770),
        (M 40355355 18144065),
        (B 3 [(M 6077980 18135525), (M 19022480 11362285)])])]),
    (M 11363230 18135525),
    (B 3 [
      (B 7 [(M 18135525 6078250), (M 34152500 11414784), (M 18135560 6077950)]),
      (M 34152465 14072114),
      (M 42126915 6090374),
      (B 4 [(M 16372155 42126950), (M 16364865 42126950), (M 18135560 35038515)]),
      (M 18135560 6045145)])]),
  (B 11 [
    (B 13 [
      (B 9 [(M 14020435 16364055), (M 11363200 34177080), (M 16364055 42127760)]),
      (M 11414784 18091171),
      (M 11362285 18136380),
      (B 6 [(M 34152465 19001611), (M 11362285 34177980), (M 16344376 34152780)])]),
    (B 13 [
      (B 9 [
        (M 11362285 19022115),
        (B 3 [(M 18115876 6097629), (M 34152465 19002841), (M 11362285 19022120)]),
        (M 16363965 42127760)]),
      (M 11414784 18091171),
      (M 11362285 18136380),
      (B 4 [(M 40388250 18091171), (M 40356255 18115876), (M 16319986 34177170)])]),
    (M 11414874 18091171),
    (B 4 [
      (B 3 [(B 15 [(M 16372565 14020435)]), (B 15 [(M 18136370 6045550)]), (M 19029395 11362390)]),
      (B 3 [(M 11362285 35063715), (B 15 [(M 16364865 34152770)]), (M 19022105 11362390)]),
      (B 3 [
        (B 7 [(M 16372470 6069850), (M 16372460 6069850)]),
        (B 15 [(M 18136370 11362390)]),
        (M 6089429 16320076)]),
      (B 6 [
        (M 34152465 19001626),
        (M 11362285 34177980),
        (B 7 [(M 6078355 16363965), (M 16363965 34185680)])])]),
    (B 3 [
      (B 7 [
        (B 13 [(M 18144065 35062815), (M 18136380 6078250)]),
        (M 18143670 6069745),
        (M 18135560 6077950)]),
      (M 34152465 14072114),
      (M 42126950 6090339),
      (B 4 [(M 16372155 42126950), (M 18135560 35038515), (M 16364060 6045445)]),
      (M 18135560 6045145)])]),
  (B 12 [
    (B 9 [(M 19022115 11362285), (M 11362285 34177980), (M 11363200 18135435), (M 16364900 42126825)]),
    (B 9 [
      (M 42126825 6070690),
      (M 16345216 42126825),
      (M 11363200 18135435),
      (B 3 [
        (M 18135435 6077980),
        (B 4 [(M 16352506 42126825), (M 16319671 6090644)]),
        (B 4 [(M 6089529 16352506), (M 40356260 18135435)])])]),
    (M 11362285 18143670),
    (M 11362285 18136380),
    (B 9 [(M 42126825 6090374), (M 16364900 42126825), (M 11362285 34177980), (M 11362285 18136385)])]),
  (B 11 [
    (B 4 [
      (B 10 [(M 16352776 6089529), (M 16372470 14019595), (M 16372460 14019595)]),
      (B 6 [(M 11362285 35064120), (M 40356255 6069880), (M 40356255 18115756)]),
      (B 6 [
        (M 11362285 34177980),
        (B 7 [(M 6078385 16363965), (M 18143630 11362285)]),
        (M 18091141 35062950)])]),
    (B 3 [
      (B 9 [
        (M 11363230 35062905),
        (B 10 [(M 11415999 18091141), (M 40355445 18136655)]),
        (M 11362285 18136340)]),
      (B 10 [
        (M 6078250 16364055),
        (B 6 [(M 18116971 6097629), (M 6097629 16344406)]),
        (M 19029770 11362285)]),
      (B 6 [(M 11362285 35064120), (M 34152465 16344406), (M 14020405 34177080)])]),
    (B 3 [
      (B 10 [(M 16319971 34177170), (M 18115846 6097944), (M 18115846 6097934)]),
      (B 4 [(B 12 [(M 40388285 18091141)]), (M 16319701 34177170), (M 14020405 16363965)]),
      (B 4 [(M 6045445 40388250), (M 16319701 34177170), (M 18977191 34177170)]),
      (B 4 [(M 16372155 6069880), (M 40356255 6069880), (M 16319971 34177170)])]),
    (B 15 [(M 11362285 18136340), (M 11362285 18144035), (M 11414909 18091141)]),
    (B 3 [
      (B 7 [(M 18135530 6078250), (M 18135530 6077980), (M 18091141 11414784)]),
      (B 10 [(M 19029770 11362285), (M 18135530 6078250), (M 34152780 14072084)]),
      (B 4 [(B 12 [(M 40388285 18091141)]), (M 16364090 14020405), (M 16363965 14020405)]),
      (M 18135530 6045445),
      (M 18135530 6045175)])]),
  (B 11 [
    (B 12 [
      (B 9 [(M 40356255 18135425), (M 34178025 11362285), (M 18135425 11363200)]),
      (M 34152465 14072114),
      (M 42127760 6089529)]),
    (B 12 [(M 16344406 34152465), (M 40355445 18143660), (M 16364055 42127760)]),
    (B 12 [
      (B 9 [(M 40356255 18135425), (M 42126815 6090384), (M 18135425 11363200)]),
      (M 16319701 34177170),
      (M 11395225 34152465),
      (M 11363230 34177170)]),
    (B 12 [
      (M 34152465 14072114),
      (B 3 [
        (B 9 [(M 18135425 40356300), (M 18135425 11363200)]),
        (M 6090339 42126815),
        (M 6098034 42126815)]),
      (M 11395225 34152465),
      (B 3 [
        (B 13 [(M 16363965 42127760), (B 4 [(CUT4 49279 9 12 13 10)])]),
        (M 34152465 14073329),
        (M 42126815 6090384)])]),
    (B 4 [
      (M 16372155 42126815),
      (M 16364865 42126815),
      (B 7 [(M 19029665 11362390), (M 11362390 18143660), (M 16372470 42126920)]),
      (B 7 [(M 19029395 11362390), (M 11362285 18144035), (M 16372200 42126815)]),
      (B 7 [(M 6097629 42126815), (M 16372470 42126920), (M 16372200 42126815)])])])])

def cert9 : Cert :=
(B 2 [
  (B 12 [
    (B 13 [(M 18115741 6097674), (M 34155210 14042305), (M 34152780 14042305)]),
    (B 13 [
      (B 10 [(M 14042575 34152465), (M 11404749 18124261), (M 11404749 34152770)]),
      (M 40356300 18115741),
      (M 16319701 42149910)]),
    (B 13 [
      (M 18115741 6097674),
      (B 10 [(M 14042575 34152465), (M 16319986 42149595), (M 11404749 34152770)]),
      (M 11415729 18115741),
      (M 11405064 18123976)]),
    (B 13 [
      (B 4 [
        (B 10 [(M 16372155 14042590), (M 16372155 42149900)]),
        (M 16319971 42149595),
        (M 16322536 42149595)]),
      (M 40356300 18115741),
      (M 11415729 18115741),
      (B 3 [
        (M 42149595 6048010),
        (M 34152465 14042590),
        (B 4 [(B 11 [(CUT4 33023 10 13 14 11)]), (M 35041070 11404749)])])]),
    (B 3 [
      (M 42149595 6047875),
      (M 34152465 14042575),
      (B 8 [(M 35041035 11404784), (M 34155210 11404784), (M 42149630 6047980)]),
      (B 8 [(M 35040945 11404784), (M 34155300 11404784), (M 42149595 6047890)]),
      (B 8 [(M 16322401 42149595), (M 34155300 11404784), (M 34155210 11404784)])])]),
  (B 6 [
    (M 11404749 18124246),
    (B 12 [
      (M 18143625 6069880),
      (M 16319701 34177170),
      (M 11404749 18126811),
      (B 3 [
        (B 13 [(M 16363965 34152500), (M 34155210 11404784)]),
        (B 4 [(M 19032105 34152500), (M 34177170 16319971)]),
        (M 18143660 6069850)])]),
    (B 13 [
      (M 18123976 6089439),
      (B 3 [(M 11385100 35038515), (M 6089529 18123976), (B 10 [(M 11404749 35038520)])]),
      (M 11385100 18146370),
      (M 11405064 18123976)]),
    (B 10 [
      (B 4 [(B 12 [(B 11 [(CUT4 1951 11 14 15 12)])]), (M 34177080 16319701), (M 34177080 16319671)]),
      (B 3 [(M 40378440 6045175), (M 40378440 6045145), (M 11404749 35038505)]),
      (M 11404749 18124261),
      (M 11404749 34152770)]),
    (B 10 [
      (B 11 [(M 18146460 6045445), (B 12 [(M 34177175 16319701), (M 18146495 11385070)])]),
      (B 11 [(B 13 [(M 6089439 18123946)]), (M 16319971 34177175)]),
      (M 11404749 18124261),
      (M 11405054 18123946)])]),
  (B 6 [
    (B 12 [
      (M 34152465 19001611),
      (M 18135525 6077980),
      (M 18135525 11363230),
      (B 7 [
        (M 18135525 6078250),
        (B 8 [(M 16374900 34152500), (M 18135560 11363200)]),
        (M 18135560 6077950)])]),
    (M 11385370 34152465),
    (B 15 [
      (B 8 [
        (M 35040935 11404749),
        (M 34155210 11385100),
        (B 4 [(M 18135525 35071040), (M 35038505 18135525), (M 35040950 11404749)])]),
      (B 3 [
        (B 13 [(M 16363965 34185305), (M 34185305 11405064)]),
        (B 4 [(M 16374890 34152465), (M 18115876 35038515)]),
        (M 18115876 6097634)]),
      (M 11404749 34155200),
      (M 11404749 34152770)]),
    (B 3 [
      (B 4 [(B 14 [(M 34177080 11363200)]), (M 34177080 16319701), (M 16344286 34152465)]),
      (B 4 [(B 14 [(B 12 [(CUT4 3871 6 13 14 7)])]), (M 18979741 11404749), (M 16319671 34177080)]),
      (B 8 [(M 40356255 6069760), (M 18135525 11363230), (M 34155200 11404749)]),
      (B 8 [(M 35040935 11404749), (M 18135525 11363230), (M 34177080 11363200)])]),
    (B 3 [
      (B 4 [
        (B 13 [(M 34155210 11385070)]),
        (B 8 [(M 19012561 34152465), (M 19032230 34152465)]),
        (M 16344286 34152465)]),
      (B 4 [(B 13 [(B 12 [(CUT4 3871 5 6 14 15)])]), (M 18979741 11404749), (M 34152465 16344286)]),
      (B 4 [(M 6089439 16352476), (M 35040945 11385070), (M 35038515 18115846)]),
      (B 8 [(M 35040935 11404749), (M 18135525 11363230), (M 34155210 11385070)])])]),
  (B 6 [
    (B 13 [(M 18091171 35062815), (M 18143670 6069745), (M 34155210 14042305), (M 18091171 11405064)]),
    (M 11385370 34152465),
    (B 13 [
      (B 8 [
        (M 14020435 16363965),
        (B 3 [(M 16322416 6097629), (M 35038515 18115876), (M 16322416 14061989)]),
        (M 11404749 34155200)]),
      (B 4 [
        (M 40356255 18115876),
        (M 16319971 34177170),
        (B 3 [(M 19012561 34152465), (M 14042710 34152465)])]),
      (B 4 [
        (B 14 [(M 16374900 6045145), (M 16352881 34155210)]),
        (M 16319971 34177170),
        (M 16344376 42127770)]),
      (M 11405064 18091171)]),
    (B 3 [
      (B 4 [
        (M 40378440 18091171),
        (B 8 [(M 19012561 34152465), (M 19032230 34152465)]),
        (M 16344286 34152465)]),
      (M 34177080 14020435),
      (M 42149640 6045445),
      (B 8 [(M 16322401 42149640), (M 18094006 11404749), (M 34155200 11404749)]),
      (B 8 [(M 35040935 11404749), (M 18094006 11404749), (M 34177080 11363200)])]),
    (B 3 [
      (B 4 [
        (B 13 [(M 18091171 6100374)]),
        (B 8 [(M 19012561 34152465), (M 19032230 34152465)]),
        (M 16344286 34152465)]),
      (B 4 [(B 13 [(M 18143670 6047875)]), (M 18979741 11404749), (M 14020435 16363965)]),
      (B 4 [(B 13 [(M 16352476 34155210)]), (B 13 [(M 34152465 16355221)]), (M 34152465 16344286)]),
      (B 8 [(M 35040935 11404749), (M 18094006 11404749), (M 34155210 11385070)])])]),
  (B 6 [
    (B 10 [
      (B 12 [
        (M 18135435 6077980),
        (M 11363230 18135435),
        (B 7 [(M 11404749 35071445), (M 11404749 19009996)])]),
      (B 12 [
        (B 14 [(M 11363200 18135435), (M 19001626 34152465)]),
        (M 18135435 11363230),
        (B 4 [(M 40356290 18135435), (M 16364055 34152500), (M 19001491 34152465)])]),
      (M 18091456 11404749),
      (M 34152465 11405054)]),
    (M 11385370 34152465),
    (B 3 [
      (B 4 [(M 34177170 16319971), (M 16344406 34152465), (B 10 [(M 16344376 34152770)])]),
      (B 4 [(M 16319971 34177170), (M 16319701 34177170), (M 18979621 11404749)]),
      (B 14 [(M 16319671 14062269), (M 18135435 6078355), (M 18135435 11363200)]),
      (B 8 [(M 35040935 11404749), (M 18135435 11363230), (M 18135435 11363200)])]),
    (B 3 [
      (M 18135435 6077980),
      (M 42149640 6047875),
      (M 42149640 6045445),
      (B 4 [(M 6089529 16352506), (M 16322401 42149640), (M 34152465 19001626)]),
      (B 8 [(M 35040935 11404749), (M 34155300 11385100), (M 18135435 11363200)])]),
    (B 10 [
      (M 34152465 14042590),
      (B 3 [
        (M 11404749 19009996),
        (B 11 [(M 16319971 6100464), (M 16319971 34177175)]),
        (M 35038505 11404749)]),
      (M 11404749 18124261),
      (M 11404749 34152770)])]),
  (B 6 [
    (B 10 [
      (B 13 [(M 11404749 19009996), (M 18093886 11404749)]),
      (B 13 [(M 35062815 18091141), (M 18093886 11404749)]),
      (M 18091141 11405064),
      (M 18091141 11405054)]),
    (M 11385370 34152465),
    (B 3 [
      (B 4 [(M 34177170 16319971), (M 16344406 34152465), (B 10 [(M 11404749 34152770)])]),
      (B 4 [(M 16319971 34177170), (M 16319701 34177170), (M 18979621 11404749)]),
      (B 13 [(M 18977191 11404749), (M 18115846 6097944), (M 18093886 11404749)]),
      (B 4 [(M 6069880 16372155), (M 40356255 6069880), (M 16319971 34177170)])]),
    (B 3 [
      (B 4 [(B 13 [(M 18091141 6100374)]), (M 16344406 34152465), (M 16363965 6077980)]),
      (B 4 [(B 13 [(M 18091141 6100374)]), (M 34152465 16344406), (M 18979621 11404749)]),
      (B 4 [(B 13 [(M 16352506 34155210)]), (B 13 [(M 34185315 16322401)]), (M 18977191 11404749)]),
      (B 4 [(M 6089529 16352506), (M 35041035 11385100), (M 18091141 35062950)])]),
    (B 10 [(M 34152465 14042590), (M 40378440 18091141), (M 11404749 18124261), (M 11405054 18091141)])]),
  (B 12 [
    (B 4 [
      (B 8 [(M 16372155 6048010), (M 16374900 6045175), (M 18135425 11363200)]),
      (M 18135425 40356255),
      (B 6 [(M 16319971 34177170), (M 6045175 40378440), (M 16319971 42149600)]),
      (B 8 [(M 14061989 16322506), (M 14061989 16322416)])]),
    (B 3 [
      (B 8 [
        (B 13 [(M 18135425 35071050), (M 40356705 18135425)]),
        (M 40356300 18135425),
        (M 11363200 18135425)]),
      (B 8 [(M 6097629 16322536), (M 6100374 16319701), (M 18135425 11363200)]),
      (B 11 [
        (M 16319701 34177170),
        (M 6100464 16319701),
        (B 6 [(M 16319701 42150005), (M 16319701 34177080)])]),
      (M 14062259 34152465)]),
    (B 3 [
      (B 8 [(M 34155300 11385100), (M 34155210 11385100), (M 18135425 11363200)]),
      (B 11 [(M 34152465 16344406), (M 42149630 6100464), (M 42149630 6047980)]),
      (M 34152465 14062259),
      (B 8 [(M 40356255 18135425), (M 34155210 11385100), (M 18135425 11363200)]),
      (B 8 [(M 40356255 18135425), (M 34155300 11385100), (M 18135425 11363200)])]),
    (B 3 [
      (B 10 [
        (B 13 [(M 18143660 40356570)]),
        (B 4 [(M 40356255 18135425), (M 16364055 6077980), (B 8 [(CUT4 49279 7 12 11 8)])]),
        (B 11 [(M 16364055 6077980), (M 18135425 11363605)])]),
      (B 11 [(M 18143660 35041035), (M 34177170 14072924), (M 18143660 6047980)]),
      (M 34152465 14062259),
      (B 4 [(M 18143660 35041035), (B 8 [(M 16372200 6047980)]), (B 8 [(M 6100509 16319671)])]),
      (B 4 [
        (M 6097674 16322401),
        (B 6 [(M 34177170 16319971), (M 11385070 35038515)]),
        (B 8 [(M 18143660 6047890)])])]),
    (B 3 [
      (B 11 [
        (M 42127760 16364055),
        (B 13 [(M 16363965 42127760), (B 4 [(CUT4 49279 7 11 12 8)])]),
        (M 18135530 11363230)]),
      (B 11 [(M 6097629 16322536), (M 34177170 11363230), (M 18135530 11363230)]),
      (M 34152465 14062259),
      (M 42127760 6089529),
      (M 42127760 6089439)])])])

def cert10 : Cert :=
(B 2 [
  (B 13 [
    (B 4 [
      (B 9 [
        (B 14 [(M 16372155 6047890), (M 14042725 34152465)]),
        (M 14042590 34152465),
        (M 11405054 34152465)]),
      (B 9 [(M 16322401 6090384), (M 16323316 6089439), (M 34152465 11405054)]),
      (B 12 [
        (M 6089439 18123976),
        (M 16323346 6089439),
        (B 7 [(M 6089439 42157325), (M 6089439 18123946)])]),
      (M 40353015 18115741)]),
    (B 3 [
      (B 9 [(M 6047875 16364910), (M 6048790 16363965), (M 34152465 11405054)]),
      (M 34152465 14042575),
      (B 7 [(M 6089529 18123976), (M 16363965 14049970), (M 6089529 42157190)]),
      (B 9 [(M 40352925 6090374), (M 40352925 6090344)])]),
    (B 4 [
      (B 9 [(M 16323346 42157200), (M 16323316 42157200), (M 11405054 34152465)]),
      (B 12 [(M 18115741 6097674), (M 16323346 42157200), (M 16364900 42157200)]),
      (M 40353015 18115741),
      (B 9 [(M 14042575 34152465), (M 11412354 18116656), (M 11405054 34152465)]),
      (B 9 [(M 14042575 34152465), (M 11412354 18116686), (M 11405054 34152465)])]),
    (B 3 [
      (M 34152465 14042575),
      (B 4 [
        (B 14 [(M 16374900 14042680)]),
        (B 14 [(M 40356570 18123946)]),
        (B 7 [(M 18123976 6089529), (M 11412344 19001581)])]),
      (B 4 [(M 6045175 16374900), (M 34155210 19002421), (B 9 [(M 34155210 16364870)])]),
      (B 9 [
        (M 6047890 16364865),
        (B 4 [(M 16372155 6047890), (M 6048835 16364055)]),
        (M 34152465 11405054)]),
      (B 9 [
        (B 12 [(M 18123976 40356570)]),
        (B 4 [(B 11 [(CUT4 33023 8 13 12 9)]), (M 40353015 6089429)]),
        (B 11 [(M 40353015 6089429), (M 18115741 11412444)])])]),
    (B 3 [
      (B 4 [(M 40353015 18115741), (M 6047875 16364910), (M 16319671 42149910)]),
      (B 4 [(B 14 [(M 11405064 19012516)]), (B 14 [(M 11405064 18123946)]), (M 16319671 42149910)]),
      (M 42149910 6045175),
      (M 34152465 14042590),
      (B 12 [
        (M 35038235 11405064),
        (M 18123976 11405064),
        (B 4 [(B 11 [(CUT4 33023 8 12 13 9)]), (M 35041070 11405064)])])])]),
  (B 6 [
    (M 11385370 18143625),
    (M 11359855 34177170),
    (B 13 [
      (M 18123976 6089439),
      (B 3 [(M 6070690 40352925), (M 6069880 40352925), (B 9 [(M 6090344 40352925)])]),
      (B 4 [
        (M 16345216 34155210),
        (M 16344406 34152465),
        (B 3 [(M 6090339 16322416), (M 18143625 6069880)])]),
      (M 11405064 18123976)]),
    (B 3 [
      (B 4 [(B 14 [(M 18126691 6090339)]), (M 34177080 16319701), (M 34177080 16319671)]),
      (B 4 [(M 11359855 19032195), (B 14 [(M 34177080 16323316)]), (M 34177080 16319671)]),
      (B 4 [
        (B 9 [(M 16323316 34177080), (M 19033040 34177080)]),
        (M 35063760 11359855),
        (M 34177080 16319671)]),
      (M 18143625 6069760),
      (B 9 [(B 12 [(M 16323346 34177080)]), (M 34178025 11359855), (M 18143625 11385385)])]),
    (B 11 [
      (B 4 [(M 11359855 19032195), (B 13 [(M 40356570 18123946)]), (M 6069850 40352925)]),
      (B 3 [(B 13 [(M 18146370 6070660)]), (M 6069760 40353015), (M 6089429 40353015)]),
      (M 11359855 18146460),
      (M 11359855 34177175)])]),
  (B 13 [
    (B 4 [
      (B 11 [
        (M 11359855 34177170),
        (M 19032105 11359960),
        (B 12 [(M 16352506 6089439), (M 19033050 11359855)])]),
      (B 6 [
        (M 18093871 40378530),
        (M 18093871 35063760),
        (B 11 [(M 18093871 11412444), (M 18093871 40378535)])]),
      (B 6 [(M 18093871 40378530), (M 11359855 35062950), (M 40353015 6069760)])]),
    (B 3 [
      (B 9 [(M 11359855 35063760), (M 40352925 6070660), (M 34152465 11405054)]),
      (B 6 [(M 11359855 34177980), (M 11359855 35062950), (M 34152465 16344286)]),
      (B 7 [
        (M 18146460 11359855),
        (B 9 [(M 18127621 40352925), (M 19033055 11359855)]),
        (M 6097634 18093871)])]),
    (B 3 [
      (B 4 [(M 11359855 19032195), (B 14 [(B 12 [(CUT4 3871 6 13 14 7)])]), (M 16319671 34177080)]),
      (B 4 [(M 35071050 18093871), (M 18093871 35063760), (M 16319671 34177080)]),
      (B 9 [(M 18980521 34177080), (M 34178025 11359855), (M 18093871 6090344)]),
      (B 9 [(B 12 [(M 19033040 34177080)]), (M 34178025 11359855), (M 18093871 6090344)])]),
    (B 4 [
      (B 12 [
        (M 18146370 6045175),
        (B 14 [(M 6045145 18146370), (M 11412354 18093976)]),
        (B 3 [(M 35063750 18146370), (B 6 [(CUT4 3871 5 6 14 15)]), (M 18146370 6045145)])]),
      (B 3 [(M 11359855 35062905), (M 18146370 6045145), (M 6089429 40353015)]),
      (B 3 [(M 16372200 6069745), (M 18146370 6045145), (M 18146370 35038235)]),
      (B 3 [(M 34152465 19012426), (M 11412354 18979711), (M 18146370 6045175)])]),
    (B 4 [
      (B 6 [(M 11359855 34177170), (M 11359855 34178025), (M 11385385 34152465)]),
      (B 3 [(M 11359855 35062905), (M 16364055 14020720), (M 6089429 40353015)]),
      (B 3 [(M 11359855 35063760), (B 6 [(M 16319701 34177170)]), (M 11405064 35038235)]),
      (B 3 [
        (B 11 [(M 11359855 18146460), (M 42128040 16364060)]),
        (M 11405064 18979711),
        (M 6090384 18093871)])])]),
  (B 6 [
    (B 7 [
      (B 15 [(M 34155200 11412444), (M 34152465 11405054)]),
      (M 18143670 6069745),
      (B 9 [(M 35063715 11359855), (M 18136380 11359855), (M 34152465 11405054)]),
      (B 9 [
        (M 35063715 11359855),
        (M 18136380 11359855),
        (B 11 [(M 6069745 40353015), (M 18146495 6070660)])])]),
    (M 11359855 34177980),
    (M 11359855 34177170),
    (B 9 [
      (B 4 [
        (B 14 [(M 6090339 16355221), (M 34177080 11359960)]),
        (B 7 [(B 8 [(CUT4 7711 6 13 14 7)]), (B 8 [(CUT4 7711 5 6 7 15)])]),
        (M 16319671 34177080)]),
      (M 40378440 18091171),
      (M 11385385 34152465),
      (M 11405054 34152465)]),
    (B 3 [
      (B 4 [
        (B 13 [(M 16364865 6080695)]),
        (B 8 [(M 40353015 6080695), (M 11359855 35073845)]),
        (M 16344286 34152465)]),
      (B 4 [(B 7 [(M 11392675 35041035), (M 11412344 35041035)]), (M 34152465 16344286)]),
      (B 4 [
        (B 13 [(M 16352476 34155210)]),
        (B 7 [(B 8 [(CUT4 7711 5 6 14 15)]), (B 8 [(CUT4 7711 5 6 14 15)])]),
        (M 11359855 19022115)]),
      (B 9 [(M 11359855 35063720), (M 18136380 11359855)])])]),
  (B 6 [
    (B 7 [
      (B 14 [(M 19001491 34152465), (M 18093886 11412444), (M 34152465 14042590)]),
      (M 18135435 6077980),
      (M 18135435 6077950),
      (B 9 [(M 35063715 11359855), (M 18136380 11359855), (M 34152465 14042590)])]),
    (M 11359855 34177980),
    (M 11359855 34177170),
    (B 9 [
      (M 42124395 6070690),
      (M 16345216 42124395),
      (B 4 [
        (B 3 [(M 6069880 42124395), (M 6090344 42124395)]),
        (B 3 [(M 35041035 18116701), (M 16322401 6090344)]),
        (M 16344406 34152465)]),
      (M 11405054 34152465)]),
    (B 9 [(M 34152465 14042590), (M 16345186 42124395), (M 11359855 18136380), (M 11405054 34152465)])]),
  (B 6 [
    (B 7 [
      (B 13 [(M 35062815 18091141), (M 18093886 11412444), (M 18091141 11405064)]),
      (B 9 [(M 35063715 11359855), (M 18091141 11405064), (M 18136340 11359855)]),
      (B 9 [
        (M 35063715 11359855),
        (B 4 [(M 16375845 6069745), (M 6069745 40353015)]),
        (M 18136340 11359855)]),
      (M 18143630 6069745)]),
    (M 11359855 34177980),
    (M 11359855 34177170),
    (B 3 [
      (B 4 [(B 13 [(M 16345216 6100374)]), (M 16344406 34152465), (M 16363965 6077980)]),
      (B 4 [(M 34152465 16344406), (B 9 [(M 18091141 11405054)])]),
      (B 4 [(B 13 [(M 16352506 34155210)]), (M 34152465 16344406), (M 11359855 35063760)]),
      (B 7 [(M 6089529 16352506), (M 18123991 6089529), (M 18143630 6069880)])]),
    (B 9 [(M 34152465 14042590), (M 40378440 18091141), (M 11359855 34178025), (M 11405054 18091141)])]),
  (B 6 [
    (B 7 [
      (B 12 [
        (B 8 [(M 42124385 16375035), (M 11359855 18146465)]),
        (B 13 [(M 40352925 18146495), (B 4 [(CUT4 49279 7 11 12 8)])]),
        (B 13 [(M 16364910 42124385), (B 4 [(CUT4 49279 8 13 12 9)])])]),
      (B 9 [
        (M 16364865 42124385),
        (B 4 [(M 16375845 6069745), (M 16364055 42124385), (B 8 [(CUT4 49279 7 12 11 8)])]),
        (M 18136340 11359855)]),
      (B 9 [
        (M 16364865 42124385),
        (B 4 [(M 16375845 6069745), (M 16364055 42124385), (B 8 [(CUT4 49279 8 11 12 9)])]),
        (M 18136340 11359855)]),
      (M 18135425 6077950)]),
    (M 11359855 34177980),
    (M 11359855 34177170),
    (B 9 [(M 34152465 14062259), (M 16364865 42124385), (M 11359855 34178025), (M 11359855 18136340)]),
    (B 9 [(M 34152465 14062259), (M 16364865 42124385), (M 11359855 34178025), (M 11359855 18136340)]),
    (B 9 [
      (M 34152465 14062259),
      (M 16364865 42124385),
      (B 3 [
        (M 18135425 6077950),
        (B 4 [(M 6048820 16364055), (M 6047875 16364910)]),
        (M 34152465 14062394),
        (M 42124385 6090384)]),
      (M 11385385 34152465)])])])

set_option maxHeartbeats 8000000 in
theorem cert_valid_7 : checkCert (setPair m0 1 7) cert7 = true := by decide

set_option maxHeartbeats 8000000 in
theorem cert_valid_8 : checkCert (setPair m0 1 8) cert8 = true := by decide

set_option maxHeartbeats 8000000 in
theorem cert_valid_9 : checkCert (setPair m0 1 9) cert9 = true := by decide

set_option maxHeartbeats 8000000 in
theorem cert_valid_10 : checkCert (setPair m0 1 10) cert10 = true := by decide

lemma prevF_ltN {x : Nat} (hx : x < 16) : prevF x < 16 := by
  simp only [prevF, Nat.blt_eq, beq_iff_eq]; split_ifs <;> omega

lemma nextF_ltN {x : Nat} (hx : x < 16) : nextF x < 16 := by
  simp only [nextF, Nat.blt_eq, beq_iff_eq]; split_ifs <;> omega

def cross4M1 (u : Fin 5) (v : Fin 11) (dir : Bool) (x : Fin 16) : Fin 16 :=
  if hx : x.val < 5 then
    let pos := (x.val + 5 - ((u.val + 1) % 5)) % 5
    if pos = 4 then ⟨5 + v.val, by omega⟩
    else if pos % 2 = 0 then ⟨nextF x.val, nextF_ltN x.isLt⟩
    else ⟨prevF x.val, prevF_ltN x.isLt⟩
  else
    let b0 := x.val - 5
    let pos := if dir then (b0 + 11 - v.val) % 11 else (v.val + 11 - b0) % 11
    if pos = 0 then ⟨u.val, by omega⟩
    else if pos % 2 = 1 then
      ⟨if dir then nextF x.val else prevF x.val, by
        split_ifs
        · exact nextF_ltN x.isLt
        · exact prevF_ltN x.isLt⟩
    else
      ⟨if dir then prevF x.val else nextF x.val, by
        split_ifs
        · exact prevF_ltN x.isLt
        · exact nextF_ltN x.isLt⟩

def cross4M2 (u : Fin 5) (v : Fin 11) (dir : Bool) (x : Fin 16) : Fin 16 :=
  let v' : Nat := if dir then prevF (5 + v.val) else nextF (5 + v.val)
  if hx : x.val < 5 then
    let pos := (x.val + 5 - ((u.val + 1) % 5)) % 5
    if pos = 0 then ⟨v', by
      dsimp only [v']; split_ifs
      · exact prevF_ltN (by omega)
      · exact nextF_ltN (by omega)⟩
    else if pos % 2 = 1 then ⟨nextF x.val, nextF_ltN x.isLt⟩
    else ⟨prevF x.val, prevF_ltN x.isLt⟩
  else
    let b0 := x.val - 5
    let pos := if dir then (b0 + 11 - v.val) % 11 else (v.val + 11 - b0) % 11
    if pos = 10 then ⟨nextF u.val, nextF_ltN (by omega)⟩
    else if pos % 2 = 0 then
      ⟨if dir then nextF x.val else prevF x.val, by
        split_ifs
        · exact nextF_ltN x.isLt
        · exact prevF_ltN x.isLt⟩
    else
      ⟨if dir then prevF x.val else nextF x.val, by
        split_ifs
        · exact prevF_ltN x.isLt
        · exact nextF_ltN x.isLt⟩

lemma cross4_matchings_valid :
    ∀ (u : Fin 5) (v : Fin 11) (dir : Bool) (x : Fin 16),
      let M₁ := cross4M1 u v dir
      let M₂ := cross4M2 u v dir
      let v' : Nat := if dir then prevF (5 + v.val) else nextF (5 + v.val)
      M₁ (M₁ x) = x ∧ M₂ (M₂ x) = x ∧ M₁ x ≠ x ∧ M₂ x ≠ x ∧ M₁ x ≠ M₂ x ∧
      (adjFB x.val (M₁ x).val = true ∨
        (x.val = u.val ∧ (M₁ x).val = 5 + v.val) ∨
        (x.val = 5 + v.val ∧ (M₁ x).val = u.val)) ∧
      (adjFB x.val (M₂ x).val = true ∨
        (x.val = nextF u.val ∧ (M₂ x).val = v') ∨
        (x.val = v' ∧ (M₂ x).val = nextF u.val)) := by
  decide

lemma adjFB_symm : ∀ x y : Fin 16, adjFB x.val y.val = adjFB y.val x.val := by decide
lemma adjFB_irrefl : ∀ x : Fin 16, adjFB x.val x.val = false := by decide
lemma prevF_adjFB : ∀ x : Fin 16, adjFB x.val (prevF x.val) = true := by decide
lemma nextF_adjFB : ∀ x : Fin 16, adjFB x.val (nextF x.val) = true := by decide
lemma nextF_prevF : ∀ x : Fin 16, nextF (prevF x.val) = x.val := by decide
lemma prevF_ne_nextF : ∀ x : Fin 16, prevF x.val ≠ nextF x.val := by decide

lemma evalChoice_entry (m : Vec18) (p x : Nat) :
    evalChoice m p x = prevF x ∨ evalChoice m p x = nextF x ∨ evalChoice m p x = getAt m x := by
  unfold evalChoice
  dsimp only
  by_cases h0 : (p / pow3 x % 3 == 0) = true
  · simp [h0]
  · by_cases h1 : (p / pow3 x % 3 == 1) = true
    · simp [h0, h1]
    · simp [h0, h1]

def mkGraphRaw (mate : Fin 16 → Fin 16) (hinvol : Function.Involutive mate)
    (hnoFix : ∀ x, mate x ≠ x) : SimpleGraph (Fin 16) where
  Adj u v := adjFB u.val v.val = true ∨ mate u = v
  symm := ⟨fun u v h => by
    rcases h with h | h
    · exact Or.inl (by rwa [adjFB_symm])
    · exact Or.inr (by rw [← h, hinvol u])⟩
  loopless := ⟨fun u h => by
    rcases h with h | h
    · rw [adjFB_irrefl] at h; exact Bool.false_ne_true h
    · exact hnoFix u h⟩

instance instDecidableRelMkGraphRaw (mate : Fin 16 → Fin 16) (hinvol : Function.Involutive mate)
    (hnoFix : ∀ x, mate x ≠ x) : DecidableRel (mkGraphRaw mate hinvol hnoFix).Adj :=
  fun u v => inferInstanceAs (Decidable (adjFB u.val v.val = true ∨ mate u = v))

structure ValidMate (mate : Fin 16 → Fin 16) : Prop where
  invol : Function.Involutive mate
  noFix : ∀ x, mate x ≠ x
  noF : ∀ x, adjFB x.val (mate x).val = false
  noDist2 : ∀ x y : Fin 16, adjFB x.val y.val = true → adjFB y.val (mate x).val = false
  cross5 : 5 ≤ (Finset.univ.filter (fun x : Fin 16 => x.val < 5 ∧ 5 ≤ (mate x).val)).card
  noCutA : ∀ (P : Fin 16 → Bool) (u0 u1 u2 u3 : Fin 16),
    (∀ x : Fin 16, x.val < 5 → P x = true) →
    u0 ≠ u1 → u0 ≠ u2 → u0 ≠ u3 → u1 ≠ u2 → u1 ≠ u3 → u2 ≠ u3 →
    P u0 = false → P u1 = false → P u2 = false → P u3 = false →
    (mkGraphRaw mate invol noFix).Adj u0 u1 →
    (mkGraphRaw mate invol noFix).Adj u1 u2 →
    (mkGraphRaw mate invol noFix).Adj u2 u3 →
    (mkGraphRaw mate invol noFix).Adj u3 u0 →
    4 ≤ ({e0 : Sym2 (Fin 16) | ∃ u v : Fin 16,
      e0 = s(u, v) ∧ P u = true ∧ P v = false ∧ (mkGraphRaw mate invol noFix).Adj u v} :
      Set (Sym2 (Fin 16))).ncard
  noCover : ¬ ∃ S T : Finset (Sym2 (Fin 16)),
    let G := mkGraphRaw mate invol noFix
    S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧ S ∪ T = G.edgeFinset ∧
      (∀ v, Even (S.filter (v ∈ ·)).card) ∧ (∀ v, Even (T.filter (v ∈ ·)).card)

def mkGraph {mate : Fin 16 → Fin 16} (hm : ValidMate mate) : SimpleGraph (Fin 16) :=
  mkGraphRaw mate hm.invol hm.noFix

instance instDecidableRelMkGraph {mate : Fin 16 → Fin 16} (hm : ValidMate mate) :
    DecidableRel (mkGraph hm).Adj :=
  instDecidableRelMkGraphRaw mate hm.invol hm.noFix

lemma mkGraph_degree {mate : Fin 16 → Fin 16} (hm : ValidMate mate)
    [DecidableRel (mkGraph hm).Adj] (v : Fin 16) :
    (mkGraph hm).degree v = 3 := by
  let p : Fin 16 := ⟨prevF v.val, prevF_ltN v.isLt⟩
  let q : Fin 16 := ⟨nextF v.val, nextF_ltN v.isLt⟩
  have hpq : p ≠ q := fun h => prevF_ne_nextF v (congrArg Fin.val h)
  have hpm : p ≠ mate v := by
    intro h; have h1 := hm.noF v; rw [← h, prevF_adjFB v] at h1; cases h1
  have hqm : q ≠ mate v := by
    intro h; have h1 := hm.noF v; rw [← h, nextF_adjFB v] at h1; cases h1
  have hnbrs : (mkGraph hm).neighborFinset v = {p, q, mate v} := by
    ext w
    rw [SimpleGraph.mem_neighborFinset]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    change (adjFB v.val w.val = true ∨ mate v = w) ↔ _
    constructor
    · rintro (hadj | hmw)
      · unfold adjFB at hadj
        simp only [Bool.or_eq_true, beq_iff_eq] at hadj
        rcases hadj with h1 | h2
        · exact Or.inl (Fin.ext h1)
        · exact Or.inr (Or.inl (Fin.ext h2))
      · exact Or.inr (Or.inr hmw.symm)
    · rintro (rfl | rfl | rfl)
      · exact Or.inl (prevF_adjFB v)
      · exact Or.inl (nextF_adjFB v)
      · exact Or.inr rfl
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnbrs,
    Finset.card_insert_of_notMem (by simp [hpq, hpm]),
    Finset.card_pair hqm]

lemma ValidMate.forbidB_false {mate : Fin 16 → Fin 16} (hm : ValidMate mate) (x : Fin 16) :
    forbidB x.val (mate x).val = false := by
  unfold forbidB
  have h1 : (x.val == (mate x).val) = false := beq_false_of_ne (fun h => hm.noFix x (Fin.ext h.symm))
  have h2 : adjFB x.val (mate x).val = false := hm.noF x
  have h3 : adjFB (prevF x.val) (mate x).val = false :=
    hm.noDist2 x ⟨prevF x.val, prevF_ltN x.isLt⟩ (prevF_adjFB x)
  have h4 : adjFB (nextF x.val) (mate x).val = false :=
    hm.noDist2 x ⟨nextF x.val, nextF_ltN x.isLt⟩ (nextF_adjFB x)
  simp [h1, h2, h3, h4]

lemma agrees_m0 {mate : Fin 16 → Fin 16} (hm : ValidMate mate) (h0 : mate 0 = 5) :
    Agrees mate m0 := by
  have h := agrees_setPair_raw hm.invol hm.noFix agrees_mEmpty 0
  simpa [m0, h0] using h

lemma cross4_contradiction {mate : Fin 16 → Fin 16} (hm : ValidMate mate) (u : Fin 5)
    (hmuA : 5 ≤ (mate ⟨u.val, by omega⟩).val)
    (_hmu2A : 5 ≤ (mate ⟨nextF u.val, nextF_ltN (by omega)⟩).val)
    (hadj : (mate ⟨nextF u.val, nextF_ltN (by omega)⟩).val = prevF (mate ⟨u.val, by omega⟩).val ∨
            (mate ⟨nextF u.val, nextF_ltN (by omega)⟩).val = nextF (mate ⟨u.val, by omega⟩).val) :
    False := by
  let uN : Fin 16 := ⟨u.val, by omega⟩
  have hmuA' : 5 ≤ (mate uN).val := hmuA
  let u2 : Fin 16 := ⟨nextF u.val, nextF_ltN (by omega)⟩
  let v : Fin 11 := ⟨(mate uN).val - 5, by omega⟩
  have hv_eq : 5 + v.val = (mate uN).val := by dsimp only [v]; omega
  let dir : Bool := decide ((mate u2).val = prevF (mate uN).val)
  have hdir_eq : (mate u2).val = if dir then prevF (5 + v.val) else nextF (5 + v.val) := by
    rw [hv_eq]
    dsimp only [dir]
    rcases hadj with hp | hn
    · rw [if_pos (decide_eq_true hp)]; exact hp
    · by_cases hp : (mate u2).val = prevF (mate uN).val
      · rw [if_pos (decide_eq_true hp)]; exact hp
      · rw [if_neg (by simp [hp])]; exact hn
  apply hm.noCover
  refine even_cover_of_two_matchings (mkGraphRaw mate hm.invol hm.noFix) (mkGraph_degree hm)
    (cross4M1 u v dir) (cross4M2 u v dir) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x; exact (cross4_matchings_valid u v dir x).1
  · intro x; exact (cross4_matchings_valid u v dir x).2.1
  · intro x; exact (cross4_matchings_valid u v dir x).2.2.1
  · intro x; exact (cross4_matchings_valid u v dir x).2.2.2.1
  · intro x; exact (cross4_matchings_valid u v dir x).2.2.2.2.1
  · intro x
    rcases (cross4_matchings_valid u v dir x).2.2.2.2.2.1 with hf | ⟨hx, hm1⟩ | ⟨hx, hm1⟩
    · exact Or.inl hf
    · refine Or.inr (Fin.ext ?_)
      have hxu : x = uN := Fin.ext hx
      rw [hm1, hxu, hv_eq]
    · refine Or.inr (Fin.ext ?_)
      have hxm : x = mate uN := Fin.ext (by rw [hx, hv_eq])
      rw [hm1, hxm, hm.invol uN]
  · intro x
    rcases (cross4_matchings_valid u v dir x).2.2.2.2.2.2 with hf | ⟨hx, hm2⟩ | ⟨hx, hm2⟩
    · exact Or.inl hf
    · refine Or.inr (Fin.ext ?_)
      have hxu : x = u2 := Fin.ext hx
      rw [hm2, hxu, ← hdir_eq]
    · refine Or.inr (Fin.ext ?_)
      have hxm : x = mate u2 := Fin.ext (by rw [hx, ← hdir_eq])
      rw [hm2, hxm, hm.invol u2]

lemma not_createsCross4 {mate : Fin 16 → Fin 16} (hm : ValidMate mate) {m : Vec18}
    (hag : Agrees mate m) (u : Fin 16) : createsCross4 m u.val (mate u).val = false := by
  by_contra h
  have htrue : createsCross4 m u.val (mate u).val = true := Bool.eq_true_of_not_eq_false h
  have hhelper : ∀ (x : Fin 16), x.val < 5 → 5 ≤ (mate x).val →
      ((let a0 := getAt m (prevF x.val)
        let b0 := getAt m (nextF x.val)
        (5 ≤ a0 ∧ a0 < 16 ∧ (a0 = prevF (mate x).val ∨ a0 = nextF (mate x).val)) ∨
        (5 ≤ b0 ∧ b0 < 16 ∧ (b0 = prevF (mate x).val ∨ b0 = nextF (mate x).val)))) → False := by
    intro x hxA hmxA hcond
    rcases hcond with ⟨hAa, hNa, hadja⟩ | ⟨hAb, hNb, hadjb⟩
    · let px : Fin 5 := ⟨prevF x.val, by simp only [prevF, Nat.blt_eq, beq_iff_eq]; split_ifs <;> omega⟩
      have hnpx : nextF px.val = x.val := nextF_prevF x
      have hpa : getAt m px.val = (mate ⟨px.val, by omega⟩).val := by
        rcases hag.1 ⟨px.val, by omega⟩ with hN | heq
        · dsimp only [px] at hN; omega
        · exact heq
      have heqx : (⟨nextF px.val, nextF_ltN (by omega)⟩ : Fin 16) = x := Fin.ext hnpx
      have hsym : (mate x).val = prevF (mate ⟨px.val, by omega⟩).val ∨
                  (mate x).val = nextF (mate ⟨px.val, by omega⟩).val := by
        have hfb : adjFB (mate x).val (mate ⟨px.val, by omega⟩).val = true := by
          unfold adjFB
          simp only [Bool.or_eq_true, beq_iff_eq]
          rw [← hpa]
          exact hadja
        rw [adjFB_symm] at hfb
        unfold adjFB at hfb
        simpa [Bool.or_eq_true, beq_iff_eq] using hfb
      exact cross4_contradiction hm px (by rw [← hpa]; exact hAa) (by rw [heqx]; exact hmxA)
        (by rw [heqx]; exact hsym)
    · let ux : Fin 5 := ⟨x.val, hxA⟩
      let nx : Fin 16 := ⟨nextF x.val, nextF_ltN x.isLt⟩
      have hnb : getAt m nx.val = (mate nx).val := by
        rcases hag.1 nx with hN | heq
        · dsimp only [nx] at hN; omega
        · exact heq
      exact cross4_contradiction hm ux hmxA (by rw [← hnb]; exact hAb)
        (by rw [← hnb]; exact hadjb)
  unfold createsCross4 at htrue
  split_ifs at htrue with h1 h2
  · simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h1
    simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, beq_iff_eq] at htrue
    exact hhelper u h1.1 h1.2 (by
      rcases htrue with ⟨⟨hAa, hNa⟩, ha0⟩ | ⟨⟨hAb, hNb⟩, hb0⟩
      · exact Or.inl ⟨hAa, hNa, ha0⟩
      · exact Or.inr ⟨hAb, hNb, hb0⟩)
  · simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h2
    simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, beq_iff_eq] at htrue
    have hmu := hhelper (mate u) h2.1 (by rw [hm.invol u]; exact h2.2)
    rw [hm.invol u] at hmu
    exact hmu (by
      rcases htrue with ⟨⟨hAa, hNa⟩, ha0⟩ | ⟨⟨hAb, hNb⟩, hb0⟩
      · exact Or.inl ⟨hAa, hNa, ha0⟩
      · exact Or.inr ⟨hAb, hNb, hb0⟩)

lemma not_checkMatchPair {mate : Fin 16 → Fin 16} (hm : ValidMate mate) {m : Vec18}
    (hag : Agrees mate m) (p1 p2 : Nat) : checkMatchPair m p1 p2 = false := by
  by_contra h
  have htrue : checkMatchPair m p1 p2 = true := Bool.eq_true_of_not_eq_false h
  unfold checkMatchPair at htrue
  have hall : ∀ x : Fin 16, checkMatchAt m p1 p2 x.val = true := by
    simp only [Bool.and_eq_true] at htrue
    rcases htrue with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩
    intro x
    fin_cases x <;> assumption
  have hspec : ∀ x : Fin 16,
      evalChoice m p1 x.val < 16 ∧ evalChoice m p2 x.val < 16 ∧
      evalChoice m p1 x.val ≠ x.val ∧ evalChoice m p2 x.val ≠ x.val ∧
      evalChoice m p1 x.val ≠ evalChoice m p2 x.val ∧
      evalChoice m p1 (evalChoice m p1 x.val) = x.val ∧
      evalChoice m p2 (evalChoice m p2 x.val) = x.val := by
    intro x
    have hx := hall x
    unfold checkMatchAt at hx
    simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true', beq_eq_false_iff_ne,
      beq_iff_eq] at hx
    rcases hx with ⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩
    exact ⟨a1, a2, a3, a4, a5, a6, a7⟩
  let M₁ : Fin 16 → Fin 16 := fun x => ⟨evalChoice m p1 x.val, (hspec x).1⟩
  let M₂ : Fin 16 → Fin 16 := fun x => ⟨evalChoice m p2 x.val, (hspec x).2.1⟩
  have hadj : ∀ (p : Nat) (x : Fin 16) (hy : evalChoice m p x.val < 16),
      (mkGraph hm).Adj x ⟨evalChoice m p x.val, hy⟩ := by
    intro p x hy
    rcases evalChoice_entry m p x.val with hpr | hnx | hmt
    · left
      change adjFB x.val (evalChoice m p x.val) = true
      rw [hpr]; exact prevF_adjFB x
    · left
      change adjFB x.val (evalChoice m p x.val) = true
      rw [hnx]; exact nextF_adjFB x
    · right
      rcases hag.1 x with hN | heq
      · omega
      · exact Fin.ext (by rw [← heq, ← hmt])
  apply hm.noCover
  refine even_cover_of_two_matchings (mkGraphRaw mate hm.invol hm.noFix) (mkGraph_degree hm) M₁ M₂ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x; exact Fin.ext (hspec x).2.2.2.2.2.1
  · intro x; exact Fin.ext (hspec x).2.2.2.2.2.2
  · intro x h; exact (hspec x).2.2.1 (congrArg Fin.val h)
  · intro x h; exact (hspec x).2.2.2.1 (congrArg Fin.val h)
  · intro x h; exact (hspec x).2.2.2.2.1 (congrArg Fin.val h)
  · intro x; exact hadj p1 x (hspec x).1
  · intro x; exact hadj p2 x (hspec x).2.1

lemma crossCount_le_possible {mate : Fin 16 → Fin 16} {m : Vec18} (hag : Agrees mate m) :
    (Finset.univ.filter (fun x : Fin 16 => x.val < 5 ∧ 5 ≤ (mate x).val)).card ≤
      countCrossPossible m := by
  let f : Fin 5 → Nat := fun u =>
    let mu := getAt m u.val
    if mu == 16 || Nat.ble 5 mu then 1 else 0
  have hsum : countCrossPossible m = ∑ u : Fin 5, f u := by
    unfold countCrossPossible
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, f, add_zero]
    norm_num
    omega
  rw [hsum]
  let g : Fin 5 → Nat := fun u =>
    if 5 ≤ (mate ⟨u.val, by omega⟩).val then 1 else 0
  have hcard : (Finset.univ.filter (fun x : Fin 16 => x.val < 5 ∧ 5 ≤ (mate x).val)).card =
      ∑ u : Fin 5, g u := by
    have h1 : ∑ u : Fin 5, g u =
        (Finset.univ.filter (fun u : Fin 5 => 5 ≤ (mate ⟨u.val, by omega⟩).val)).card := by
      simp [g]
    rw [h1]
    refine Finset.card_bij (fun x hx => (⟨x.val, (Finset.mem_filter.mp hx).2.1⟩ : Fin 5)) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact hx.2
    · intro x₁ _ x₂ _ h; exact Fin.ext (congrArg (fun z : Fin 5 => z.val) h)
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      refine ⟨⟨u.val, by omega⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨u.isLt, hu⟩
  rw [hcard]
  refine Finset.sum_le_sum fun u _ => ?_
  dsimp only [g, f]
  split_ifs with h1 h2
  · exact le_rfl
  · exfalso
    have h2' : ¬ (getAt m u.val = 16 ∨ 5 ≤ getAt m u.val) := by
      simpa [Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h2
    rcases hag.1 ⟨u.val, by omega⟩ with hN | heq
    · exact h2' (Or.inl hN)
    · exact h2' (Or.inr (by rw [heq]; exact h1))
  · exact Nat.zero_le _
  · exact le_rfl

lemma not_checkCut4 {mate : Fin 16 → Fin 16} (hm : ValidMate mate) {m : Vec18}
    (hag : Agrees mate m) (mask u0 u1 u2 u3 : Nat) : checkCut4 m mask u0 u1 u2 u3 = false := by
  by_contra h
  have htrue : checkCut4 m mask u0 u1 u2 u3 = true := Bool.eq_true_of_not_eq_false h
  unfold checkCut4 at htrue
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq, beq_eq_false_iff_ne] at htrue
  rcases htrue with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hallB, hb0⟩, hb1⟩, hb2⟩, hb3⟩, hb4⟩, hu0⟩, hu1⟩, hu2⟩, hu3⟩, h01⟩, h02⟩, h03⟩, h12⟩, h13⟩, h23⟩, hPu0⟩, hPu1⟩, hPu2⟩, hPu3⟩, ha01⟩, ha12⟩, ha23⟩, ha30⟩, hlt4⟩
  have hall : ∀ x : Fin 16, getAt m x.val = (mate x).val := by
    have hlt : ∀ x : Fin 16, getAt m x.val < 16 := by
      unfold allAssigned at hallB
      simp only [Bool.and_eq_true, Nat.blt_eq] at hallB
      rcases hallB with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩
      intro x; fin_cases x <;> assumption
    intro x
    rcases hag.1 x with hN | heq
    · have := hlt x; omega
    · exact heq
  let P : Fin 16 → Bool := fun x => bitB mask x.val
  have hPA : ∀ x : Fin 16, x.val < 5 → P x = true := by
    intro x hx
    have hcases : x.val = 0 ∨ x.val = 1 ∨ x.val = 2 ∨ x.val = 3 ∨ x.val = 4 := by omega
    rcases hcases with h | h | h | h | h <;> simp [P, h, hb0, hb1, hb2, hb3, hb4]
  let f0 : Fin 16 := ⟨u0, hu0⟩
  let f1 : Fin 16 := ⟨u1, hu1⟩
  let f2 : Fin 16 := ⟨u2, hu2⟩
  let f3 : Fin 16 := ⟨u3, hu3⟩
  have hadj_of_adjM : ∀ (x y : Fin 16), adjM m x.val y.val = true →
      (mkGraphRaw mate hm.invol hm.noFix).Adj x y := by
    intro x y hxy
    unfold adjM at hxy
    simp only [Bool.or_eq_true, beq_iff_eq] at hxy
    rcases hxy with hfb | hmt
    · exact Or.inl hfb
    · rw [hall x] at hmt; exact Or.inr (Fin.ext hmt)
  have hcut4 := hm.noCutA P f0 f1 f2 f3 hPA
    (fun h => h01 (congrArg Fin.val h)) (fun h => h02 (congrArg Fin.val h))
    (fun h => h03 (congrArg Fin.val h)) (fun h => h12 (congrArg Fin.val h))
    (fun h => h13 (congrArg Fin.val h)) (fun h => h23 (congrArg Fin.val h))
    hPu0 hPu1 hPu2 hPu3
    (hadj_of_adjM f0 f1 ha01) (hadj_of_adjM f1 f2 ha12)
    (hadj_of_adjM f2 f3 ha23) (hadj_of_adjM f3 f0 ha30)
  let Fcross : Finset (Fin 16) :=
    Finset.univ.filter (fun x : Fin 16 => (P x != P ⟨nextF x.val, nextF_ltN x.isLt⟩) = true)
  let Mcross : Finset (Fin 16) :=
    Finset.univ.filter (fun x : Fin 16 => (P x && !(P (mate x))) = true)
  let coverSet : Finset (Sym2 (Fin 16)) :=
    Fcross.image (fun x => s(x, (⟨nextF x.val, nextF_ltN x.isLt⟩ : Fin 16))) ∪
    Mcross.image (fun x => s(x, mate x))
  have hsub : ({e0 : Sym2 (Fin 16) | ∃ u v : Fin 16,
      e0 = s(u, v) ∧ P u = true ∧ P v = false ∧ (mkGraphRaw mate hm.invol hm.noFix).Adj u v} :
      Set (Sym2 (Fin 16))) ⊆ (coverSet : Set (Sym2 (Fin 16))) := by
    intro e0 he0
    rcases he0 with ⟨u, v, rfl, hPu, hPv, hadj⟩
    simp only [Finset.mem_coe, coverSet, Finset.mem_union, Finset.mem_image, Fcross, Mcross,
      Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hadj with hfb | hmt
    · left
      unfold adjFB at hfb
      simp only [Bool.or_eq_true, beq_iff_eq] at hfb
      rcases hfb with hpr | hnx
      · have hnv : (⟨nextF v.val, nextF_ltN v.isLt⟩ : Fin 16) = u := Fin.ext (by
          dsimp only; rw [hpr]; exact nextF_prevF u)
        refine ⟨v, ?_, by rw [hnv, Sym2.eq_swap]⟩
        rw [hnv, hPv, hPu]; rfl
      · have hnu : (⟨nextF u.val, nextF_ltN u.isLt⟩ : Fin 16) = v := Fin.ext hnx.symm
        refine ⟨u, ?_, by rw [hnu]⟩
        rw [hnu, hPu, hPv]; rfl
    · right
      refine ⟨u, ?_, by rw [hmt]⟩
      rw [hmt, hPu, hPv]; rfl
  have hncard_le : ({e0 : Sym2 (Fin 16) | ∃ u v : Fin 16,
      e0 = s(u, v) ∧ P u = true ∧ P v = false ∧ (mkGraphRaw mate hm.invol hm.noFix).Adj u v} :
      Set (Sym2 (Fin 16))).ncard ≤ Fcross.card + Mcross.card := by
    have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_coe_finset] at h1
    have h2 : coverSet.card ≤
        (Fcross.image (fun x => s(x, (⟨nextF x.val, nextF_ltN x.isLt⟩ : Fin 16)))).card +
        (Mcross.image (fun x => s(x, mate x))).card :=
      Finset.card_union_le _ _
    have h3 := Finset.card_image_le (s := Fcross) (f := fun x => s(x, (⟨nextF x.val, nextF_ltN x.isLt⟩ : Fin 16)))
    have h4 := Finset.card_image_le (s := Mcross) (f := fun x => s(x, mate x))
    omega
  have hsum_eq : Fcross.card + Mcross.card = checkCutSum m mask := by
    have hFc : Fcross.card = ∑ x : Fin 16,
        (if (P x != P ⟨nextF x.val, nextF_ltN x.isLt⟩) = true then 1 else 0) :=
      Finset.card_filter _ _
    have hMc : Mcross.card = ∑ x : Fin 16,
        (if (P x && !(P (mate x))) = true then 1 else 0) :=
      Finset.card_filter _ _
    rw [hFc, hMc, ← Finset.sum_add_distrib]
    have hcongr : (∑ x : Fin 16,
        ((if (P x != P ⟨nextF x.val, nextF_ltN x.isLt⟩) = true then 1 else 0) +
         (if (P x && !(P (mate x))) = true then 1 else 0))) =
        ∑ x : Fin 16, checkCutAt m mask x.val := by
      refine Finset.sum_congr rfl fun x _ => ?_
      unfold checkCutAt
      dsimp only [P]
      rw [hall x]
    rw [hcongr]
    unfold checkCutSum
    exact sum_fin16_eq (checkCutAt m mask)
  omega

lemma checkCert_sound {mate : Fin 16 → Fin 16} (hm : ValidMate mate) :
    ∀ (t : Cert) (m : Vec18), Agrees mate m → checkCert m t = true → False
  | C, m, hag, hchk => by
    unfold checkCert at hchk
    simp only [Nat.blt_eq] at hchk
    have := crossCount_le_possible hag
    have := hm.cross5
    omega
  | M p1 p2, m, hag, hchk => by
    unfold checkCert at hchk
    rw [not_checkMatchPair hm hag p1 p2] at hchk
    cases hchk
  | CUT4 mask u0 u1 u2 u3, m, hag, hchk => by
    unfold checkCert at hchk
    rw [not_checkCut4 hm hag mask u0 u1 u2 u3] at hchk
    cases hchk
  | B u cs, m, hag, hchk => by
    unfold checkCert at hchk
    simp only [Bool.and_eq_true, Nat.blt_eq, beq_iff_eq] at hchk
    rcases hchk with ⟨⟨huN, hmuN⟩, hch⟩
    let uFin : Fin 16 := ⟨u, huN⟩
    let vFin : Fin 16 := mate uFin
    have hv_cand : isCand m u vFin.val = true := by
      unfold isCand
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq]
      refine ⟨⟨hm.forbidB_false uFin, ?_⟩, not_createsCross4 hm hag uFin⟩
      rcases hag.1 vFin with hN | heq
      · exact hN
      · exfalso
        have hsym := hag.2 vFin uFin (by rw [heq, hm.invol uFin])
        dsimp only [uFin] at hsym
        have := vFin.isLt
        omega
    have hv_mem : vFin.val ∈ validCands m u := by
      unfold validCands
      rw [List.mem_filter]
      refine ⟨?_, hv_cand⟩
      have hN := vFin.isLt
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega
    have hrec : ∀ (vs : List Nat) (ts : List Cert),
        (∀ c ∈ ts, ∀ m', Agrees mate m' → checkCert m' c = true → False) →
        checkCert.checkChildren m u vs ts = true →
        vFin.val ∈ vs → False := by
      intro vs
      induction vs with
      | nil => intro _ _ _ hmem; cases hmem
      | cons w ws ih =>
        intro ts hts hcc hmem
        cases ts with
        | nil => simp [checkCert.checkChildren] at hcc
        | cons c cs' =>
          simp only [checkCert.checkChildren, Bool.and_eq_true] at hcc
          rcases List.mem_cons.mp hmem with rfl | hmem'
          · exact hts c (List.mem_cons_self ..) (setPair m u vFin.val)
              (agrees_setPair_raw hm.invol hm.noFix hag uFin) hcc.1
          · exact ih cs' (fun c' hc' => hts c' (List.mem_cons_of_mem c hc')) hcc.2 hmem'
    exact hrec (validCands m u) cs (fun c _ => checkCert_sound hm c) hch hv_mem

def rotA (r : Fin 5) (x : Fin 16) : Fin 16 :=
  if h : x.val < 5 then ⟨(x.val + r.val) % 5, by omega⟩ else x

def rotB (s : Fin 11) (x : Fin 16) : Fin 16 :=
  if h : x.val < 5 then x else ⟨5 + ((x.val - 5) + s.val) % 11, by omega⟩

def flipB (x : Fin 16) : Fin 16 :=
  if h : x.val < 5 then x else ⟨5 + (11 - (x.val - 5)) % 11, by omega⟩

lemma rotA_props : ∀ r : Fin 5,
    (∀ x y : Fin 16, rotA r x = rotA r y → x = y) ∧
    (∀ x y : Fin 16, adjFB (rotA r x).val (rotA r y).val = adjFB x.val y.val) ∧
    (∀ x : Fin 16, (rotA r x).val < 5 ↔ x.val < 5) := by decide

lemma rotB_props : ∀ s : Fin 11,
    (∀ x y : Fin 16, rotB s x = rotB s y → x = y) ∧
    (∀ x y : Fin 16, adjFB (rotB s x).val (rotB s y).val = adjFB x.val y.val) ∧
    (∀ x : Fin 16, (rotB s x).val < 5 ↔ x.val < 5) := by decide

lemma flipB_props :
    (∀ x y : Fin 16, flipB x = flipB y → x = y) ∧
    (∀ x y : Fin 16, adjFB (flipB x).val (flipB y).val = adjFB x.val y.val) ∧
    (∀ x : Fin 16, (flipB x).val < 5 ↔ x.val < 5) := by decide

lemma validMate_conj {mate : Fin 16 → Fin 16} (hm : ValidMate mate)
    (σ : Fin 16 ≃ Fin 16)
    (hF : ∀ x y : Fin 16, adjFB (σ x).val (σ y).val = adjFB x.val y.val)
    (hA : ∀ x : Fin 16, (σ x).val < 5 ↔ x.val < 5) :
    ValidMate (fun x => σ (mate (σ.symm x))) := by
  have hFsymm : ∀ x y : Fin 16, adjFB (σ.symm x).val (σ.symm y).val = adjFB x.val y.val := by
    intro x y; simpa using (hF (σ.symm x) (σ.symm y)).symm
  have hAsymm : ∀ x : Fin 16, (σ.symm x).val < 5 ↔ x.val < 5 := by
    intro x; simpa using (hA (σ.symm x)).symm
  have hinv' : Function.Involutive (fun x => σ (mate (σ.symm x))) := fun x => by
    dsimp only; rw [Equiv.symm_apply_apply, hm.invol, Equiv.apply_symm_apply]
  have hnf' : ∀ x, σ (mate (σ.symm x)) ≠ x := fun x h => by
    have := congrArg σ.symm h; simp only [Equiv.symm_apply_apply] at this
    exact hm.noFix (σ.symm x) this
  refine ⟨hinv', hnf', ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    have := hF (σ.symm x) (mate (σ.symm x))
    rw [Equiv.apply_symm_apply] at this; rw [this, hm.noF]
  · intro x y hxy
    have h1 : adjFB (σ.symm x).val (σ.symm y).val = true := by rwa [hFsymm]
    have h2 := hm.noDist2 (σ.symm x) (σ.symm y) h1
    have h3 := hF (σ.symm y) (mate (σ.symm x))
    rw [Equiv.apply_symm_apply] at h3; rw [h3, h2]
  · have hcard : (Finset.univ.filter (fun x : Fin 16 => x.val < 5 ∧ 5 ≤ (σ (mate (σ.symm x))).val)).card =
        (Finset.univ.filter (fun x : Fin 16 => x.val < 5 ∧ 5 ≤ (mate x).val)).card := by
      refine Finset.card_bij (fun x _ => σ.symm x) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        refine ⟨(hAsymm x).mpr hx.1, ?_⟩
        by_contra hlt; have := (hA (mate (σ.symm x))).mpr (by omega); omega
      · intro x₁ _ x₂ _ h; exact σ.symm.injective h
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        refine ⟨σ y, ?_, σ.symm_apply_apply y⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
        refine ⟨(hA y).mpr hy.1, ?_⟩
        by_contra hlt; have := (hA (mate y)).mp (by omega); omega
    rw [hcard]; exact hm.cross5
  · intro P u0 u1 u2 u3 hPA h01 h02 h03 h12 h13 h23 hPu0 hPu1 hPu2 hPu3 ha01 ha12 ha23 ha30
    let Q : Fin 16 → Bool := fun x => P (σ x)
    have hQA : ∀ x : Fin 16, x.val < 5 → Q x = true := fun x hx => hPA (σ x) ((hA x).mpr hx)
    have hadj_pull : ∀ a b : Fin 16,
        (mkGraphRaw (fun x => σ (mate (σ.symm x))) hinv' hnf').Adj a b →
        (mkGraphRaw mate hm.invol hm.noFix).Adj (σ.symm a) (σ.symm b) := by
      intro a b hab
      rcases hab with hfb | hmt
      · exact Or.inl (by rw [hFsymm a b]; exact hfb)
      · exact Or.inr (by have := congrArg σ.symm hmt; simpa using this)
    have hQcut := hm.noCutA Q (σ.symm u0) (σ.symm u1) (σ.symm u2) (σ.symm u3) hQA
      (fun h => h01 (σ.symm.injective h)) (fun h => h02 (σ.symm.injective h))
      (fun h => h03 (σ.symm.injective h)) (fun h => h12 (σ.symm.injective h))
      (fun h => h13 (σ.symm.injective h)) (fun h => h23 (σ.symm.injective h))
      (by dsimp only [Q]; simpa using hPu0) (by dsimp only [Q]; simpa using hPu1)
      (by dsimp only [Q]; simpa using hPu2) (by dsimp only [Q]; simpa using hPu3)
      (hadj_pull u0 u1 ha01) (hadj_pull u1 u2 ha12)
      (hadj_pull u2 u3 ha23) (hadj_pull u3 u0 ha30)
    let fSym : Sym2 (Fin 16) → Sym2 (Fin 16) := Sym2.map σ
    have himg : fSym '' ({e0 : Sym2 (Fin 16) | ∃ u v : Fin 16,
        e0 = s(u, v) ∧ Q u = true ∧ Q v = false ∧ (mkGraphRaw mate hm.invol hm.noFix).Adj u v} :
        Set (Sym2 (Fin 16))) =
        ({e0 : Sym2 (Fin 16) | ∃ u v : Fin 16,
        e0 = s(u, v) ∧ P u = true ∧ P v = false ∧
        (mkGraphRaw (fun x => σ (mate (σ.symm x))) hinv' hnf').Adj u v} :
        Set (Sym2 (Fin 16))) := by
      ext e0
      simp only [Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨e1, ⟨u, v, rfl, hQu, hQv, hadj⟩, rfl⟩
        refine ⟨σ u, σ v, rfl, hQu, hQv, ?_⟩
        rcases hadj with hfb | hmt
        · exact Or.inl (by rw [hF u v]; exact hfb)
        · exact Or.inr (by simp [hmt])
      · rintro ⟨u, v, rfl, hPu, hPv, hadj⟩
        refine ⟨s(σ.symm u, σ.symm v), ⟨σ.symm u, σ.symm v, rfl, ?_, ?_, hadj_pull u v hadj⟩, by simp [fSym]⟩
        · dsimp only [Q]; simpa using hPu
        · dsimp only [Q]; simpa using hPv
    rw [← himg, Set.ncard_image_of_injective _ (Sym2.map.injective σ.injective)]
    exact hQcut
  · classical
    rintro ⟨S, T, hS, hT, hST, hSe, hTe⟩
    apply hm.noCover
    let fSym : Sym2 (Fin 16) → Sym2 (Fin 16) := Sym2.map σ.symm
    have hadj_iff : ∀ u v : Fin 16,
        (adjFB u.val v.val = true ∨ mate u = v) ↔
        (adjFB (σ u).val (σ v).val = true ∨ σ (mate (σ.symm (σ u))) = σ v) := by
      intro u v; rw [hF u v, Equiv.symm_apply_apply]
      constructor
      · rintro (h | h); exact Or.inl h; exact Or.inr (congrArg σ h)
      · rintro (h | h); exact Or.inl h; exact Or.inr (σ.injective h)
    have hmem_edge : ∀ e : Sym2 (Fin 16),
        fSym e ∈ (mkGraphRaw mate hm.invol hm.noFix).edgeFinset ↔
          e ∈ (mkGraphRaw (fun x => σ (mate (σ.symm x))) hinv' hnf').edgeFinset := by
      intro e
      induction e using Sym2.ind with
      | _ u v =>
        simp only [fSym, Sym2.map_mk, SimpleGraph.mem_edgeFinset]
        change (adjFB (σ.symm u).val (σ.symm v).val = true ∨ mate (σ.symm u) = σ.symm v) ↔
          (adjFB u.val v.val = true ∨ σ (mate (σ.symm u)) = v)
        have := hadj_iff (σ.symm u) (σ.symm v); simpa using this
    have hcard_filt : ∀ (U : Finset (Sym2 (Fin 16))) (v : Fin 16),
        ((U.image fSym).filter (v ∈ ·)).card = (U.filter (σ v ∈ ·)).card := by
      intro U v
      refine Finset.card_bij (fun e _ => Sym2.map σ e) ?_ ?_ ?_
      · intro e he
        simp only [Finset.mem_filter, Finset.mem_image] at he ⊢
        rcases he with ⟨⟨e', he', rfl⟩, hv⟩
        have hcomp : Sym2.map σ (fSym e') = e' := by
          induction e' using Sym2.ind with | _ u w => simp [fSym]
        rw [hcomp]; refine ⟨he', ?_⟩
        induction e' using Sym2.ind with
        | _ u w =>
          simp only [fSym, Sym2.map_mk, Sym2.mem_iff] at hv ⊢
          rcases hv with rfl | rfl
          · exact Or.inl (by simp)
          · exact Or.inr (by simp)
      · intro e₁ _ e₂ _ h; exact Sym2.map.injective σ.injective h
      · intro e he
        simp only [Finset.mem_filter] at he
        refine ⟨fSym e, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_image]
          refine ⟨⟨e, he.1, rfl⟩, ?_⟩
          induction e using Sym2.ind with
          | _ u w =>
            simp only [fSym, Sym2.map_mk, Sym2.mem_iff] at he ⊢
            rcases he.2 with h | h
            · exact Or.inl (by rw [← h]; simp)
            · exact Or.inr (by rw [← h]; simp)
        · induction e using Sym2.ind with | _ u w => simp [fSym]
    refine ⟨S.image fSym, T.image fSym, ?_, ?_, ?_, ?_, ?_⟩
    · intro e he; rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩; exact (hmem_edge e').mpr (hS he')
    · intro e he; rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩; exact (hmem_edge e').mpr (hT he')
    · ext e; simp only [Finset.mem_union, Finset.mem_image]
      constructor
      · rintro (⟨e', he', rfl⟩ | ⟨e', he', rfl⟩)
        · exact (hmem_edge e').mpr (hS he')
        · exact (hmem_edge e').mpr (hT he')
      · intro he
        let e' := Sym2.map σ e
        have hfe' : fSym e' = e := by induction e using Sym2.ind with | _ u w => simp [e', fSym]
        have he'G : e' ∈ S ∪ T := by rw [hST]; rw [← hfe'] at he; exact (hmem_edge e').mp he
        rcases Finset.mem_union.mp he'G with h1 | h2
        · exact Or.inl ⟨e', h1, hfe'⟩
        · exact Or.inr ⟨e', h2, hfe'⟩
    · intro v; rw [hcard_filt S v]; exact hSe (σ v)
    · intro v; rw [hcard_filt T v]; exact hTe (σ v)

lemma exists_adj_of_card_ge5 (P : Fin 5 → Bool)
    (h : 5 ≤ (Finset.univ.filter (fun x : Fin 5 => P x = true)).card) :
    ∃ x : Fin 5, P x = true ∧ P ⟨(x.val + 1) % 5, Nat.mod_lt _ (by omega)⟩ = true := by
  by_contra hall
  push Not at hall
  let c : Fin 5 → Nat := fun x => if P x = true then 1 else 0
  have hsum : (Finset.univ.filter (fun x : Fin 5 => P x = true)).card =
      c 0 + c 1 + c 2 + c 3 + c 4 := by
    rw [Finset.card_filter]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    change c 0 + (c 1 + (c 2 + (c 3 + c 4))) = _
    omega
  have hpair : ∀ x : Fin 5, c x + c ⟨(x.val + 1) % 5, Nat.mod_lt _ (by omega)⟩ ≤ 1 := by
    intro x
    have hx := hall x
    dsimp only [c]
    split_ifs with h1 h2
    · exact absurd h2 (hx h1)
    · omega
    · omega
    · omega
  have p0 := hpair 0
  have p1 := hpair 1
  have p2 := hpair 2
  have p3 := hpair 3
  have p4 := hpair 4
  change c 0 + c 1 ≤ 1 at p0
  change c 1 + c 2 ≤ 1 at p1
  change c 2 + c 3 ≤ 1 at p2
  change c 3 + c 4 ≤ 1 at p3
  change c 4 + c 0 ≤ 1 at p4
  omega

lemma validMate_false {mate : Fin 16 → Fin 16} (hm : ValidMate mate) : False := by
  let P : Fin 5 → Bool := fun x => decide (5 ≤ (mate ⟨x.val, by omega⟩).val)
  have hP5 : 5 ≤ (Finset.univ.filter (fun x : Fin 5 => P x = true)).card := by
    have hcard : (Finset.univ.filter (fun x : Fin 5 => P x = true)).card =
        (Finset.univ.filter (fun x : Fin 16 => x.val < 5 ∧ 5 ≤ (mate x).val)).card := by
      refine Finset.card_bij (fun x _ => (⟨x.val, by omega⟩ : Fin 16)) ?_ ?_ ?_
      · intro x hx
        simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hx ⊢
        exact ⟨x.isLt, hx⟩
      · intro x₁ _ x₂ _ h; exact Fin.ext (congrArg (fun z : Fin 16 => z.val) h)
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        refine ⟨⟨y.val, hy.1⟩, ?_, rfl⟩
        simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
        exact hy.2
    rw [hcard]; exact hm.cross5
  obtain ⟨x0, hx0_1, hx0_2⟩ := exists_adj_of_card_ge5 P hP5
  simp only [P, decide_eq_true_eq] at hx0_1 hx0_2
  let x0_N : Fin 16 := ⟨x0.val, by omega⟩
  let x1_N : Fin 16 := ⟨(x0.val + 1) % 5, by omega⟩
  have hx0_ge : 5 ≤ (mate x0_N).val := hx0_1
  have hx1_ge : 5 ≤ (mate x1_N).val := hx0_2
  let r : Fin 5 := ⟨(5 - x0.val) % 5, Nat.mod_lt _ (by omega)⟩
  let s : Fin 11 := ⟨(11 - ((mate x0_N).val - 5)) % 11, Nat.mod_lt _ (by omega)⟩
  let σA : Fin 16 ≃ Fin 16 := Equiv.ofBijective (rotA r) (Finite.injective_iff_bijective.mp (rotA_props r).1)
  let σB : Fin 16 ≃ Fin 16 := Equiv.ofBijective (rotB s) (Finite.injective_iff_bijective.mp (rotB_props s).1)
  let mA := fun x => σA (mate (σA.symm x))
  have hmA : ValidMate mA := validMate_conj hm σA (rotA_props r).2.1 (rotA_props r).2.2
  let m1 := fun x => σB (mA (σB.symm x))
  have hm1 : ValidMate m1 := validMate_conj hmA σB (rotB_props s).2.1 (rotB_props s).2.2
  have hm1_0 : m1 0 = 5 := by
    have hσA_x0 : σA x0_N = 0 := by
      apply Fin.ext; change (rotA r x0_N).val = 0
      unfold rotA; rw [dif_pos (show x0_N.val < 5 from x0.isLt)]
      dsimp only [r, x0_N]; omega
    have hσB_0 : σB 0 = 0 := by
      apply Fin.ext; change (rotB s 0).val = 0; unfold rotB; simp
    have hσA_mx0 : σA (mate x0_N) = mate x0_N := by
      apply Fin.ext; change (rotA r (mate x0_N)).val = (mate x0_N).val
      unfold rotA; rw [dif_neg (by omega)]
    have hσB_mx0 : σB (mate x0_N) = 5 := by
      apply Fin.ext; change (rotB s (mate x0_N)).val = 5
      unfold rotB; rw [dif_neg (by omega)]
      dsimp only [s]; omega
    have h1 : σB.symm 0 = 0 := σB.symm_apply_eq.mpr hσB_0.symm
    have h2 : σA.symm 0 = x0_N := σA.symm_apply_eq.mpr hσA_x0.symm
    dsimp only [m1, mA]
    rw [h1, h2, hσA_mx0, hσB_mx0]
  have hm1_1_ge : 5 ≤ (m1 1).val := by
    have hσA_x1 : σA x1_N = 1 := by
      apply Fin.ext; change (rotA r x1_N).val = 1
      unfold rotA; rw [dif_pos (by dsimp only [x1_N]; omega)]
      dsimp only [r, x1_N]; omega
    have hσB_1 : σB 1 = 1 := by
      apply Fin.ext; change (rotB s 1).val = 1; unfold rotB; simp
    have hσA_mx1 : σA (mate x1_N) = mate x1_N := by
      apply Fin.ext; change (rotA r (mate x1_N)).val = (mate x1_N).val
      unfold rotA; rw [dif_neg (by omega)]
    have h1 : σB.symm 1 = 1 := σB.symm_apply_eq.mpr hσB_1.symm
    have h2 : σA.symm 1 = x1_N := σA.symm_apply_eq.mpr hσA_x1.symm
    dsimp only [m1, mA]
    rw [h1, h2, hσA_mx1]
    change 5 ≤ (rotB s (mate x1_N)).val
    unfold rotB; rw [dif_neg (by omega)]
    dsimp only; omega
  let σfB : Fin 16 ≃ Fin 16 := Equiv.ofBijective flipB (Finite.injective_iff_bijective.mp flipB_props.1)
  let m2 := fun x => σfB (m1 (σfB.symm x))
  have hm2 : ValidMate m2 := validMate_conj hm1 σfB flipB_props.2.1 flipB_props.2.2
  have hfalse_of_norm : ∀ (mn : Fin 16 → Fin 16) (hmn : ValidMate mn),
      mn 0 = 5 → 5 ≤ (mn 1).val → (mn 1).val ≤ 10 → False := by
    intro mn hmn hmn0 hge hle
    have hneA : (mn 1).val ≠ 5 := by
      intro hA0
      have h1A : mn 1 = 5 := Fin.ext hA0
      have h01 : (0 : Fin 16) = 1 := hmn.invol.injective (by rw [hmn0, h1A])
      exact (by decide : (0 : Fin 16) ≠ 1) h01
    have hneA1 : (mn 1).val ≠ 6 := by
      intro hA1
      have h0' : (⟨(0 : Fin 5).val, by omega⟩ : Fin 16) = 0 := rfl
      have h1' : (⟨nextF (0 : Fin 5).val, nextF_ltN (by omega)⟩ : Fin 16) = 1 := rfl
      exact cross4_contradiction hmn 0
        (by rw [h0', hmn0]; decide)
        (by rw [h1']; omega)
        (Or.inr (by rw [h0', h1', hmn0, hA1]; decide))
    have hag1 := agrees_setPair_raw hmn.invol hmn.noFix (agrees_m0 hmn hmn0) 1
    have hcases : (mn 1).val = 7 ∨ (mn 1).val = 8 ∨ (mn 1).val = 9 ∨ (mn 1).val = 10 := by omega
    rcases hcases with hv7 | hv8 | hv9 | hv10
    · rw [hv7] at hag1
      exact checkCert_sound hmn cert7 (setPair m0 1 7) hag1 cert_valid_7
    · rw [hv8] at hag1
      exact checkCert_sound hmn cert8 (setPair m0 1 8) hag1 cert_valid_8
    · rw [hv9] at hag1
      exact checkCert_sound hmn cert9 (setPair m0 1 9) hag1 cert_valid_9
    · rw [hv10] at hag1
      exact checkCert_sound hmn cert10 (setPair m0 1 10) hag1 cert_valid_10
  by_cases hle : (m1 1).val ≤ 10
  · exact hfalse_of_norm m1 hm1 hm1_0 hm1_1_ge hle
  · have hm2_0 : m2 0 = 5 := by
      have h0 : σfB 0 = 0 := by decide
      have hA0 : σfB 5 = 5 := by decide
      have h0s : σfB.symm 0 = 0 := σfB.symm_apply_eq.mpr h0.symm
      dsimp only [m2]; rw [h0s, hm1_0, hA0]
    have hm2_range : 5 ≤ (m2 1).val ∧ (m2 1).val ≤ 10 := by
      have h1 : σfB 1 = 1 := by decide
      have h1s : σfB.symm 1 = 1 := σfB.symm_apply_eq.mpr h1.symm
      dsimp only [m2]; rw [h1s]
      change 5 ≤ (flipB (m1 1)).val ∧ (flipB (m1 1)).val ≤ 10
      unfold flipB; rw [dif_neg (by omega)]
      dsimp only
      have hN := (m1 1).isLt
      omega
    exact hfalse_of_norm m2 hm2 hm2_0 hm2_range.1 hm2_range.2

theorem refute {V : Type} [Fintype V] [DecidableEq V]
    (G F : SimpleGraph V) [DecidableRel G.Adj]
    (mate : V → V) {a1 a2 : V} (c1 : F.Walk a1 a1) (c2 : F.Walk a2 a2)
    (hc1 : c1.IsCycle) (hc2 : c2.IsCycle) (hl1 : c1.length = 5) (hl2 : c2.length = 11)
    (hdisj : Disjoint c1.toSubgraph.verts c2.toSubgraph.verts)
    (hcover : ∀ v : V, v ∈ c1.toSubgraph.verts ∨ v ∈ c2.toSubgraph.verts)
    (hF : ∀ v, (F.neighborSet v).ncard = 2)
    (hm : Function.Involutive mate) (hn : ∀ v, mate v ≠ v)
    (hsep : ∀ v, ¬ F.Adj v (mate v)) (ha : ∀ u v, G.Adj u v ↔ F.Adj u v ∨ mate u = v)
    (htri : G.CliqueFree 3)
    (hcut : ∀ L : Set V,
      (∃ a, ∃ p : G.Walk a a, p.IsCycle ∧ p.toSubgraph.verts ⊆ L) →
      (∃ a, ∃ p : G.Walk a a, p.IsCycle ∧ p.toSubgraph.verts ⊆ Lᶜ) →
      4 ≤ ({f : Sym2 V | ∃ a b, f = s(a, b) ∧ a ∈ L ∧ b ∉ L ∧ G.Adj a b} : Set (Sym2 V)).ncard)
    (hNp : ¬ ∃ S T : Finset (Sym2 V), S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧
      S ∪ T = G.edgeFinset ∧ (∀ v, Even (S.filter (v ∈ ·)).card) ∧ (∀ v, Even (T.filter (v ∈ ·)).card)) :
    False := by
  classical
  let eFun : Fin 16 → V := fun x =>
    if x.val < 5 then c1.getVert x.val else c2.getVert (x.val - 5)
  have heFun_mem1 : ∀ x : Fin 16, x.val < 5 → eFun x ∈ c1.toSubgraph.verts := by
    intro x hx
    dsimp only [eFun]; rw [if_pos hx]
    exact (mem_cycle_verts_iff hc1 _).mpr ⟨x.val, by omega, rfl⟩
  have heFun_mem2 : ∀ x : Fin 16, ¬ (x.val < 5) → eFun x ∈ c2.toSubgraph.verts := by
    intro x hx
    dsimp only [eFun]; rw [if_neg hx]
    exact (mem_cycle_verts_iff hc2 _).mpr ⟨x.val - 5, by omega, rfl⟩
  have heInj : Function.Injective eFun := by
    intro x y hxy
    by_cases hx : x.val < 5 <;> by_cases hy : y.val < 5
    · dsimp only [eFun] at hxy; rw [if_pos hx, if_pos hy] at hxy
      exact Fin.ext (cycle_getVert_inj hc1 (by omega) (by omega) hxy)
    · exfalso; have h1 := heFun_mem1 x hx; have h2 := heFun_mem2 y hy
      rw [hxy] at h1; exact Set.disjoint_left.mp hdisj h1 h2
    · exfalso; have h1 := heFun_mem1 y hy; have h2 := heFun_mem2 x hx
      rw [← hxy] at h1; exact Set.disjoint_left.mp hdisj h1 h2
    · dsimp only [eFun] at hxy; rw [if_neg hx, if_neg hy] at hxy
      have hsub := cycle_getVert_inj hc2 (by omega) (by omega) hxy
      exact Fin.ext (by omega)
  have heSurj : Function.Surjective eFun := by
    intro v
    rcases hcover v with hv1 | hv2
    · obtain ⟨i, hi, rfl⟩ := (mem_cycle_verts_iff hc1 v).mp hv1
      refine ⟨⟨i, by omega⟩, ?_⟩; dsimp only [eFun]; rw [if_pos (by omega)]
    · obtain ⟨j, hj, rfl⟩ := (mem_cycle_verts_iff hc2 v).mp hv2
      refine ⟨⟨5 + j, by omega⟩, ?_⟩; dsimp only [eFun]; rw [if_neg (by omega)]; simp
  let e : Fin 16 ≃ V := Equiv.ofBijective eFun ⟨heInj, heSurj⟩
  have hF_fwd : ∀ x : Fin 16, F.Adj (e x) (e ⟨nextF x.val, nextF_ltN x.isLt⟩) := by
    intro x
    change F.Adj (eFun x) (eFun ⟨nextF x.val, nextF_ltN x.isLt⟩)
    by_cases hx : x.val < 5
    · have hnx : nextF x.val < 5 := by simp only [nextF, Nat.blt_eq, beq_iff_eq]; split_ifs <;> omega
      dsimp only [eFun]; rw [if_pos hx, if_pos hnx]
      have hmod : nextF x.val = (x.val + 1) % c1.length := by
        rw [hl1]; simp only [nextF, Nat.blt_eq, beq_iff_eq]; split_ifs <;> omega
      rw [hmod]; exact cycle_adj_succ (by omega)
    · have hnx : ¬ (nextF x.val < 5) := by simp only [nextF, Nat.blt_eq, beq_iff_eq]; split_ifs <;> omega
      dsimp only [eFun]; rw [if_neg hx, if_neg hnx]
      have hmod : nextF x.val - 5 = ((x.val - 5) + 1) % c2.length := by
        rw [hl2]; simp only [nextF, Nat.blt_eq, beq_iff_eq]; split_ifs <;> omega
      rw [hmod]; exact cycle_adj_succ (by omega)
  have hF_bwd : ∀ x : Fin 16, F.Adj (e x) (e ⟨prevF x.val, prevF_ltN x.isLt⟩) := by
    intro x
    have hpn : nextF (prevF x.val) = x.val := nextF_prevF x
    have h := hF_fwd ⟨prevF x.val, prevF_ltN x.isLt⟩
    have heq : (⟨nextF (prevF x.val), nextF_ltN (prevF_ltN x.isLt)⟩ : Fin 16) = x := Fin.ext hpn
    rw [heq] at h; exact h.symm
  have hF_iff : ∀ x y : Fin 16, F.Adj (e x) (e y) ↔ adjFB x.val y.val = true := by
    intro x y
    let p : Fin 16 := ⟨prevF x.val, prevF_ltN x.isLt⟩
    let q : Fin 16 := ⟨nextF x.val, nextF_ltN x.isLt⟩
    have hpq : e p ≠ e q := fun h => prevF_ne_nextF x (congrArg Fin.val (e.injective h))
    have hpair_sub : ({e p, e q} : Set V) ⊆ F.neighborSet (e x) := by
      intro w hw
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl
      · exact hF_bwd x
      · exact hF_fwd x
    have hpair_ncard : ({e p, e q} : Set V).ncard = 2 := Set.ncard_pair hpq
    have hnbr_eq : ({e p, e q} : Set V) = F.neighborSet (e x) :=
      Set.eq_of_subset_of_ncard_le hpair_sub (by rw [hpair_ncard, hF (e x)]) (Set.toFinite _)
    constructor
    · intro hadj
      have hmem : e y ∈ ({e p, e q} : Set V) := hnbr_eq.symm ▸ hadj
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      rcases hmem with h1 | h2
      · have hy : y = p := e.injective h1; rw [hy]; exact prevF_adjFB x
      · have hy : y = q := e.injective h2; rw [hy]; exact nextF_adjFB x
    · intro hadj
      unfold adjFB at hadj
      simp only [Bool.or_eq_true, beq_iff_eq] at hadj
      rcases hadj with h1 | h2
      · have hy : y = p := Fin.ext h1; rw [hy]; exact hF_bwd x
      · have hy : y = q := Fin.ext h2; rw [hy]; exact hF_fwd x
  let m : Fin 16 → Fin 16 := fun x => e.symm (mate (e x))
  have hm_invol : Function.Involutive m := fun x => by
    dsimp only [m]; rw [Equiv.apply_symm_apply, hm, Equiv.symm_apply_apply]
  have hm_noFix : ∀ x, m x ≠ x := fun x h => by
    have := congrArg e h; simp only [m, Equiv.apply_symm_apply] at this; exact hn (e x) this
  have hm_noF : ∀ x, adjFB x.val (m x).val = false := by
    intro x; by_contra h
    have ht : adjFB x.val (m x).val = true := Bool.eq_true_of_not_eq_false h
    have hf := (hF_iff x (m x)).mpr ht
    simp only [m, Equiv.apply_symm_apply] at hf; exact hsep (e x) hf
  have hm_noDist2 : ∀ x y : Fin 16, adjFB x.val y.val = true → adjFB y.val (m x).val = false := by
    intro x y hxy; by_contra h
    have hyz : adjFB y.val (m x).val = true := Bool.eq_true_of_not_eq_false h
    have hGxy : G.Adj (e x) (e y) := (ha _ _).mpr (Or.inl ((hF_iff x y).mpr hxy))
    have hGyz : G.Adj (e y) (e (m x)) := (ha _ _).mpr (Or.inl ((hF_iff y (m x)).mpr hyz))
    have hGxz : G.Adj (e x) (e (m x)) := (ha _ _).mpr (Or.inr (by simp [m]))
    have hne_xy : e x ≠ e y := hGxy.ne
    have hne_yz : e y ≠ e (m x) := hGyz.ne
    have hne_xz : e x ≠ e (m x) := hGxz.ne
    apply htri ({e x, e y, e (m x)} : Finset V)
    refine ⟨?_, ?_⟩
    · intro u hu v hv huv
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
      · exact absurd rfl huv
      · exact hGxy
      · exact hGxz
      · exact hGxy.symm
      · exact absurd rfl huv
      · exact hGyz
      · exact hGxz.symm
      · exact hGyz.symm
      · exact absurd rfl huv
    · rw [Finset.card_insert_of_notMem (by simp [hne_xy, hne_xz]), Finset.card_pair hne_yz]
  have hFtoG : F ≤ G := fun u v h => (ha u v).mpr (Or.inl h)
  have hm_cross5 : 5 ≤ (Finset.univ.filter (fun x : Fin 16 => x.val < 5 ∧ 5 ≤ (m x).val)).card := by
    let L : Set V := c1.toSubgraph.verts
    have hPL : ∃ u0, ∃ p : G.Walk u0 u0, p.IsCycle ∧ p.toSubgraph.verts ⊆ L := by
      refine ⟨a1, c1.mapLe hFtoG, hc1.mapLe hFtoG, ?_⟩
      intro v hv
      rw [SimpleGraph.Walk.mem_verts_toSubgraph, SimpleGraph.Walk.mapLe,
        SimpleGraph.Walk.support_map] at hv
      rcases List.mem_map.mp hv with ⟨w, hw, rfl⟩
      exact (SimpleGraph.Walk.mem_verts_toSubgraph c1).mpr hw
    have hPLc : ∃ u0, ∃ p : G.Walk u0 u0, p.IsCycle ∧ p.toSubgraph.verts ⊆ Lᶜ := by
      refine ⟨a2, c2.mapLe hFtoG, hc2.mapLe hFtoG, ?_⟩
      intro v hv
      rw [SimpleGraph.Walk.mem_verts_toSubgraph, SimpleGraph.Walk.mapLe,
        SimpleGraph.Walk.support_map] at hv
      rcases List.mem_map.mp hv with ⟨w, hw, rfl⟩
      exact Set.disjoint_right.mp hdisj ((SimpleGraph.Walk.mem_verts_toSubgraph c2).mpr hw)
    have hcut4 := hcut L hPL hPLc
    let crossSet : Finset (Fin 16) := Finset.univ.filter (fun x : Fin 16 => x.val < 5 ∧ 5 ≤ (m x).val)
    have hcut_eq : ({e0 : Sym2 V | ∃ u v, e0 = s(u, v) ∧ u ∈ L ∧ v ∉ L ∧ G.Adj u v} : Set (Sym2 V)) =
        ((crossSet.image (fun x => s(e x, e (m x))) : Finset (Sym2 V)) : Set (Sym2 V)) := by
      ext e0
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_image, crossSet,
        Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨u, v, rfl, haL, hbL, hab⟩
        let x := e.symm u; let y := e.symm v
        have hxA : x.val < 5 := by
          by_contra h
          have h2 := heFun_mem2 x h; have h1 : eFun x = u := e.apply_symm_apply u
          rw [h1] at h2; exact Set.disjoint_left.mp hdisj haL h2
        have hyA : 5 ≤ y.val := by
          by_contra h
          have h1 := heFun_mem1 y (by omega); have h2 : eFun y = v := e.apply_symm_apply v
          rw [h2] at h1; exact hbL h1
        have hnotF : ¬ F.Adj u v := by
          intro hf
          have hfb : adjFB x.val y.val = true := by
            have := (hF_iff x y).mp; simp only [x, y, Equiv.apply_symm_apply] at this; exact this hf
          have hno : ∀ u0 v0 : Fin 16, u0.val < 5 → 5 ≤ v0.val → adjFB u0.val v0.val = false := by decide
          rw [hno x y hxA hyA] at hfb; cases hfb
        have hmate : mate u = v := by
          rcases (ha u v).mp hab with hf | hmt
          · exact absurd hf hnotF
          · exact hmt
        have hmx : m x = y := by dsimp only [m, x, y]; rw [Equiv.apply_symm_apply, hmate]
        refine ⟨x, ⟨hxA, by rw [hmx]; exact hyA⟩, ?_⟩
        simp [x, y, hmx]
      · rintro ⟨x, ⟨hxA, hmxA⟩, rfl⟩
        refine ⟨e x, e (m x), rfl, heFun_mem1 x hxA, ?_, (ha _ _).mpr (Or.inr (by simp [m]))⟩
        intro hmem; exact Set.disjoint_left.mp hdisj hmem (heFun_mem2 (m x) (by omega))
    have h4le : 4 ≤ crossSet.card := by
      rw [hcut_eq, Set.ncard_coe_finset] at hcut4
      exact le_trans hcut4 Finset.card_image_le
    let AA := Finset.univ.filter (fun x : Fin 16 => x.val < 5)
    let intA := Finset.univ.filter (fun x : Fin 16 => x.val < 5 ∧ (m x).val < 5)
    have hAA_card : AA.card = 5 := by decide
    have hpart : intA.card + crossSet.card = AA.card := by
      have hdisjA : Disjoint intA crossSet :=
        Finset.disjoint_left.mpr fun x h1 h2 => by
          simp only [intA, crossSet, Finset.mem_filter] at h1 h2; omega
      have hunion : intA ∪ crossSet = AA := by
        ext x
        simp only [intA, crossSet, AA, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      rw [← Finset.card_union_of_disjoint hdisjA, hunion]
    have hint_even : Even intA.card := by
      refine even_card_of_invol_filter intA m hm_invol hm_noFix ?_
      intro x hx
      simp only [intA, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact ⟨hx.2, by rw [hm_invol x]; exact hx.1⟩
    rcases hint_even with ⟨r, hr⟩
    change 5 ≤ crossSet.card
    omega
  have hm_noCutA : ∀ (P : Fin 16 → Bool) (u0 u1 u2 u3 : Fin 16),
      (∀ x : Fin 16, x.val < 5 → P x = true) →
      u0 ≠ u1 → u0 ≠ u2 → u0 ≠ u3 → u1 ≠ u2 → u1 ≠ u3 → u2 ≠ u3 →
      P u0 = false → P u1 = false → P u2 = false → P u3 = false →
      (mkGraphRaw m hm_invol hm_noFix).Adj u0 u1 →
      (mkGraphRaw m hm_invol hm_noFix).Adj u1 u2 →
      (mkGraphRaw m hm_invol hm_noFix).Adj u2 u3 →
      (mkGraphRaw m hm_invol hm_noFix).Adj u3 u0 →
      4 ≤ ({e0 : Sym2 (Fin 16) | ∃ u v : Fin 16,
        e0 = s(u, v) ∧ P u = true ∧ P v = false ∧ (mkGraphRaw m hm_invol hm_noFix).Adj u v} :
        Set (Sym2 (Fin 16))).ncard := by
    intro P u0 u1 u2 u3 hPA h01 h02 h03 h12 h13 h23 hPu0 hPu1 hPu2 hPu3 ha01 ha12 ha23 ha30
    let L : Set V := {w : V | P (e.symm w) = true}
    have hadj_G : ∀ x y : Fin 16, (mkGraphRaw m hm_invol hm_noFix).Adj x y → G.Adj (e x) (e y) := by
      intro x y hxy
      rw [ha (e x) (e y), hF_iff x y]
      rcases hxy with hfb | hmt
      · exact Or.inl hfb
      · exact Or.inr (by have := congrArg e hmt; simpa [m] using this)
    have hPL : ∃ a, ∃ p : G.Walk a a, p.IsCycle ∧ p.toSubgraph.verts ⊆ L := by
      refine ⟨a1, c1.mapLe hFtoG, hc1.mapLe hFtoG, ?_⟩
      intro v hv
      rw [SimpleGraph.Walk.mem_verts_toSubgraph, SimpleGraph.Walk.mapLe,
        SimpleGraph.Walk.support_map] at hv
      rcases List.mem_map.mp hv with ⟨w, hw, rfl⟩
      have hw1 : w ∈ c1.toSubgraph.verts := (SimpleGraph.Walk.mem_verts_toSubgraph c1).mpr hw
      have hxA : (e.symm w).val < 5 := by
        by_contra h
        have h2 := heFun_mem2 (e.symm w) h; have heq : eFun (e.symm w) = w := e.apply_symm_apply w
        rw [heq] at h2; exact Set.disjoint_left.mp hdisj hw1 h2
      exact hPA (e.symm w) hxA
    have hPLc : ∃ a, ∃ p : G.Walk a a, p.IsCycle ∧ p.toSubgraph.verts ⊆ Lᶜ := by
      have he01 : G.Adj (e u0) (e u1) := hadj_G u0 u1 ha01
      have he12 : G.Adj (e u1) (e u2) := hadj_G u1 u2 ha12
      have he23 : G.Adj (e u2) (e u3) := hadj_G u2 u3 ha23
      have he30 : G.Adj (e u3) (e u0) := hadj_G u3 u0 ha30
      let q : G.Walk (e u1) (e u0) :=
        SimpleGraph.Walk.cons he12 (SimpleGraph.Walk.cons he23 (SimpleGraph.Walk.cons he30 SimpleGraph.Walk.nil))
      have hne01 : e u0 ≠ e u1 := e.injective.ne h01
      have hne02 : e u0 ≠ e u2 := e.injective.ne h02
      have hne03 : e u0 ≠ e u3 := e.injective.ne h03
      have hne12 : e u1 ≠ e u2 := e.injective.ne h12
      have hne13 : e u1 ≠ e u3 := e.injective.ne h13
      have hne23 : e u2 ≠ e u3 := e.injective.ne h23
      have hq_path : q.IsPath := by
        rw [SimpleGraph.Walk.isPath_def]
        simp [q, hne01.symm, hne02.symm, hne03.symm, hne12, hne13, hne23]
      have hq_not_edge : s(e u0, e u1) ∉ q.edges := by
        simp only [q, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_cons,
          List.not_mem_nil, or_false, Sym2.eq_iff]
        tauto
      refine ⟨e u0, SimpleGraph.Walk.cons he01 q,
        (SimpleGraph.Walk.cons_isCycle_iff q he01).mpr ⟨hq_path, hq_not_edge⟩, ?_⟩
      intro v hv
      simp only [SimpleGraph.Walk.mem_verts_toSubgraph, q, SimpleGraph.Walk.support_cons,
        SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hv
      intro hmem
      change P (e.symm v) = true at hmem
      rcases hv with rfl | rfl | rfl | rfl | rfl
      · simp [hPu0] at hmem
      · simp [hPu1] at hmem
      · simp [hPu2] at hmem
      · simp [hPu3] at hmem
      · simp [hPu0] at hmem
    have hcut4 := hcut L hPL hPLc
    let fSym : Sym2 (Fin 16) → Sym2 V := Sym2.map e
    have himg : fSym '' ({e0 : Sym2 (Fin 16) | ∃ u v : Fin 16,
        e0 = s(u, v) ∧ P u = true ∧ P v = false ∧ (mkGraphRaw m hm_invol hm_noFix).Adj u v} :
        Set (Sym2 (Fin 16))) =
        ({e0 : Sym2 V | ∃ u v : V, e0 = s(u, v) ∧ u ∈ L ∧ v ∉ L ∧ G.Adj u v} : Set (Sym2 V)) := by
      ext e0
      simp only [Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨e1, ⟨u, v, rfl, hPu, hPv, hadj⟩, rfl⟩
        exact ⟨e u, e v, rfl, by simp [L, hPu], by simp [L, hPv], hadj_G u v hadj⟩
      · rintro ⟨u, v, rfl, huL, hvL, hadj⟩
        refine ⟨s(e.symm u, e.symm v), ⟨e.symm u, e.symm v, rfl, huL, ?_, ?_⟩, by simp [fSym]⟩
        · exact Bool.eq_false_iff.mpr hvL
        · have h1 := (ha u v).mp hadj
          rcases h1 with hf | hmt
          · left
            have hiff := (hF_iff (e.symm u) (e.symm v)).mp
            simp only [Equiv.apply_symm_apply] at hiff
            exact hiff hf
          · right; dsimp only [m]; rw [Equiv.apply_symm_apply, hmt]
    rw [← himg, Set.ncard_image_of_injective _ (Sym2.map.injective e.injective)] at hcut4
    exact hcut4
  have hm_noCover : ¬ ∃ S T : Finset (Sym2 (Fin 16)),
      let GN := mkGraphRaw m hm_invol hm_noFix
      S ⊆ GN.edgeFinset ∧ T ⊆ GN.edgeFinset ∧ S ∪ T = GN.edgeFinset ∧
        (∀ v, Even (S.filter (v ∈ ·)).card) ∧ (∀ v, Even (T.filter (v ∈ ·)).card) := by
    rintro ⟨S, T, hS, hT, hST, hSe, hTe⟩
    apply hNp
    let fSym : Sym2 (Fin 16) → Sym2 V := Sym2.map e
    have hmem_edge : ∀ e0 : Sym2 (Fin 16),
        fSym e0 ∈ G.edgeFinset ↔ e0 ∈ (mkGraphRaw m hm_invol hm_noFix).edgeFinset := by
      intro e0
      induction e0 using Sym2.ind with
      | _ u v =>
        simp only [fSym, Sym2.map_mk, SimpleGraph.mem_edgeFinset]
        change G.Adj (e u) (e v) ↔ (adjFB u.val v.val = true ∨ m u = v)
        rw [ha (e u) (e v), hF_iff u v]
        constructor
        · rintro (h | h); exact Or.inl h; exact Or.inr (by dsimp only [m]; rw [h, Equiv.symm_apply_apply])
        · rintro (h | h); exact Or.inl h; exact Or.inr (by have := congrArg e h; simpa [m] using this)
    have hcard_filt : ∀ (U : Finset (Sym2 (Fin 16))) (v : V),
        ((U.image fSym).filter (v ∈ ·)).card = (U.filter (e.symm v ∈ ·)).card := by
      intro U v
      refine Finset.card_bij (fun e0 _ => Sym2.map e.symm e0) ?_ ?_ ?_
      · intro e0 he0
        simp only [Finset.mem_filter, Finset.mem_image] at he0 ⊢
        rcases he0 with ⟨⟨e', he', rfl⟩, hv⟩
        have hcomp : Sym2.map e.symm (fSym e') = e' := by
          induction e' using Sym2.ind with | _ u w => simp [fSym]
        rw [hcomp]; refine ⟨he', ?_⟩
        induction e' using Sym2.ind with
        | _ u w =>
          simp only [fSym, Sym2.map_mk, Sym2.mem_iff] at hv ⊢
          rcases hv with rfl | rfl
          · exact Or.inl (by simp)
          · exact Or.inr (by simp)
      · intro e₁ _ e₂ _ h; exact Sym2.map.injective e.symm.injective h
      · intro e0 he0
        simp only [Finset.mem_filter] at he0
        refine ⟨fSym e0, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_image]
          refine ⟨⟨e0, he0.1, rfl⟩, ?_⟩
          induction e0 using Sym2.ind with
          | _ u w =>
            simp only [fSym, Sym2.map_mk, Sym2.mem_iff] at he0 ⊢
            rcases he0.2 with h | h
            · exact Or.inl (by rw [← h]; simp)
            · exact Or.inr (by rw [← h]; simp)
        · induction e0 using Sym2.ind with | _ u w => simp [fSym]
    refine ⟨S.image fSym, T.image fSym, ?_, ?_, ?_, ?_, ?_⟩
    · intro e0 he0; rcases Finset.mem_image.mp he0 with ⟨e', he', rfl⟩; exact (hmem_edge e').mpr (hS he')
    · intro e0 he0; rcases Finset.mem_image.mp he0 with ⟨e', he', rfl⟩; exact (hmem_edge e').mpr (hT he')
    · ext e0; simp only [Finset.mem_union, Finset.mem_image]
      constructor
      · rintro (⟨e', he', rfl⟩ | ⟨e', he', rfl⟩)
        · exact (hmem_edge e').mpr (hS he')
        · exact (hmem_edge e').mpr (hT he')
      · intro he0
        let e' := Sym2.map e.symm e0
        have hfe' : fSym e' = e0 := by induction e0 using Sym2.ind with | _ u w => simp [e', fSym]
        have he'G : e' ∈ S ∪ T := by rw [hST]; rw [← hfe'] at he0; exact (hmem_edge e').mp he0
        rcases Finset.mem_union.mp he'G with h1 | h2
        · exact Or.inl ⟨e', h1, hfe'⟩
        · exact Or.inr ⟨e', h2, hfe'⟩
    · intro v; rw [hcard_filt S v]; exact hSe (e.symm v)
    · intro v; rw [hcard_filt T v]; exact hTe (e.symm v)
  exact validMate_false ⟨hm_invol, hm_noFix, hm_noF, hm_noDist2, hm_cross5, hm_noCutA, hm_noCover⟩

end Snark16_5_11

namespace Snark16_7_9

open Finset SimpleGraph Snark16Common

def m0 : Vec18 := setPair mEmpty 0 7

def prevF (x : Nat) : Nat :=
  if Nat.blt x 7 then (if x == 0 then 6 else x - 1)
  else (if x == 7 then 15 else x - 1)

def nextF (x : Nat) : Nat :=
  if Nat.blt x 7 then (if x == 6 then 0 else x + 1)
  else (if x == 15 then 7 else x + 1)

def adjFB (x y : Nat) : Bool :=
  y == prevF x || y == nextF x

def forbidB (x y : Nat) : Bool :=
  x == y || adjFB x y || adjFB (prevF x) y || adjFB (nextF x) y

def createsCross4 (m : Vec18) (u v : Nat) : Bool :=
  if Nat.blt u 7 && Nat.ble 7 v then
    let a0 := getAt m (prevF u)
    let b0 := getAt m (nextF u)
    (Nat.ble 7 a0 && Nat.blt a0 16 && (a0 == prevF v || a0 == nextF v)) ||
    (Nat.ble 7 b0 && Nat.blt b0 16 && (b0 == prevF v || b0 == nextF v))
  else if Nat.blt v 7 && Nat.ble 7 u then
    let a0 := getAt m (prevF v)
    let b0 := getAt m (nextF v)
    (Nat.ble 7 a0 && Nat.blt a0 16 && (a0 == prevF u || a0 == nextF u)) ||
    (Nat.ble 7 b0 && Nat.blt b0 16 && (b0 == prevF u || b0 == nextF u))
  else false

def countCrossPossible (m : Vec18) : Nat :=
  let c (u : Nat) : Nat :=
    let mu := getAt m u
    if mu == 16 || Nat.ble 7 mu then 1 else 0
  c 0 + c 1 + c 2 + c 3 + c 4 + c 5 + c 6

def evalChoice (m : Vec18) (p x : Nat) : Nat :=
  let t := (p / pow3 x) % 3
  if t == 0 then prevF x else if t == 1 then nextF x else getAt m x

def checkMatchAt (m : Vec18) (p1 p2 x : Nat) : Bool :=
  let y1 := evalChoice m p1 x
  let y2 := evalChoice m p2 x
  Nat.blt y1 16 && Nat.blt y2 16 &&
    !(y1 == x) && !(y2 == x) && !(y1 == y2) &&
    evalChoice m p1 y1 == x && evalChoice m p2 y2 == x

def checkMatchPair (m : Vec18) (p1 p2 : Nat) : Bool :=
  checkMatchAt m p1 p2 0 && checkMatchAt m p1 p2 1 && checkMatchAt m p1 p2 2 &&
  checkMatchAt m p1 p2 3 && checkMatchAt m p1 p2 4 && checkMatchAt m p1 p2 5 &&
  checkMatchAt m p1 p2 6 && checkMatchAt m p1 p2 7 && checkMatchAt m p1 p2 8 &&
  checkMatchAt m p1 p2 9 && checkMatchAt m p1 p2 10 && checkMatchAt m p1 p2 11 &&
  checkMatchAt m p1 p2 12 && checkMatchAt m p1 p2 13 && checkMatchAt m p1 p2 14 &&
  checkMatchAt m p1 p2 15

def adjM (m : Vec18) (x y : Nat) : Bool :=
  adjFB x y || getAt m x == y

def checkCutAt (m : Vec18) (mask x : Nat) : Nat :=
  (if bitB mask x != bitB mask (nextF x) then 1 else 0) +
  (if bitB mask x && !(bitB mask (getAt m x)) then 1 else 0)

def checkCutSum (m : Vec18) (mask : Nat) : Nat :=
  checkCutAt m mask 0 + checkCutAt m mask 1 + checkCutAt m mask 2 + checkCutAt m mask 3 +
  checkCutAt m mask 4 + checkCutAt m mask 5 + checkCutAt m mask 6 + checkCutAt m mask 7 +
  checkCutAt m mask 8 + checkCutAt m mask 9 + checkCutAt m mask 10 + checkCutAt m mask 11 +
  checkCutAt m mask 12 + checkCutAt m mask 13 + checkCutAt m mask 14 + checkCutAt m mask 15

def checkCut4 (m : Vec18) (mask u0 u1 u2 u3 : Nat) : Bool :=
  allAssigned m &&
  bitB mask 0 && bitB mask 1 && bitB mask 2 && bitB mask 3 && bitB mask 4 && bitB mask 5 && bitB mask 6 &&
  Nat.blt u0 16 && Nat.blt u1 16 && Nat.blt u2 16 && Nat.blt u3 16 &&
  !(u0 == u1) && !(u0 == u2) && !(u0 == u3) && !(u1 == u2) && !(u1 == u3) && !(u2 == u3) &&
  !(bitB mask u0) && !(bitB mask u1) && !(bitB mask u2) && !(bitB mask u3) &&
  adjM m u0 u1 && adjM m u1 u2 && adjM m u2 u3 && adjM m u3 u0 &&
  Nat.blt (checkCutSum m mask) 4

def isCand (m : Vec18) (u v : Nat) : Bool :=
  !(forbidB u v) && getAt m v == 16 && !(createsCross4 m u v)

def validCands (m : Vec18) (u : Nat) : List Nat :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15].filter (isCand m u)

inductive Cert where
  | C : Cert
  | M : Nat → Nat → Cert
  | CUT4 : Nat → Nat → Nat → Nat → Nat → Cert
  | B : Nat → List Cert → Cert

open Cert

def checkCert : Vec18 → Cert → Bool
  | m, C => Nat.blt (countCrossPossible m) 5
  | m, M p1 p2 => checkMatchPair m p1 p2
  | m, CUT4 mask u0 u1 u2 u3 => checkCut4 m mask u0 u1 u2 u3
  | m, B u cs =>
    Nat.blt u 16 && getAt m u == 16 &&
      checkChildren m u (validCands m u) cs
where
  checkChildren (m : Vec18) (u : Nat) : List Nat → List Cert → Bool
    | [], [] => true
    | v :: vs, c :: cs => checkCert (setPair m u v) c && checkChildren m u vs cs
    | _, _ => false

def cert9 : Cert :=
(B 2 [
  (B 12 [
    (B 13 [
      (M 18233850 6045175),
      (B 4 [(M 16359337 13432098), (M 16361782 13432098), (M 34089600 14317868)]),
      (B 6 [(M 18233940 6045175), (M 18228922 11365698)])]),
    (B 13 [
      (B 8 [(M 34778505 16359067), (M 16361902 13432098), (M 16164952 34086855)]),
      (B 11 [
        (B 14 [(M 19117537 34086855), (M 16162612 34089600)]),
        (M 16361917 13432098),
        (B 3 [C, (M 34973030 11365383), (M 16364090 6045145)])]),
      (M 16359067 13432413)]),
    (B 13 [
      (M 18228952 6050073),
      (B 8 [(M 34975335 16162237), (M 16162237 34089690), (M 16363965 13429915)]),
      (M 16162237 34089600),
      (M 16162237 13432413)]),
    (B 13 [
      (B 4 [(M 16359337 13432098), (M 16364055 13429945), (M 40290680 6050073)]),
      (M 16363965 13429945),
      (M 16167135 13429945),
      (M 11363230 34087170)]),
    (B 4 [
      (M 16361767 13432098),
      (M 16359337 13432098),
      (B 8 [(M 34975425 11365418), (M 11365418 34089600), (M 16364090 13429915)]),
      (B 8 [(M 34975335 11365418), (M 11365383 34089725), (M 16363965 13429915)]),
      (B 8 [(B 11 [(M 16167225 34086890)]), (M 11365383 34089725), (M 11365418 34089600)])])]),
  (B 12 [
    (B 13 [
      (M 5459583 18819442),
      (M 34089600 18819442),
      (B 4 [(M 6045175 40290960), (B 15 [(M 18824465 34086855)]), (M 11365698 34972625)])]),
    (B 13 [
      (B 11 [
        (B 3 [(M 18819817 34089600), (M 18824330 34086855)]),
        (B 3 [(M 11365383 34973030), (M 18819412 34089600)])]),
      (B 3 [
        (M 18822142 34086855),
        (B 5 [(M 11365383 18231652), (M 18233840 6045145)]),
        (M 18824330 34086855)])]),
    (B 13 [
      (M 5454685 18824340),
      (B 4 [
        (M 40290960 5454685),
        (B 3 [(M 16359037 42751335), (M 18824430 5454685)]),
        (M 11660663 34089600)]),
      (M 11365698 18228952)]),
    (B 13 [
      (B 4 [
        (M 11363230 34972905),
        (B 5 [(M 18824340 5454655), (M 16364055 42160565)]),
        (M 6050073 40290680)]),
      (B 14 [
        (B 3 [(M 18822277 34086855), (M 18824330 34086855)]),
        (B 3 [(M 11363230 34972905), (M 18824330 34086855)])]),
      (M 11363230 18233850),
      (M 11363230 34087170)]),
    (B 3 [
      (M 34086855 18822142),
      (B 4 [(M 6045445 40290645), (M 11365418 34972905), (B 13 [(M 11365418 34089600)])]),
      (M 34086855 18824465),
      (M 34086890 18824340),
      (B 4 [(B 11 [(M 18233975 6045145)]), (B 11 [(M 11365383 34089725)]), (M 6045145 16364090)])])]),
  (B 3 [
    (B 12 [
      (B 13 [(M 34778505 16359067), (B 15 [(M 18135525 35071040)])]),
      (M 5454685 18824430),
      (M 18135525 11363230),
      (M 18135525 34775795)]),
    (B 6 [
      (B 13 [(B 14 []), (B 14 [])]),
      (M 34086855 18822277),
      (B 5 [(B 14 [(M 34778505 16359037)]), (B 12 [(M 34778505 16359067)])]),
      (B 5 [(B 13 [(M 34975335 16162207)]), (B 13 [(M 18229372 11365383)])])]),
    (B 4 [
      (B 6 [(B 14 [(M 34776075 11658445)]), (M 16162237 34975335), (M 16162207 34975335)]),
      (B 6 [(B 15 [(M 18233975 34972905)]), (B 15 [(M 34775810 18135525)])]),
      (B 5 [(B 12 [(M 16363955 34775805)]), (M 34086855 11660933), (B 8 [(M 18133342 11660663)])])]),
    (B 4 [
      (B 6 [(B 13 [(M 40389375 6045145)]), (B 13 [(M 6045460 18135525)]), (B 12 [(M 16167135 34086890)])]),
      (B 6 [(B 13 [(M 16162237 34089600)]), (B 5 [(M 11658745 34086855), (M 5459573 19016647)])]),
      (B 6 [(B 13 [(M 18819817 34089600)]), (B 8 [(M 19117537 34086855)])])]),
    (B 4 [
      (M 6050063 40290645),
      (M 11365383 34972895),
      (B 5 [(M 18135525 11658475), (M 16359067 13432503), (M 19021295 5454655)]),
      (B 5 [(B 12 [(M 16363965 34775795)]), (B 6 [(M 11365383 18229357), (M 18824435 5454955)])])])]),
  (B 3 [
    (B 13 [
      (B 8 [(M 35073750 18130537), (M 11365383 18133372), (M 34775760 16361782)]),
      (M 5459583 18819442),
      (M 18130537 34778505),
      (M 18130537 11365698)]),
    (B 6 [
      (B 13 [(M 16162507 42947895), (M 13432143 16162507)]),
      (M 34086855 18822277),
      (M 18130537 34778505),
      (B 5 [(B 11 [(M 5454955 16167230)]), (B 4 [(M 19117537 34086855), (M 34975325 16162207)])])]),
    (B 6 [
      (B 15 [(M 16167225 34972895), (M 13432133 34776165)]),
      (B 4 [(M 6045445 40290645), (B 15 [(M 34776075 18135560)]), (M 11365383 34972895)]),
      (B 5 [(B 11 [(M 13429945 16167230)]), (B 15 [(M 16462475 6045445)])])]),
    (B 4 [
      (B 6 [
        (B 11 [(M 6050168 18130537)]),
        (B 5 [(M 18233985 6045145), (M 18233975 6045145)]),
        (B 10 [(M 6045145 40389375), (M 11365383 34087160)])]),
      (B 6 [(B 15 [(M 18233975 6045145)]), (B 5 [(M 13429945 16167135), (M 5459573 18819457)])]),
      (B 6 [(B 15 [(M 6345413 16162507)]), (B 8 [(M 19117537 34086855)])])]),
    (B 4 [
      (M 6050063 40290645),
      (M 11365383 34972895),
      (B 5 [(M 16364055 13429945), (B 6 [(M 13432143 16162507)]), (M 18130537 6345413)]),
      (B 5 [(M 16363965 13429945), (M 18130537 11660943), (B 6 [(M 16363965 34775765)])])])]),
  (B 3 [
    (B 10 [
      (B 11 [
        (M 34778595 16359337),
        (B 8 [(M 11658745 34086855), (M 11365383 18133387)]),
        (B 12 [(M 18824340 5454685), (M 11363230 18135435)])]),
      (B 11 [
        (B 14 [(M 13432413 16359037)]),
        (M 5455060 18824340),
        (B 12 [(M 13432413 16359067), (M 34089725 11365383)])]),
      (M 18130822 11365383),
      (M 34086855 11365688)]),
    (B 6 [
      (B 5 [(M 13432143 16162507), (M 18229237 11365383), (M 34185575 11365383)]),
      (B 5 [(B 4 [(M 42948165 5454655), (M 19117537 34086855)]), (B 12 [(M 16462505 34086855)])]),
      (B 5 [
        (M 13432413 16162237),
        (B 4 [(M 5454655 42948165), (M 19117537 34086855)]),
        (M 5459573 42751065)]),
      (M 34086855 18822157)]),
    (B 6 [
      (B 5 [
        (B 14 [(M 18135435 11658445)]),
        (B 15 [(M 5454655 16167260)]),
        (B 14 [(M 18135435 11363200)])]),
      (B 4 [(M 16162237 42948165), (M 11365383 19016557), (M 11365383 34972895)]),
      (B 4 [(M 16162207 42948165), (M 14022903 16359067), (M 11365383 34972895)])]),
    (B 4 [
      (B 6 [
        (M 16162507 34975425),
        (M 16162237 34975425),
        (B 5 [(M 11658745 34086855), (M 19117537 34086855)])]),
      (B 6 [(B 15 [(M 34776200 18135435)]), (B 8 [(M 19117537 34086855)])]),
      (B 5 [(B 12 [(M 16363955 42160575)]), (M 34086855 11660933), (B 8 [(M 16363955 13429960)])])]),
    (B 4 [
      (M 6050063 40290645),
      (M 11365383 34972895),
      (B 5 [(B 12 [(M 16460317 34086855)]), (B 8 [(M 16364055 13429960)])]),
      (B 5 [(M 18135435 11658475), (M 16359067 13432413), (B 8 [(M 34975460 11365383)])])])]),
  (B 3 [
    (B 10 [
      (B 11 [(M 34778595 16359337), (B 12 [(M 18824435 5454685), (M 11363230 18135530)])]),
      (B 11 [(B 13 [(M 11660943 18130507)]), (M 5454955 18824435)]),
      (M 18130507 11365698),
      (M 18130507 11365688)]),
    (B 6 [
      (B 11 [(M 16162507 34975425), (B 4 [(M 11365383 34975460), (M 11365383 19018987)])]),
      (B 5 [(B 12 [(M 34086855 16167260)]), (B 12 [(M 16462505 34086855)])]),
      (B 5 [(B 11 [(M 34086855 16167260)]), (B 11 [(M 16364055 34185305)])]),
      (M 34086855 18822157)]),
    (B 6 [
      (B 5 [(B 13 [(M 16363965 13429915)]), (M 5459583 18819817), (M 5459573 18819817)]),
      (B 5 [(B 11 [(M 34086855 16167260)]), (B 11 [(M 34086855 16165072)])]),
      (B 4 [
        (M 6045445 40290645),
        (B 5 [(M 16359067 34188015), (M 11660663 18819727)]),
        (M 11365383 34972895)])]),
    (B 4 [
      (B 6 [(M 16162507 34975425), (M 16162237 34975425), (B 12 [(M 16167135 34086890)])]),
      (B 6 [(B 5 [(M 16363965 13429915), (M 5459573 18819817)]), (B 8 [(M 19117537 34086855)])]),
      (B 6 [
        (M 34776165 16363955),
        (B 5 [(M 35073875 18130507), (M 19021265 5454955)]),
        (B 10 [(M 19021265 5454955)])])]),
    (B 4 [
      (B 6 [
        (B 11 [(M 6050198 18130507)]),
        (B 5 [(M 19117537 34086855), (M 18233945 6045175)]),
        (M 34775805 16361767)]),
      (B 6 [(B 15 [(M 18233945 6045175)]), (B 5 [(M 13429915 16167135), (M 18233855 6045175)])]),
      (B 6 [(B 11 [(M 16162507 34089690)]), (M 16167225 34972625), (M 16167135 34972625)])])]),
  (B 12 [
    (B 4 [
      (B 11 [(M 42947885 5459673), (M 18824465 34086855), (M 6045175 18135530)]),
      (B 5 [(M 34086855 11658745), (B 6 [(M 18135425 35071455)]), (M 16359337 13432103)]),
      (B 5 [(M 18135425 11658445), (M 16359037 13432403), (B 6 [(M 18135425 34775805)])])]),
    (B 3 [
      (M 18824330 34086855),
      (B 5 [(B 11 [(M 16359067 13432508)]), (B 11 [(M 34778595 16359067)])]),
      (M 14022893 34086855)]),
    (B 4 [
      (B 11 [(M 34975425 13432133), (M 16361872 13432133)]),
      (B 6 [(M 18135425 34775760), (B 11 [(M 11658880 34086855)])]),
      (B 6 [(M 18135425 34775760), (B 13 [(M 40094130 5454685)])])]),
    (B 5 [
      (B 3 [(M 34086855 14022893), (M 34086855 18824465), (M 18135425 34775805)]),
      (B 3 [(B 11 [(M 13432508 16162237)]), (M 34086855 18824465), (M 18135425 34775805)]),
      (B 4 [(M 16361767 13432103), (M 16359337 13432103), (B 10 [(M 16364055 5454970)])])]),
    (B 3 [(M 18135425 34775760), (M 34086855 14022893), (M 42062150 6050163), (M 42062150 6050073)])])])

def cert10 : Cert :=
(B 2 [
  (B 13 [
    (B 4 [
      (B 11 [
        (M 13426570 16167225),
        (M 34975335 11359960),
        (B 12 [(M 34086855 16167260), (M 16361767 6051018)])]),
      (M 16364865 13426570),
      (M 16364055 13426570),
      (B 8 [
        (M 34089690 11359855),
        (B 9 [(M 18232597 6050073), (M 16363955 6048835)]),
        (B 11 [(M 11359855 18233940)])])]),
    (B 8 [
      (B 11 [
        (M 11359855 18233940),
        (M 16363965 13426675),
        (B 12 [(M 40287315 18233975), (M 16363965 6048820)])]),
      (M 11359855 34089690),
      (B 14 [
        (B 9 [(M 6048820 16363965), (M 11365688 34086855)]),
        (B 6 [C, (M 16165072 34086855)]),
        (M 16363965 13426675)]),
      (B 11 [(M 40287315 6047980), (M 16167225 13426570), (M 11359855 34089695)])]),
    (B 8 [
      (B 9 [(M 18234795 11359855), (M 18233850 6048790), (M 34086855 11365688)]),
      (B 9 [(M 16168080 13426570), (M 16362682 42157200), (M 11365688 34086855)]),
      (M 11359855 34089690),
      (B 3 [
        (M 18233850 6048820),
        (M 13426570 34778640),
        (M 18233850 6045145),
        (B 4 [(M 34976270 16167135), (M 13426570 16364055)])]),
      (M 16164952 34086855)]),
    (B 4 [
      (M 16364865 13426570),
      (M 16364055 13426570),
      (B 11 [
        (M 16167225 13426570),
        (M 11359960 34089600),
        (B 3 [C, (M 34976280 11359855), (M 16364090 6045145)])]),
      (B 11 [(M 34089600 14312410), (M 16167225 13426570), (M 16364060 13426570)]),
      (B 11 [(M 40287305 6050163), (M 16167225 13426570), (M 11359960 34089600)])]),
    (B 6 [C, (M 16167225 13426570), (M 16168080 13426570), (M 16162207 13432413)])]),
  (B 13 [
    (B 4 [
      (B 9 [(M 11359855 34976280), (M 6050073 16362682), (M 11365688 34086855)]),
      (B 8 [(M 11359855 34089690), (M 11359855 34976280), (M 18822157 34086855)]),
      (B 8 [(M 40287405 5457385), (M 11359855 34975470), (M 18822157 34086855)]),
      (B 9 [(M 18234750 11359855), (M 6051018 40287305), (M 42747690 16364870)])]),
    (B 12 [
      (B 14 [
        (B 3 [(M 18822277 34086855), (M 18824330 34086855)]),
        (B 3 [(M 11359855 34976280), (M 18824330 34086855)])]),
      (B 14 [
        (B 3 [(M 6050163 16362727), (M 18824330 34086855)]),
        (B 3 [(M 18822142 34086855), (M 18824330 34086855)])]),
      (B 3 [(M 18822142 34086855), (M 6051008 40287315), (M 18824430 34086890)])]),
    (B 4 [
      (B 9 [(M 16361767 5460528), (M 16362682 5459583), (M 11365688 34086855)]),
      (B 8 [(M 11359855 34089690), (M 16362712 5459583), (M 16364865 5457400)]),
      (B 8 [(M 11359855 34975425), (M 16361902 42157200), (M 40287405 5457400)]),
      (B 9 [(M 18825240 40287305), (M 40287305 5460528), (M 11660948 34086855)])]),
    (B 3 [
      (B 12 [(M 11359855 34976280), (M 5454685 42751335), (M 34089600 18825275)]),
      (B 4 [(B 14 [(M 11658760 34086855)]), (M 42747780 16361782), (M 6050163 40287305)]),
      (M 34089600 18819442),
      (M 34086855 18822157),
      (M 34086855 18824330)]),
    (B 3 [
      (M 34086855 18822142),
      (B 4 [(M 11359855 34975425), (B 15 [(M 11365698 34086890)]), (M 6050163 40287305)]),
      (B 4 [(M 11359855 34976280), (B 15 [(M 18824465 34086855)]), (M 11365698 34972625)]),
      (B 4 [
        (M 6045145 40290960),
        (B 5 [(M 42160845 6045145), (M 18233840 6045145)]),
        (B 5 [(M 16364910 5457385), (M 18233840 6045145)])]),
      (M 34086855 18824330)])]),
  (B 13 [
    (B 4 [
      (B 6 [(M 40090575 18133237), (M 34775805 18133237), (M 18822157 34086855)]),
      (B 5 [
        (M 16364055 13430215),
        (B 6 [(M 6050073 18232567), (M 34086855 19117537)]),
        (M 40287405 5459573)]),
      (B 5 [(M 34086855 11660933), (M 40287305 5459673), (B 11 [(M 16364060 5454685)])])]),
    (B 3 [
      (M 18822142 34086855),
      (B 5 [(B 14 [(M 40287315 18232567)]), (B 14 [(M 16363965 14020810)])]),
      (B 5 [(B 12 [(M 34775795 16363965)]), (B 12 [(M 16363965 13430350)])])]),
    (B 4 [
      (B 6 [(M 34086855 18822142), (M 40090575 18133237)]),
      (B 6 [(M 34086855 18822142), (B 12 [(M 40287440 5459583)])]),
      (B 12 [(B 6 [(M 18823087 5459583), (M 34972625 16167225)]), (M 40287305 5460528)])]),
    (B 5 [
      (B 12 [(M 18133237 34775805), (M 16359067 42160845), (M 16167135 34086890)]),
      (B 3 [(M 18133237 34775805), (M 34086855 18822157), (B 4 [(M 18133237 11661033)])]),
      (B 3 [(B 4 [(M 11660933 34086855)]), (M 18133237 34775805), (M 34086855 18822157)])]),
    (B 4 [
      (B 5 [(M 16364055 13430230), (M 40287405 5459573)]),
      (B 5 [
        (B 3 [(M 34086855 18822142), (M 18133237 6346268)]),
        (B 3 [(M 34086855 18822142), (M 18133237 6346268)])]),
      (B 5 [(B 6 [(M 18822142 34086855)]), (B 6 [(M 5460528 18822142)])]),
      (B 5 [(M 40287305 5459673), (M 40287305 5460528)])])]),
  (B 3 [
    (B 13 [
      (B 8 [(M 18130537 35073750), (M 11359855 34089690), (M 34775760 16361782)]),
      (M 5459583 18819442),
      (M 18130537 34778505),
      (M 18136380 11359855)]),
    (B 4 [
      (M 6047875 40287405),
      (B 5 [
        (M 18130537 11660943),
        (M 16363965 13426705),
        (B 6 [(M 18234785 34975335), (M 40090575 5459573)])]),
      (B 5 [(B 13 [(M 18234795 6047875)]), (B 15 [(M 16364870 6047875)])]),
      (B 5 [
        (M 34086855 11660933),
        (M 40287305 5459673),
        (B 6 [(M 18234795 6047875), (M 11359855 18233985)])])]),
    (B 6 [
      (B 15 [(M 40090575 19022105), (M 5459573 40090575)]),
      (B 4 [(B 14 [(M 16164952 34086855)]), (B 15 [(M 16167135 42058910)]), (M 40090485 19022105)]),
      (B 5 [(B 13 [(M 19022115 5457385)]), (B 8 [(M 34086855 16164952)])])]),
    (B 4 [
      (B 5 [
        (B 15 [(M 16361767 6050978)]),
        (B 6 [(M 16168035 6343135), (M 11359855 18233985)]),
        (B 11 [(M 40090575 5459573)])]),
      (B 6 [(B 8 [(M 18822292 34086855)]), (B 8 [(M 11359855 34089690)])]),
      (B 6 [(B 8 [(M 40094130 18130537)]), (B 8 [(M 40090485 6343225)])])]),
    (B 4 [
      (B 5 [
        (B 13 [(M 13426705 16167135), (M 16361767 13432548)]),
        (B 6 [(M 16168035 34975325), (M 34086855 18824465)]),
        (B 11 [(M 5454655 18824465)])]),
      (B 5 [(M 16364865 13426705), (M 18130537 11660943), (B 6 [(M 18824465 5454655)])]),
      (M 6050063 40287405),
      (B 5 [(B 9 [(M 16363965 5458300)]), (M 18130537 11660943), (M 16363965 13426705)])])]),
  (B 3 [
    (B 8 [
      (M 34775760 16361767),
      (B 9 [(M 18136380 11359855), (M 5458300 18824340), (M 34086855 11365688)]),
      (M 34089690 11359855),
      (B 4 [
        (M 42747690 16362712),
        (M 34775760 16361902),
        (B 5 [(M 5458330 18824340), (M 11655205 18135435)]),
        (M 34775760 16363955)]),
      (M 18133252 34775760)]),
    (B 4 [
      (M 6047875 40287405),
      (B 5 [
        (M 18135435 6344065),
        (B 6 [(M 16168035 13426585), (M 13426585 16167225)]),
        (B 6 [(M 35074685 18135435), (M 40090575 5459573)])]),
      (B 5 [(M 18135435 6344035), (M 18135435 11655205), (B 6 [(M 18234795 6047875)])]),
      (B 5 [(M 34086855 11660933), (M 40287305 5459673), (B 11 [(M 16364060 5454685)])])]),
    (B 6 [
      (B 4 [(M 11359855 19022115), (M 14022903 16359037), (M 6050973 40287305)]),
      (B 4 [(B 15 [(M 16364055 34185305)]), (M 14022903 16359037), (M 6050973 40287305)]),
      (B 4 [(B 5 [(M 18231667 6050973)]), (M 11359855 19022115), (M 6050973 40287305)])]),
    (B 6 [
      (B 4 [(M 11359855 34975425), (B 5 [(M 16168035 14312455)]), (M 6050163 40287305)]),
      (B 8 [(M 16162237 34975425), (M 5457385 42747825), (M 34086855 18822292)]),
      (B 4 [(M 11359855 34975425), (B 5 [(M 6050163 18228967)]), (M 6050163 40287305)])]),
    (B 4 [
      (B 5 [
        (B 12 [(M 16362712 5459673)]),
        (B 11 [(M 18135435 11359960)]),
        (B 11 [(M 13426585 16167225)])]),
      (B 5 [(B 6 [(M 18135435 34775765)]), (M 42058785 6346253), (M 16364865 13426585)]),
      (M 6050063 40287405),
      (B 5 [(B 9 [(M 19022120 5457385)]), (M 16359067 13432413), (B 8 [(M 34089690 11359855)])])])]),
  (B 3 [
    (B 11 [
      (B 8 [(M 11359855 35073840), (M 34775760 16361902), (M 18819412 34089600)]),
      (B 8 [
        (M 11359855 35073840),
        (B 13 [(M 13426675 16363965), (M 34090545 11359855)]),
        (M 34086855 18822157)]),
      (M 34089690 11359855),
      (M 18135530 11359855)]),
    (B 4 [
      (M 6047875 40287405),
      (B 5 [(B 13 [(M 16463325 6047875)]), (B 11 [(M 40090575 5459573)])]),
      (B 5 [(M 19018987 5460483), (M 16363965 13426675), (B 11 [(M 40090575 5459573)])]),
      (B 11 [(M 16363955 13426675), (M 18822247 40287305)])]),
    (B 6 [
      (B 4 [
        (B 13 [(M 40090575 18133252)]),
        (B 5 [(M 14315965 34086855), (M 18233945 11359855)]),
        (M 11359855 19022075)]),
      (B 5 [(B 13 [(M 35074695 11359855)]), (B 4 [(M 14318243 16162237), (M 19120535 11359855)])]),
      (B 4 [
        (B 5 [(M 18231667 6050973), (M 16364055 42157205)]),
        (B 5 [(M 16359067 34188015), (M 19120535 11359855)]),
        (M 11359855 19022075)])]),
    (B 6 [
      (B 4 [(M 11359855 34975425), (M 14017165 16363965), (M 11359855 19021265)]),
      (B 5 [
        (B 4 [(M 14017165 16363965), (M 11359855 19021265)]),
        (B 8 [(M 34089600 16162237)]),
        (B 8 [(M 34185305 19019077), (M 34089600 16162237)])]),
      (B 4 [(M 11359855 34975425), (B 5 [(M 11660933 18130507)]), (M 16167135 42944615)])]),
    (B 4 [
      (B 5 [
        (B 15 [(M 18136340 6343255)]),
        (B 6 [(M 16168035 13426585), (M 13426585 16167225)]),
        (B 11 [(M 40090575 5459573)])]),
      (B 6 [(B 8 [(M 40090575 18133252)]), (B 8 [(M 11359855 34089690)])]),
      (B 6 [
        (B 5 [(M 16363955 13426675), (M 16168035 13426585)]),
        (M 16167225 34972625),
        (M 16167135 34972625)])])]),
  (B 3 [
    (M 18135425 34775760),
    (B 4 [
      (M 6047875 40287405),
      (B 5 [(B 13 [(M 16463325 6047875)]), (B 11 [(M 11359855 18233945)])]),
      (B 5 [(B 12 [(M 16463325 6047875)]), (B 12 [(M 16363965 6048820)])]),
      (B 11 [(M 18135425 11655205), (M 16167225 42058775)])]),
    (M 34086855 14022893),
    (M 42058775 6050163),
    (B 4 [
      (B 5 [
        (B 13 [(M 34775805 18135425), (M 16361767 6051018)]),
        (B 6 [(M 35074695 18135425), (M 42058775 16167225)]),
        (B 11 [(M 42058775 16167225)])]),
      (B 5 [(M 34086855 14318273), (M 42058775 6346263), (B 6 [(M 18233945 6045175)])]),
      (B 5 [(B 9 [(M 18135425 6344080)]), (M 16359037 13432403), (M 18135425 11655205)])]),
    (B 4 [
      (B 5 [
        (B 12 [(M 16362712 5459673)]),
        (B 11 [(M 18135425 11359960)]),
        (B 11 [(M 42058775 16167225)])]),
      (B 5 [(B 6 [(M 18233945 11359855)]), (M 42058775 6346263), (M 34086855 14318153)]),
      (B 5 [
        (M 40287405 5457385),
        (B 6 [(M 18135425 34775805), (M 18234755 11359855)]),
        (M 18135425 11655205)])])])])

def cert11 : Cert :=
(B 2 [
  (B 8 [
    (B 12 [
      (M 16359067 13431288),
      (M 18228952 11364573),
      (B 15 [(M 34976270 11364573), (M 34087160 11364573)]),
      (M 34086855 11364608)]),
    (B 12 [(M 34086855 14314870), (M 16162237 13431288), (M 16362712 13431288), (M 11364573 34086890)]),
    (M 11362420 34086855),
    (B 4 [
      (B 10 [(M 16162507 13431288), (M 11359960 34089600), (M 11364573 34087160)]),
      (M 16359337 13431288),
      (M 16359067 13431288),
      (B 10 [(M 34089600 14312410), (M 16162507 13431288), (M 11364573 34087160)]),
      (B 10 [(M 34972895 11364573), (M 16162507 13431288), (M 11359960 34089600)])]),
    (B 4 [
      (B 10 [(M 16162507 13431288), (M 11362390 34087170), (M 11364573 34087160)]),
      (M 16359337 13431288),
      (M 16359067 13431288),
      (B 10 [(M 34972905 11362390), (M 16162507 13431288), (M 11364573 34087160)]),
      (B 10 [(M 34972895 11364573), (M 16162507 13431288), (M 11362390 34087170)])])]),
  (B 8 [
    (M 34086855 18822142),
    (B 9 [
      (B 13 [
        (M 6050073 16362712),
        (M 16361767 5460528),
        (B 3 [(M 6045460 40289835), (M 18824330 34086855)])]),
      (B 12 [(M 6051018 16361767), (M 16361767 5460528), (M 11364573 34086890)]),
      (B 12 [(M 6045175 40289835), (M 11657665 34086855), (M 11364573 34086890)]),
      (B 12 [(M 11364573 34976270), (M 11657665 34086855)])]),
    (B 12 [(M 42159720 6045175), (M 11657665 34086855), (M 11364573 18232597), (M 11364573 34086890)]),
    (M 11362420 34086855),
    (B 3 [
      (B 4 [
        (B 14 [(M 11657680 34086855), (M 11359960 34089600)]),
        (M 6050973 16361782),
        (B 12 [(M 11659853 34086855)])]),
      (B 4 [(M 6045445 40289880), (M 42747780 16361782), (M 11364573 34972895)]),
      (M 34089600 18819442),
      (M 34086855 18822157),
      (M 34086855 18824330)]),
    (B 3 [
      (B 4 [(B 13 [(M 11362390 34087170)]), (M 6050973 16361782), (M 6048790 16363955)]),
      (B 4 [(B 13 [(M 18823372 34086855)]), (M 11362390 34972905), (M 11364573 34972895)]),
      (B 4 [
        (B 5 [(M 5459583 18819442), (M 42159725 6045175)]),
        (B 5 [(M 18819442 5459583), (M 40287405 18233840)]),
        (M 11364573 34972625)]),
      (M 34086855 18822157),
      (M 34086855 18824330)])]),
  (B 3 [
    (M 18133237 34775760),
    (M 42061305 6045445),
    (M 34086855 14019625),
    (B 4 [
      (B 5 [
        (M 18133237 6346263),
        (B 6 [(M 19118617 34086855), (M 42061305 16162237)]),
        (B 12 [(M 42061305 16162237)])]),
      (B 5 [(M 34972905 13429135), (M 34972905 13429105), (M 40287405 5459573)]),
      (B 5 [
        (B 10 [(M 16363955 13430320)]),
        (B 6 [(M 34775805 16363955), (M 35071325 11364573)]),
        (M 34086855 11659853)])]),
    (B 4 [
      (B 5 [(M 16364865 13429135), (M 19019887 5459583), (M 18133237 6346223)]),
      (B 5 [(B 6 [(M 16168035 13429135)]), (M 42061305 6340705), (M 40287405 5459573)]),
      (B 5 [(B 6 [(M 18822157 34086855)]), (B 6 [(M 34086855 18822157)]), (M 34086855 11659853)])]),
    (B 4 [
      (B 12 [(M 16364865 13429135), (M 16162237 42061305)]),
      (M 6050063 40287405),
      (M 11364573 34972625),
      (B 5 [(B 10 [(M 16359352 5460483)]), (B 6 [(M 34775795 16363965), (M 34775765 16363965)])])])]),
  (B 3 [
    (B 12 [
      (B 13 [(M 34778505 16359067), (B 15 [(M 18136650 35071040)])]),
      (B 13 [(B 14 [(M 34778505 16359037), (M 34089600 11359960)]), (M 5454685 18825555)]),
      (M 18136335 11362420),
      (M 34086855 11364608)]),
    (B 6 [
      (B 13 [(M 18235065 6045175), (B 4 [(M 11364573 19019932), (M 11364573 34972625)])]),
      (B 5 [
        (M 5457385 18825285),
        (M 5454955 18825285),
        (B 4 [(M 16361767 34775805), (M 5459573 40287405)])]),
      (B 5 [(B 13 [(M 18232882 11364573)]), (B 13 [(M 34086855 16164952)])])]),
    (B 4 [
      (B 6 [(B 14 [(M 18825555 5454655)]), (M 16162237 34975335), (M 16162207 34975335)]),
      (B 6 [(B 15 [(M 18234785 34972905)]), (B 15 [(M 11364573 34086890)])]),
      (B 5 [
        (B 12 [(M 16363955 34775805)]),
        (B 6 [(M 18825285 5454955), (M 18136335 35071325)]),
        (M 34086855 11659853)])]),
    (B 4 [
      (B 6 [(B 13 [(M 18235065 6045145)]), (B 13 [(M 6045145 18136650)]), (B 12 [(M 16167135 34086890)])]),
      (B 6 [(B 13 [(M 16162237 34089600)]), (B 5 [(M 19118617 34086855), (M 18136335 35071325)])]),
      (B 6 [(B 13 [(M 6047890 18136335)]), (B 8 [(M 34188015 16359067)])])]),
    (B 4 [
      (B 12 [(M 18136335 11657665), (M 18825275 40289835)]),
      (M 6050063 40287405),
      (M 11364573 34972625),
      (B 5 [(B 12 [(M 16363965 34775795)]), (B 6 [(M 13432503 16162237), (M 18825245 5454955)])])])]),
  (B 3 [
    (B 8 [
      (M 34775760 16361767),
      (B 9 [(M 5457385 18825285), (M 5458300 18824340), (B 12 [(M 11657665 34775760)])]),
      (M 34086855 11362420),
      (M 18133252 34775760)]),
    (B 4 [
      (M 6047875 40287405),
      (B 6 [
        (B 5 [(M 42947085 5454655), (M 11659853 34086855)]),
        (M 16162507 42947085),
        (M 18822157 34086855)]),
      (B 5 [(M 18135435 6344035), (M 18135435 11655205), (M 16359037 13431333)]),
      (B 5 [
        (B 10 [(M 18135435 11359960)]),
        (B 6 [(M 40385855 18135435), (M 40385825 18135435)]),
        (M 34086855 11659853)])]),
    (B 4 [
      (B 6 [(B 15 [(M 19022115 34185575)]), (B 8 [(M 11657665 34086855)])]),
      (B 6 [(B 15 [(M 11364573 34086890)]), (B 8 [(M 42159765 16359037)])]),
      (B 5 [
        (B 12 [(M 11364573 35074685)]),
        (B 6 [(M 18825285 5454955), (M 6346523 16162207)]),
        (M 34086855 11659853)])]),
    (B 6 [
      (B 5 [(M 5454685 18825555), (M 5454655 18825555), (B 14 [(M 5459573 16165852)])]),
      (B 4 [(M 6045445 40289835), (M 11364573 19016557), (M 11364573 34972895)]),
      (B 4 [(M 6045445 40289835), (B 8 [(M 34086855 11657665)]), (M 11364573 34972895)])]),
    (B 4 [
      (B 5 [(M 40289835 5454955), (M 34086855 11657665), (B 10 [(M 18229237 11364573)])]),
      (B 5 [(B 8 [(M 16362682 6050063)]), (B 8 [(M 16364865 13429150)])]),
      (M 6050063 40287405),
      (M 11364573 34972625)])]),
  (B 3 [
    (B 8 [
      (M 34775760 16361767),
      (B 9 [
        (B 13 [(M 19117402 34086855), (M 18130822 11364573)]),
        (B 10 [(M 19118617 34086855), (M 34087160 11364573)]),
        (M 5457385 18825245)]),
      (M 34086855 11362420),
      (M 18130507 34778505)]),
    (B 4 [
      (M 6047875 40287405),
      (B 5 [(B 6 [(M 34778505 18130507)]), (B 6 [(M 18229237 11364573)]), (M 16359067 13431293)]),
      (B 5 [(M 19018987 5460483), (M 16363965 13426675), (B 10 [(M 40090575 5459573)])]),
      (B 10 [(M 16363955 13426675), (M 16162507 42947045), (M 11364573 18130822)])]),
    (B 4 [
      (B 6 [(B 13 [(M 40090575 18133252)]), (B 8 [(M 11657665 34086855)])]),
      (B 6 [(B 5 [(M 19118617 34086855), (M 13431293 16162507)]), (B 8 [(M 40388295 18130507)])]),
      (B 6 [
        (B 12 [(M 11659853 18130507), (M 11362420 34086855)]),
        (B 5 [(M 40388285 18130507), (M 19022075 5454955)]),
        (B 10 [(M 19022075 5454955)])])]),
    (B 6 [
      (B 5 [
        (B 13 [(M 18232612 11364573)]),
        (B 4 [(M 19118617 34086855), (M 16363955 14017165)]),
        (M 18234755 6045445)]),
      (B 4 [(M 6045445 40289835), (M 11364573 19016557), (M 11364573 34972895)]),
      (B 4 [(M 6045445 40289835), (B 8 [(M 34776075 13429105)]), (M 11364573 34972895)])]),
    (B 6 [
      (B 5 [(B 8 [(M 40289835 6045175)]), (B 4 [(M 40289835 6045175), (M 13431293 16359337)])]),
      (B 4 [(M 6045175 40289835), (B 8 [(M 40090575 18133252)]), (M 11364573 34972625)]),
      (B 8 [(M 34775805 16361767), (M 13429105 34775805)])])]),
  (B 3 [
    (M 18135425 34775760),
    (B 4 [
      (M 6047875 40287405),
      (B 5 [
        (M 42947075 5460483),
        (B 6 [(M 40385865 18135425), (M 16162207 42947075)]),
        (M 16359067 13431293)]),
      (B 5 [(B 10 [(M 16359352 5460483)]), (B 6 [(M 40385865 18135425), (M 42157295 16363965)])]),
      (B 5 [(M 18135425 6344035), (M 18135425 11655205), (M 16359037 13431323)])]),
    (B 4 [
      (B 5 [(M 34086855 11657665), (M 34086855 14318273), (M 16359067 13431293)]),
      (B 5 [(B 12 [(M 18135425 35074695)]), (B 6 [(M 6346533 16162237), (M 18825245 5454955)])]),
      (B 5 [(M 18135425 6344035), (M 19022075 5454955), (M 16359037 13431323)])]),
    (B 4 [
      (M 6045445 40289835),
      (B 5 [(M 34086855 11657665), (M 34086855 14318273), (M 16359067 13431293)]),
      (B 5 [
        (B 6 [(M 42747815 16363965), (M 42747785 16363965)]),
        (B 6 [(M 16463325 6045445), (M 18234755 6045445)])]),
      (B 5 [
        (M 42944615 5457385),
        (B 6 [(M 14318243 16162237), (M 19120805 34086855)]),
        (M 16359037 13431323)])]),
    (M 34086855 14021813),
    (B 4 [
      (B 5 [(M 40289835 5454955), (M 34086855 11657665), (B 10 [(M 42157295 6050073)])]),
      (B 5 [(B 8 [(M 16364865 6047890)]), (B 8 [(M 16362712 6050073)])]),
      (B 5 [(M 40287405 5457385), (M 34972905 13431323), (M 16359337 13431293)])])])])

set_option maxHeartbeats 8000000 in
theorem cert_valid_9 : checkCert (setPair m0 1 9) cert9 = true := by decide

set_option maxHeartbeats 8000000 in
theorem cert_valid_10 : checkCert (setPair m0 1 10) cert10 = true := by decide

set_option maxHeartbeats 8000000 in
theorem cert_valid_11 : checkCert (setPair m0 1 11) cert11 = true := by decide

lemma prevF_ltN {x : Nat} (hx : x < 16) : prevF x < 16 := by
  simp only [prevF, Nat.blt_eq, beq_iff_eq]; split_ifs <;> omega

lemma nextF_ltN {x : Nat} (hx : x < 16) : nextF x < 16 := by
  simp only [nextF, Nat.blt_eq, beq_iff_eq]; split_ifs <;> omega

def cross4M1 (u : Fin 7) (v : Fin 9) (dir : Bool) (x : Fin 16) : Fin 16 :=
  if hx : x.val < 7 then
    let pos := (x.val + 7 - ((u.val + 1) % 7)) % 7
    if pos = 6 then ⟨7 + v.val, by omega⟩
    else if pos % 2 = 0 then ⟨nextF x.val, nextF_ltN x.isLt⟩
    else ⟨prevF x.val, prevF_ltN x.isLt⟩
  else
    let b0 := x.val - 7
    let pos := if dir then (b0 + 9 - v.val) % 9 else (v.val + 9 - b0) % 9
    if pos = 0 then ⟨u.val, by omega⟩
    else if pos % 2 = 1 then
      ⟨if dir then nextF x.val else prevF x.val, by
        split_ifs
        · exact nextF_ltN x.isLt
        · exact prevF_ltN x.isLt⟩
    else
      ⟨if dir then prevF x.val else nextF x.val, by
        split_ifs
        · exact prevF_ltN x.isLt
        · exact nextF_ltN x.isLt⟩

def cross4M2 (u : Fin 7) (v : Fin 9) (dir : Bool) (x : Fin 16) : Fin 16 :=
  let v' : Nat := if dir then prevF (7 + v.val) else nextF (7 + v.val)
  if hx : x.val < 7 then
    let pos := (x.val + 7 - ((u.val + 1) % 7)) % 7
    if pos = 0 then ⟨v', by
      dsimp only [v']; split_ifs
      · exact prevF_ltN (by omega)
      · exact nextF_ltN (by omega)⟩
    else if pos % 2 = 1 then ⟨nextF x.val, nextF_ltN x.isLt⟩
    else ⟨prevF x.val, prevF_ltN x.isLt⟩
  else
    let b0 := x.val - 7
    let pos := if dir then (b0 + 9 - v.val) % 9 else (v.val + 9 - b0) % 9
    if pos = 8 then ⟨nextF u.val, nextF_ltN (by omega)⟩
    else if pos % 2 = 0 then
      ⟨if dir then nextF x.val else prevF x.val, by
        split_ifs
        · exact nextF_ltN x.isLt
        · exact prevF_ltN x.isLt⟩
    else
      ⟨if dir then prevF x.val else nextF x.val, by
        split_ifs
        · exact prevF_ltN x.isLt
        · exact nextF_ltN x.isLt⟩

lemma cross4_matchings_valid :
    ∀ (u : Fin 7) (v : Fin 9) (dir : Bool) (x : Fin 16),
      let M₁ := cross4M1 u v dir
      let M₂ := cross4M2 u v dir
      let v' : Nat := if dir then prevF (7 + v.val) else nextF (7 + v.val)
      M₁ (M₁ x) = x ∧ M₂ (M₂ x) = x ∧ M₁ x ≠ x ∧ M₂ x ≠ x ∧ M₁ x ≠ M₂ x ∧
      (adjFB x.val (M₁ x).val = true ∨
        (x.val = u.val ∧ (M₁ x).val = 7 + v.val) ∨
        (x.val = 7 + v.val ∧ (M₁ x).val = u.val)) ∧
      (adjFB x.val (M₂ x).val = true ∨
        (x.val = nextF u.val ∧ (M₂ x).val = v') ∨
        (x.val = v' ∧ (M₂ x).val = nextF u.val)) := by
  decide

lemma adjFB_symm : ∀ x y : Fin 16, adjFB x.val y.val = adjFB y.val x.val := by decide
lemma adjFB_irrefl : ∀ x : Fin 16, adjFB x.val x.val = false := by decide
lemma prevF_adjFB : ∀ x : Fin 16, adjFB x.val (prevF x.val) = true := by decide
lemma nextF_adjFB : ∀ x : Fin 16, adjFB x.val (nextF x.val) = true := by decide
lemma nextF_prevF : ∀ x : Fin 16, nextF (prevF x.val) = x.val := by decide
lemma prevF_ne_nextF : ∀ x : Fin 16, prevF x.val ≠ nextF x.val := by decide

lemma evalChoice_entry (m : Vec18) (p x : Nat) :
    evalChoice m p x = prevF x ∨ evalChoice m p x = nextF x ∨ evalChoice m p x = getAt m x := by
  unfold evalChoice
  dsimp only
  by_cases h0 : (p / pow3 x % 3 == 0) = true
  · simp [h0]
  · by_cases h1 : (p / pow3 x % 3 == 1) = true
    · simp [h0, h1]
    · simp [h0, h1]

def mkGraphRaw (mate : Fin 16 → Fin 16) (hinvol : Function.Involutive mate)
    (hnoFix : ∀ x, mate x ≠ x) : SimpleGraph (Fin 16) where
  Adj u v := adjFB u.val v.val = true ∨ mate u = v
  symm := ⟨fun u v h => by
    rcases h with h | h
    · exact Or.inl (by rwa [adjFB_symm])
    · exact Or.inr (by rw [← h, hinvol u])⟩
  loopless := ⟨fun u h => by
    rcases h with h | h
    · rw [adjFB_irrefl] at h; exact Bool.false_ne_true h
    · exact hnoFix u h⟩

instance instDecidableRelMkGraphRaw (mate : Fin 16 → Fin 16) (hinvol : Function.Involutive mate)
    (hnoFix : ∀ x, mate x ≠ x) : DecidableRel (mkGraphRaw mate hinvol hnoFix).Adj :=
  fun u v => inferInstanceAs (Decidable (adjFB u.val v.val = true ∨ mate u = v))

structure ValidMate (mate : Fin 16 → Fin 16) : Prop where
  invol : Function.Involutive mate
  noFix : ∀ x, mate x ≠ x
  noF : ∀ x, adjFB x.val (mate x).val = false
  noDist2 : ∀ x y : Fin 16, adjFB x.val y.val = true → adjFB y.val (mate x).val = false
  cross5 : 5 ≤ (Finset.univ.filter (fun x : Fin 16 => x.val < 7 ∧ 7 ≤ (mate x).val)).card
  noCutA : ∀ (P : Fin 16 → Bool) (u0 u1 u2 u3 : Fin 16),
    (∀ x : Fin 16, x.val < 7 → P x = true) →
    u0 ≠ u1 → u0 ≠ u2 → u0 ≠ u3 → u1 ≠ u2 → u1 ≠ u3 → u2 ≠ u3 →
    P u0 = false → P u1 = false → P u2 = false → P u3 = false →
    (mkGraphRaw mate invol noFix).Adj u0 u1 →
    (mkGraphRaw mate invol noFix).Adj u1 u2 →
    (mkGraphRaw mate invol noFix).Adj u2 u3 →
    (mkGraphRaw mate invol noFix).Adj u3 u0 →
    4 ≤ ({e0 : Sym2 (Fin 16) | ∃ u v : Fin 16,
      e0 = s(u, v) ∧ P u = true ∧ P v = false ∧ (mkGraphRaw mate invol noFix).Adj u v} :
      Set (Sym2 (Fin 16))).ncard
  noCover : ¬ ∃ S T : Finset (Sym2 (Fin 16)),
    let G := mkGraphRaw mate invol noFix
    S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧ S ∪ T = G.edgeFinset ∧
      (∀ v, Even (S.filter (v ∈ ·)).card) ∧ (∀ v, Even (T.filter (v ∈ ·)).card)

def mkGraph {mate : Fin 16 → Fin 16} (hm : ValidMate mate) : SimpleGraph (Fin 16) :=
  mkGraphRaw mate hm.invol hm.noFix

instance instDecidableRelMkGraph {mate : Fin 16 → Fin 16} (hm : ValidMate mate) :
    DecidableRel (mkGraph hm).Adj :=
  instDecidableRelMkGraphRaw mate hm.invol hm.noFix

lemma mkGraph_degree {mate : Fin 16 → Fin 16} (hm : ValidMate mate)
    [DecidableRel (mkGraph hm).Adj] (v : Fin 16) :
    (mkGraph hm).degree v = 3 := by
  let p : Fin 16 := ⟨prevF v.val, prevF_ltN v.isLt⟩
  let q : Fin 16 := ⟨nextF v.val, nextF_ltN v.isLt⟩
  have hpq : p ≠ q := fun h => prevF_ne_nextF v (congrArg Fin.val h)
  have hpm : p ≠ mate v := by
    intro h; have h1 := hm.noF v; rw [← h, prevF_adjFB v] at h1; cases h1
  have hqm : q ≠ mate v := by
    intro h; have h1 := hm.noF v; rw [← h, nextF_adjFB v] at h1; cases h1
  have hnbrs : (mkGraph hm).neighborFinset v = {p, q, mate v} := by
    ext w
    rw [SimpleGraph.mem_neighborFinset]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    change (adjFB v.val w.val = true ∨ mate v = w) ↔ _
    constructor
    · rintro (hadj | hmw)
      · unfold adjFB at hadj
        simp only [Bool.or_eq_true, beq_iff_eq] at hadj
        rcases hadj with h1 | h2
        · exact Or.inl (Fin.ext h1)
        · exact Or.inr (Or.inl (Fin.ext h2))
      · exact Or.inr (Or.inr hmw.symm)
    · rintro (rfl | rfl | rfl)
      · exact Or.inl (prevF_adjFB v)
      · exact Or.inl (nextF_adjFB v)
      · exact Or.inr rfl
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnbrs,
    Finset.card_insert_of_notMem (by simp [hpq, hpm]),
    Finset.card_pair hqm]

lemma ValidMate.forbidB_false {mate : Fin 16 → Fin 16} (hm : ValidMate mate) (x : Fin 16) :
    forbidB x.val (mate x).val = false := by
  unfold forbidB
  have h1 : (x.val == (mate x).val) = false := beq_false_of_ne (fun h => hm.noFix x (Fin.ext h.symm))
  have h2 : adjFB x.val (mate x).val = false := hm.noF x
  have h3 : adjFB (prevF x.val) (mate x).val = false :=
    hm.noDist2 x ⟨prevF x.val, prevF_ltN x.isLt⟩ (prevF_adjFB x)
  have h4 : adjFB (nextF x.val) (mate x).val = false :=
    hm.noDist2 x ⟨nextF x.val, nextF_ltN x.isLt⟩ (nextF_adjFB x)
  simp [h1, h2, h3, h4]

lemma agrees_m0 {mate : Fin 16 → Fin 16} (hm : ValidMate mate) (h0 : mate 0 = 7) :
    Agrees mate m0 := by
  have h := agrees_setPair_raw hm.invol hm.noFix agrees_mEmpty 0
  simpa [m0, h0] using h

lemma cross4_contradiction {mate : Fin 16 → Fin 16} (hm : ValidMate mate) (u : Fin 7)
    (hmuA : 7 ≤ (mate ⟨u.val, by omega⟩).val)
    (_hmu2A : 7 ≤ (mate ⟨nextF u.val, nextF_ltN (by omega)⟩).val)
    (hadj : (mate ⟨nextF u.val, nextF_ltN (by omega)⟩).val = prevF (mate ⟨u.val, by omega⟩).val ∨
            (mate ⟨nextF u.val, nextF_ltN (by omega)⟩).val = nextF (mate ⟨u.val, by omega⟩).val) :
    False := by
  let uN : Fin 16 := ⟨u.val, by omega⟩
  have hmuA' : 7 ≤ (mate uN).val := hmuA
  let u2 : Fin 16 := ⟨nextF u.val, nextF_ltN (by omega)⟩
  let v : Fin 9 := ⟨(mate uN).val - 7, by omega⟩
  have hv_eq : 7 + v.val = (mate uN).val := by dsimp only [v]; omega
  let dir : Bool := decide ((mate u2).val = prevF (mate uN).val)
  have hdir_eq : (mate u2).val = if dir then prevF (7 + v.val) else nextF (7 + v.val) := by
    rw [hv_eq]
    dsimp only [dir]
    rcases hadj with hp | hn
    · rw [if_pos (decide_eq_true hp)]; exact hp
    · by_cases hp : (mate u2).val = prevF (mate uN).val
      · rw [if_pos (decide_eq_true hp)]; exact hp
      · rw [if_neg (by simp [hp])]; exact hn
  apply hm.noCover
  refine even_cover_of_two_matchings (mkGraphRaw mate hm.invol hm.noFix) (mkGraph_degree hm)
    (cross4M1 u v dir) (cross4M2 u v dir) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x; exact (cross4_matchings_valid u v dir x).1
  · intro x; exact (cross4_matchings_valid u v dir x).2.1
  · intro x; exact (cross4_matchings_valid u v dir x).2.2.1
  · intro x; exact (cross4_matchings_valid u v dir x).2.2.2.1
  · intro x; exact (cross4_matchings_valid u v dir x).2.2.2.2.1
  · intro x
    rcases (cross4_matchings_valid u v dir x).2.2.2.2.2.1 with hf | ⟨hx, hm1⟩ | ⟨hx, hm1⟩
    · exact Or.inl hf
    · refine Or.inr (Fin.ext ?_)
      have hxu : x = uN := Fin.ext hx
      rw [hm1, hxu, hv_eq]
    · refine Or.inr (Fin.ext ?_)
      have hxm : x = mate uN := Fin.ext (by rw [hx, hv_eq])
      rw [hm1, hxm, hm.invol uN]
  · intro x
    rcases (cross4_matchings_valid u v dir x).2.2.2.2.2.2 with hf | ⟨hx, hm2⟩ | ⟨hx, hm2⟩
    · exact Or.inl hf
    · refine Or.inr (Fin.ext ?_)
      have hxu : x = u2 := Fin.ext hx
      rw [hm2, hxu, ← hdir_eq]
    · refine Or.inr (Fin.ext ?_)
      have hxm : x = mate u2 := Fin.ext (by rw [hx, ← hdir_eq])
      rw [hm2, hxm, hm.invol u2]

lemma not_createsCross4 {mate : Fin 16 → Fin 16} (hm : ValidMate mate) {m : Vec18}
    (hag : Agrees mate m) (u : Fin 16) : createsCross4 m u.val (mate u).val = false := by
  by_contra h
  have htrue : createsCross4 m u.val (mate u).val = true := Bool.eq_true_of_not_eq_false h
  have hhelper : ∀ (x : Fin 16), x.val < 7 → 7 ≤ (mate x).val →
      ((let a0 := getAt m (prevF x.val)
        let b0 := getAt m (nextF x.val)
        (7 ≤ a0 ∧ a0 < 16 ∧ (a0 = prevF (mate x).val ∨ a0 = nextF (mate x).val)) ∨
        (7 ≤ b0 ∧ b0 < 16 ∧ (b0 = prevF (mate x).val ∨ b0 = nextF (mate x).val)))) → False := by
    intro x hxA hmxA hcond
    rcases hcond with ⟨hAa, hNa, hadja⟩ | ⟨hAb, hNb, hadjb⟩
    · let px : Fin 7 := ⟨prevF x.val, by simp only [prevF, Nat.blt_eq, beq_iff_eq]; split_ifs <;> omega⟩
      have hnpx : nextF px.val = x.val := nextF_prevF x
      have hpa : getAt m px.val = (mate ⟨px.val, by omega⟩).val := by
        rcases hag.1 ⟨px.val, by omega⟩ with hN | heq
        · dsimp only [px] at hN; omega
        · exact heq
      have heqx : (⟨nextF px.val, nextF_ltN (by omega)⟩ : Fin 16) = x := Fin.ext hnpx
      have hsym : (mate x).val = prevF (mate ⟨px.val, by omega⟩).val ∨
                  (mate x).val = nextF (mate ⟨px.val, by omega⟩).val := by
        have hfb : adjFB (mate x).val (mate ⟨px.val, by omega⟩).val = true := by
          unfold adjFB
          simp only [Bool.or_eq_true, beq_iff_eq]
          rw [← hpa]
          exact hadja
        rw [adjFB_symm] at hfb
        unfold adjFB at hfb
        simpa [Bool.or_eq_true, beq_iff_eq] using hfb
      exact cross4_contradiction hm px (by rw [← hpa]; exact hAa) (by rw [heqx]; exact hmxA)
        (by rw [heqx]; exact hsym)
    · let ux : Fin 7 := ⟨x.val, hxA⟩
      let nx : Fin 16 := ⟨nextF x.val, nextF_ltN x.isLt⟩
      have hnb : getAt m nx.val = (mate nx).val := by
        rcases hag.1 nx with hN | heq
        · dsimp only [nx] at hN; omega
        · exact heq
      exact cross4_contradiction hm ux hmxA (by rw [← hnb]; exact hAb)
        (by rw [← hnb]; exact hadjb)
  unfold createsCross4 at htrue
  split_ifs at htrue with h1 h2
  · simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h1
    simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, beq_iff_eq] at htrue
    exact hhelper u h1.1 h1.2 (by
      rcases htrue with ⟨⟨hAa, hNa⟩, ha0⟩ | ⟨⟨hAb, hNb⟩, hb0⟩
      · exact Or.inl ⟨hAa, hNa, ha0⟩
      · exact Or.inr ⟨hAb, hNb, hb0⟩)
  · simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h2
    simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, beq_iff_eq] at htrue
    have hmu := hhelper (mate u) h2.1 (by rw [hm.invol u]; exact h2.2)
    rw [hm.invol u] at hmu
    exact hmu (by
      rcases htrue with ⟨⟨hAa, hNa⟩, ha0⟩ | ⟨⟨hAb, hNb⟩, hb0⟩
      · exact Or.inl ⟨hAa, hNa, ha0⟩
      · exact Or.inr ⟨hAb, hNb, hb0⟩)

lemma not_checkMatchPair {mate : Fin 16 → Fin 16} (hm : ValidMate mate) {m : Vec18}
    (hag : Agrees mate m) (p1 p2 : Nat) : checkMatchPair m p1 p2 = false := by
  by_contra h
  have htrue : checkMatchPair m p1 p2 = true := Bool.eq_true_of_not_eq_false h
  unfold checkMatchPair at htrue
  have hall : ∀ x : Fin 16, checkMatchAt m p1 p2 x.val = true := by
    simp only [Bool.and_eq_true] at htrue
    rcases htrue with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩
    intro x
    fin_cases x <;> assumption
  have hspec : ∀ x : Fin 16,
      evalChoice m p1 x.val < 16 ∧ evalChoice m p2 x.val < 16 ∧
      evalChoice m p1 x.val ≠ x.val ∧ evalChoice m p2 x.val ≠ x.val ∧
      evalChoice m p1 x.val ≠ evalChoice m p2 x.val ∧
      evalChoice m p1 (evalChoice m p1 x.val) = x.val ∧
      evalChoice m p2 (evalChoice m p2 x.val) = x.val := by
    intro x
    have hx := hall x
    unfold checkMatchAt at hx
    simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true', beq_eq_false_iff_ne,
      beq_iff_eq] at hx
    rcases hx with ⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩
    exact ⟨a1, a2, a3, a4, a5, a6, a7⟩
  let M₁ : Fin 16 → Fin 16 := fun x => ⟨evalChoice m p1 x.val, (hspec x).1⟩
  let M₂ : Fin 16 → Fin 16 := fun x => ⟨evalChoice m p2 x.val, (hspec x).2.1⟩
  have hadj : ∀ (p : Nat) (x : Fin 16) (hy : evalChoice m p x.val < 16),
      (mkGraph hm).Adj x ⟨evalChoice m p x.val, hy⟩ := by
    intro p x hy
    rcases evalChoice_entry m p x.val with hpr | hnx | hmt
    · left
      change adjFB x.val (evalChoice m p x.val) = true
      rw [hpr]; exact prevF_adjFB x
    · left
      change adjFB x.val (evalChoice m p x.val) = true
      rw [hnx]; exact nextF_adjFB x
    · right
      rcases hag.1 x with hN | heq
      · omega
      · exact Fin.ext (by rw [← heq, ← hmt])
  apply hm.noCover
  refine even_cover_of_two_matchings (mkGraphRaw mate hm.invol hm.noFix) (mkGraph_degree hm) M₁ M₂ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x; exact Fin.ext (hspec x).2.2.2.2.2.1
  · intro x; exact Fin.ext (hspec x).2.2.2.2.2.2
  · intro x h; exact (hspec x).2.2.1 (congrArg Fin.val h)
  · intro x h; exact (hspec x).2.2.2.1 (congrArg Fin.val h)
  · intro x h; exact (hspec x).2.2.2.2.1 (congrArg Fin.val h)
  · intro x; exact hadj p1 x (hspec x).1
  · intro x; exact hadj p2 x (hspec x).2.1

lemma crossCount_le_possible {mate : Fin 16 → Fin 16} {m : Vec18} (hag : Agrees mate m) :
    (Finset.univ.filter (fun x : Fin 16 => x.val < 7 ∧ 7 ≤ (mate x).val)).card ≤
      countCrossPossible m := by
  let f : Fin 7 → Nat := fun u =>
    let mu := getAt m u.val
    if mu == 16 || Nat.ble 7 mu then 1 else 0
  have hsum : countCrossPossible m = ∑ u : Fin 7, f u := by
    unfold countCrossPossible
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, f, add_zero]
    norm_num
    omega
  rw [hsum]
  let g : Fin 7 → Nat := fun u =>
    if 7 ≤ (mate ⟨u.val, by omega⟩).val then 1 else 0
  have hcard : (Finset.univ.filter (fun x : Fin 16 => x.val < 7 ∧ 7 ≤ (mate x).val)).card =
      ∑ u : Fin 7, g u := by
    have h1 : ∑ u : Fin 7, g u =
        (Finset.univ.filter (fun u : Fin 7 => 7 ≤ (mate ⟨u.val, by omega⟩).val)).card := by
      simp [g]
    rw [h1]
    refine Finset.card_bij (fun x hx => (⟨x.val, (Finset.mem_filter.mp hx).2.1⟩ : Fin 7)) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact hx.2
    · intro x₁ _ x₂ _ h; exact Fin.ext (congrArg (fun z : Fin 7 => z.val) h)
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      refine ⟨⟨u.val, by omega⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨u.isLt, hu⟩
  rw [hcard]
  refine Finset.sum_le_sum fun u _ => ?_
  dsimp only [g, f]
  split_ifs with h1 h2
  · exact le_rfl
  · exfalso
    have h2' : ¬ (getAt m u.val = 16 ∨ 7 ≤ getAt m u.val) := by
      simpa [Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h2
    rcases hag.1 ⟨u.val, by omega⟩ with hN | heq
    · exact h2' (Or.inl hN)
    · exact h2' (Or.inr (by rw [heq]; exact h1))
  · exact Nat.zero_le _
  · exact le_rfl

lemma not_checkCut4 {mate : Fin 16 → Fin 16} (hm : ValidMate mate) {m : Vec18}
    (hag : Agrees mate m) (mask u0 u1 u2 u3 : Nat) : checkCut4 m mask u0 u1 u2 u3 = false := by
  by_contra h
  have htrue : checkCut4 m mask u0 u1 u2 u3 = true := Bool.eq_true_of_not_eq_false h
  unfold checkCut4 at htrue
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq, beq_eq_false_iff_ne] at htrue
  rcases htrue with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hallB, hb0⟩, hb1⟩, hb2⟩, hb3⟩, hb4⟩, hb5⟩, hb6⟩, hu0⟩, hu1⟩, hu2⟩, hu3⟩, h01⟩, h02⟩, h03⟩, h12⟩, h13⟩, h23⟩, hPu0⟩, hPu1⟩, hPu2⟩, hPu3⟩, ha01⟩, ha12⟩, ha23⟩, ha30⟩, hlt4⟩
  have hall : ∀ x : Fin 16, getAt m x.val = (mate x).val := by
    have hlt : ∀ x : Fin 16, getAt m x.val < 16 := by
      unfold allAssigned at hallB
      simp only [Bool.and_eq_true, Nat.blt_eq] at hallB
      rcases hallB with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩
      intro x; fin_cases x <;> assumption
    intro x
    rcases hag.1 x with hN | heq
    · have := hlt x; omega
    · exact heq
  let P : Fin 16 → Bool := fun x => bitB mask x.val
  have hPA : ∀ x : Fin 16, x.val < 7 → P x = true := by
    intro x hx
    have hcases : x.val = 0 ∨ x.val = 1 ∨ x.val = 2 ∨ x.val = 3 ∨ x.val = 4 ∨ x.val = 5 ∨ x.val = 6 := by omega
    rcases hcases with h | h | h | h | h | h | h <;> simp [P, h, hb0, hb1, hb2, hb3, hb4, hb5, hb6]
  let f0 : Fin 16 := ⟨u0, hu0⟩
  let f1 : Fin 16 := ⟨u1, hu1⟩
  let f2 : Fin 16 := ⟨u2, hu2⟩
  let f3 : Fin 16 := ⟨u3, hu3⟩
  have hadj_of_adjM : ∀ (x y : Fin 16), adjM m x.val y.val = true →
      (mkGraphRaw mate hm.invol hm.noFix).Adj x y := by
    intro x y hxy
    unfold adjM at hxy
    simp only [Bool.or_eq_true, beq_iff_eq] at hxy
    rcases hxy with hfb | hmt
    · exact Or.inl hfb
    · rw [hall x] at hmt; exact Or.inr (Fin.ext hmt)
  have hcut4 := hm.noCutA P f0 f1 f2 f3 hPA
    (fun h => h01 (congrArg Fin.val h)) (fun h => h02 (congrArg Fin.val h))
    (fun h => h03 (congrArg Fin.val h)) (fun h => h12 (congrArg Fin.val h))
    (fun h => h13 (congrArg Fin.val h)) (fun h => h23 (congrArg Fin.val h))
    hPu0 hPu1 hPu2 hPu3
    (hadj_of_adjM f0 f1 ha01) (hadj_of_adjM f1 f2 ha12)
    (hadj_of_adjM f2 f3 ha23) (hadj_of_adjM f3 f0 ha30)
  let Fcross : Finset (Fin 16) :=
    Finset.univ.filter (fun x : Fin 16 => (P x != P ⟨nextF x.val, nextF_ltN x.isLt⟩) = true)
  let Mcross : Finset (Fin 16) :=
    Finset.univ.filter (fun x : Fin 16 => (P x && !(P (mate x))) = true)
  let coverSet : Finset (Sym2 (Fin 16)) :=
    Fcross.image (fun x => s(x, (⟨nextF x.val, nextF_ltN x.isLt⟩ : Fin 16))) ∪
    Mcross.image (fun x => s(x, mate x))
  have hsub : ({e0 : Sym2 (Fin 16) | ∃ u v : Fin 16,
      e0 = s(u, v) ∧ P u = true ∧ P v = false ∧ (mkGraphRaw mate hm.invol hm.noFix).Adj u v} :
      Set (Sym2 (Fin 16))) ⊆ (coverSet : Set (Sym2 (Fin 16))) := by
    intro e0 he0
    rcases he0 with ⟨u, v, rfl, hPu, hPv, hadj⟩
    simp only [Finset.mem_coe, coverSet, Finset.mem_union, Finset.mem_image, Fcross, Mcross,
      Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hadj with hfb | hmt
    · left
      unfold adjFB at hfb
      simp only [Bool.or_eq_true, beq_iff_eq] at hfb
      rcases hfb with hpr | hnx
      · have hnv : (⟨nextF v.val, nextF_ltN v.isLt⟩ : Fin 16) = u := Fin.ext (by
          dsimp only; rw [hpr]; exact nextF_prevF u)
        refine ⟨v, ?_, by rw [hnv, Sym2.eq_swap]⟩
        rw [hnv, hPv, hPu]; rfl
      · have hnu : (⟨nextF u.val, nextF_ltN u.isLt⟩ : Fin 16) = v := Fin.ext hnx.symm
        refine ⟨u, ?_, by rw [hnu]⟩
        rw [hnu, hPu, hPv]; rfl
    · right
      refine ⟨u, ?_, by rw [hmt]⟩
      rw [hmt, hPu, hPv]; rfl
  have hncard_le : ({e0 : Sym2 (Fin 16) | ∃ u v : Fin 16,
      e0 = s(u, v) ∧ P u = true ∧ P v = false ∧ (mkGraphRaw mate hm.invol hm.noFix).Adj u v} :
      Set (Sym2 (Fin 16))).ncard ≤ Fcross.card + Mcross.card := by
    have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_coe_finset] at h1
    have h2 : coverSet.card ≤
        (Fcross.image (fun x => s(x, (⟨nextF x.val, nextF_ltN x.isLt⟩ : Fin 16)))).card +
        (Mcross.image (fun x => s(x, mate x))).card :=
      Finset.card_union_le _ _
    have h3 := Finset.card_image_le (s := Fcross) (f := fun x => s(x, (⟨nextF x.val, nextF_ltN x.isLt⟩ : Fin 16)))
    have h4 := Finset.card_image_le (s := Mcross) (f := fun x => s(x, mate x))
    omega
  have hsum_eq : Fcross.card + Mcross.card = checkCutSum m mask := by
    have hFc : Fcross.card = ∑ x : Fin 16,
        (if (P x != P ⟨nextF x.val, nextF_ltN x.isLt⟩) = true then 1 else 0) :=
      Finset.card_filter _ _
    have hMc : Mcross.card = ∑ x : Fin 16,
        (if (P x && !(P (mate x))) = true then 1 else 0) :=
      Finset.card_filter _ _
    rw [hFc, hMc, ← Finset.sum_add_distrib]
    have hcongr : (∑ x : Fin 16,
        ((if (P x != P ⟨nextF x.val, nextF_ltN x.isLt⟩) = true then 1 else 0) +
         (if (P x && !(P (mate x))) = true then 1 else 0))) =
        ∑ x : Fin 16, checkCutAt m mask x.val := by
      refine Finset.sum_congr rfl fun x _ => ?_
      unfold checkCutAt
      dsimp only [P]
      rw [hall x]
    rw [hcongr]
    unfold checkCutSum
    exact sum_fin16_eq (checkCutAt m mask)
  omega

lemma checkCert_sound {mate : Fin 16 → Fin 16} (hm : ValidMate mate) :
    ∀ (t : Cert) (m : Vec18), Agrees mate m → checkCert m t = true → False
  | C, m, hag, hchk => by
    unfold checkCert at hchk
    simp only [Nat.blt_eq] at hchk
    have := crossCount_le_possible hag
    have := hm.cross5
    omega
  | M p1 p2, m, hag, hchk => by
    unfold checkCert at hchk
    rw [not_checkMatchPair hm hag p1 p2] at hchk
    cases hchk
  | CUT4 mask u0 u1 u2 u3, m, hag, hchk => by
    unfold checkCert at hchk
    rw [not_checkCut4 hm hag mask u0 u1 u2 u3] at hchk
    cases hchk
  | B u cs, m, hag, hchk => by
    unfold checkCert at hchk
    simp only [Bool.and_eq_true, Nat.blt_eq, beq_iff_eq] at hchk
    rcases hchk with ⟨⟨huN, hmuN⟩, hch⟩
    let uFin : Fin 16 := ⟨u, huN⟩
    let vFin : Fin 16 := mate uFin
    have hv_cand : isCand m u vFin.val = true := by
      unfold isCand
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq]
      refine ⟨⟨hm.forbidB_false uFin, ?_⟩, not_createsCross4 hm hag uFin⟩
      rcases hag.1 vFin with hN | heq
      · exact hN
      · exfalso
        have hsym := hag.2 vFin uFin (by rw [heq, hm.invol uFin])
        dsimp only [uFin] at hsym
        have := vFin.isLt
        omega
    have hv_mem : vFin.val ∈ validCands m u := by
      unfold validCands
      rw [List.mem_filter]
      refine ⟨?_, hv_cand⟩
      have hN := vFin.isLt
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega
    have hrec : ∀ (vs : List Nat) (ts : List Cert),
        (∀ c ∈ ts, ∀ m', Agrees mate m' → checkCert m' c = true → False) →
        checkCert.checkChildren m u vs ts = true →
        vFin.val ∈ vs → False := by
      intro vs
      induction vs with
      | nil => intro _ _ _ hmem; cases hmem
      | cons w ws ih =>
        intro ts hts hcc hmem
        cases ts with
        | nil => simp [checkCert.checkChildren] at hcc
        | cons c cs' =>
          simp only [checkCert.checkChildren, Bool.and_eq_true] at hcc
          rcases List.mem_cons.mp hmem with rfl | hmem'
          · exact hts c (List.mem_cons_self ..) (setPair m u vFin.val)
              (agrees_setPair_raw hm.invol hm.noFix hag uFin) hcc.1
          · exact ih cs' (fun c' hc' => hts c' (List.mem_cons_of_mem c hc')) hcc.2 hmem'
    exact hrec (validCands m u) cs (fun c _ => checkCert_sound hm c) hch hv_mem

def rotA (r : Fin 7) (x : Fin 16) : Fin 16 :=
  if h : x.val < 7 then ⟨(x.val + r.val) % 7, by omega⟩ else x

def rotB (s : Fin 9) (x : Fin 16) : Fin 16 :=
  if h : x.val < 7 then x else ⟨7 + ((x.val - 7) + s.val) % 9, by omega⟩

def flipB (x : Fin 16) : Fin 16 :=
  if h : x.val < 7 then x else ⟨7 + (9 - (x.val - 7)) % 9, by omega⟩

lemma rotA_props : ∀ r : Fin 7,
    (∀ x y : Fin 16, rotA r x = rotA r y → x = y) ∧
    (∀ x y : Fin 16, adjFB (rotA r x).val (rotA r y).val = adjFB x.val y.val) ∧
    (∀ x : Fin 16, (rotA r x).val < 7 ↔ x.val < 7) := by decide

lemma rotB_props : ∀ s : Fin 9,
    (∀ x y : Fin 16, rotB s x = rotB s y → x = y) ∧
    (∀ x y : Fin 16, adjFB (rotB s x).val (rotB s y).val = adjFB x.val y.val) ∧
    (∀ x : Fin 16, (rotB s x).val < 7 ↔ x.val < 7) := by decide

lemma flipB_props :
    (∀ x y : Fin 16, flipB x = flipB y → x = y) ∧
    (∀ x y : Fin 16, adjFB (flipB x).val (flipB y).val = adjFB x.val y.val) ∧
    (∀ x : Fin 16, (flipB x).val < 7 ↔ x.val < 7) := by decide

lemma validMate_conj {mate : Fin 16 → Fin 16} (hm : ValidMate mate)
    (σ : Fin 16 ≃ Fin 16)
    (hF : ∀ x y : Fin 16, adjFB (σ x).val (σ y).val = adjFB x.val y.val)
    (hA : ∀ x : Fin 16, (σ x).val < 7 ↔ x.val < 7) :
    ValidMate (fun x => σ (mate (σ.symm x))) := by
  have hFsymm : ∀ x y : Fin 16, adjFB (σ.symm x).val (σ.symm y).val = adjFB x.val y.val := by
    intro x y; simpa using (hF (σ.symm x) (σ.symm y)).symm
  have hAsymm : ∀ x : Fin 16, (σ.symm x).val < 7 ↔ x.val < 7 := by
    intro x; simpa using (hA (σ.symm x)).symm
  have hinv' : Function.Involutive (fun x => σ (mate (σ.symm x))) := fun x => by
    dsimp only; rw [Equiv.symm_apply_apply, hm.invol, Equiv.apply_symm_apply]
  have hnf' : ∀ x, σ (mate (σ.symm x)) ≠ x := fun x h => by
    have := congrArg σ.symm h; simp only [Equiv.symm_apply_apply] at this
    exact hm.noFix (σ.symm x) this
  refine ⟨hinv', hnf', ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    have := hF (σ.symm x) (mate (σ.symm x))
    rw [Equiv.apply_symm_apply] at this; rw [this, hm.noF]
  · intro x y hxy
    have h1 : adjFB (σ.symm x).val (σ.symm y).val = true := by rwa [hFsymm]
    have h2 := hm.noDist2 (σ.symm x) (σ.symm y) h1
    have h3 := hF (σ.symm y) (mate (σ.symm x))
    rw [Equiv.apply_symm_apply] at h3; rw [h3, h2]
  · have hcard : (Finset.univ.filter (fun x : Fin 16 => x.val < 7 ∧ 7 ≤ (σ (mate (σ.symm x))).val)).card =
        (Finset.univ.filter (fun x : Fin 16 => x.val < 7 ∧ 7 ≤ (mate x).val)).card := by
      refine Finset.card_bij (fun x _ => σ.symm x) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        refine ⟨(hAsymm x).mpr hx.1, ?_⟩
        by_contra hlt; have := (hA (mate (σ.symm x))).mpr (by omega); omega
      · intro x₁ _ x₂ _ h; exact σ.symm.injective h
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        refine ⟨σ y, ?_, σ.symm_apply_apply y⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
        refine ⟨(hA y).mpr hy.1, ?_⟩
        by_contra hlt; have := (hA (mate y)).mp (by omega); omega
    rw [hcard]; exact hm.cross5
  · intro P u0 u1 u2 u3 hPA h01 h02 h03 h12 h13 h23 hPu0 hPu1 hPu2 hPu3 ha01 ha12 ha23 ha30
    let Q : Fin 16 → Bool := fun x => P (σ x)
    have hQA : ∀ x : Fin 16, x.val < 7 → Q x = true := fun x hx => hPA (σ x) ((hA x).mpr hx)
    have hadj_pull : ∀ a b : Fin 16,
        (mkGraphRaw (fun x => σ (mate (σ.symm x))) hinv' hnf').Adj a b →
        (mkGraphRaw mate hm.invol hm.noFix).Adj (σ.symm a) (σ.symm b) := by
      intro a b hab
      rcases hab with hfb | hmt
      · exact Or.inl (by rw [hFsymm a b]; exact hfb)
      · exact Or.inr (by have := congrArg σ.symm hmt; simpa using this)
    have hQcut := hm.noCutA Q (σ.symm u0) (σ.symm u1) (σ.symm u2) (σ.symm u3) hQA
      (fun h => h01 (σ.symm.injective h)) (fun h => h02 (σ.symm.injective h))
      (fun h => h03 (σ.symm.injective h)) (fun h => h12 (σ.symm.injective h))
      (fun h => h13 (σ.symm.injective h)) (fun h => h23 (σ.symm.injective h))
      (by dsimp only [Q]; simpa using hPu0) (by dsimp only [Q]; simpa using hPu1)
      (by dsimp only [Q]; simpa using hPu2) (by dsimp only [Q]; simpa using hPu3)
      (hadj_pull u0 u1 ha01) (hadj_pull u1 u2 ha12)
      (hadj_pull u2 u3 ha23) (hadj_pull u3 u0 ha30)
    let fSym : Sym2 (Fin 16) → Sym2 (Fin 16) := Sym2.map σ
    have himg : fSym '' ({e0 : Sym2 (Fin 16) | ∃ u v : Fin 16,
        e0 = s(u, v) ∧ Q u = true ∧ Q v = false ∧ (mkGraphRaw mate hm.invol hm.noFix).Adj u v} :
        Set (Sym2 (Fin 16))) =
        ({e0 : Sym2 (Fin 16) | ∃ u v : Fin 16,
        e0 = s(u, v) ∧ P u = true ∧ P v = false ∧
        (mkGraphRaw (fun x => σ (mate (σ.symm x))) hinv' hnf').Adj u v} :
        Set (Sym2 (Fin 16))) := by
      ext e0
      simp only [Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨e1, ⟨u, v, rfl, hQu, hQv, hadj⟩, rfl⟩
        refine ⟨σ u, σ v, rfl, hQu, hQv, ?_⟩
        rcases hadj with hfb | hmt
        · exact Or.inl (by rw [hF u v]; exact hfb)
        · exact Or.inr (by simp [hmt])
      · rintro ⟨u, v, rfl, hPu, hPv, hadj⟩
        refine ⟨s(σ.symm u, σ.symm v), ⟨σ.symm u, σ.symm v, rfl, ?_, ?_, hadj_pull u v hadj⟩, by simp [fSym]⟩
        · dsimp only [Q]; simpa using hPu
        · dsimp only [Q]; simpa using hPv
    rw [← himg, Set.ncard_image_of_injective _ (Sym2.map.injective σ.injective)]
    exact hQcut
  · classical
    rintro ⟨S, T, hS, hT, hST, hSe, hTe⟩
    apply hm.noCover
    let fSym : Sym2 (Fin 16) → Sym2 (Fin 16) := Sym2.map σ.symm
    have hadj_iff : ∀ u v : Fin 16,
        (adjFB u.val v.val = true ∨ mate u = v) ↔
        (adjFB (σ u).val (σ v).val = true ∨ σ (mate (σ.symm (σ u))) = σ v) := by
      intro u v; rw [hF u v, Equiv.symm_apply_apply]
      constructor
      · rintro (h | h); exact Or.inl h; exact Or.inr (congrArg σ h)
      · rintro (h | h); exact Or.inl h; exact Or.inr (σ.injective h)
    have hmem_edge : ∀ e : Sym2 (Fin 16),
        fSym e ∈ (mkGraphRaw mate hm.invol hm.noFix).edgeFinset ↔
          e ∈ (mkGraphRaw (fun x => σ (mate (σ.symm x))) hinv' hnf').edgeFinset := by
      intro e
      induction e using Sym2.ind with
      | _ u v =>
        simp only [fSym, Sym2.map_mk, SimpleGraph.mem_edgeFinset]
        change (adjFB (σ.symm u).val (σ.symm v).val = true ∨ mate (σ.symm u) = σ.symm v) ↔
          (adjFB u.val v.val = true ∨ σ (mate (σ.symm u)) = v)
        have := hadj_iff (σ.symm u) (σ.symm v); simpa using this
    have hcard_filt : ∀ (U : Finset (Sym2 (Fin 16))) (v : Fin 16),
        ((U.image fSym).filter (v ∈ ·)).card = (U.filter (σ v ∈ ·)).card := by
      intro U v
      refine Finset.card_bij (fun e _ => Sym2.map σ e) ?_ ?_ ?_
      · intro e he
        simp only [Finset.mem_filter, Finset.mem_image] at he ⊢
        rcases he with ⟨⟨e', he', rfl⟩, hv⟩
        have hcomp : Sym2.map σ (fSym e') = e' := by
          induction e' using Sym2.ind with | _ u w => simp [fSym]
        rw [hcomp]; refine ⟨he', ?_⟩
        induction e' using Sym2.ind with
        | _ u w =>
          simp only [fSym, Sym2.map_mk, Sym2.mem_iff] at hv ⊢
          rcases hv with rfl | rfl
          · exact Or.inl (by simp)
          · exact Or.inr (by simp)
      · intro e₁ _ e₂ _ h; exact Sym2.map.injective σ.injective h
      · intro e he
        simp only [Finset.mem_filter] at he
        refine ⟨fSym e, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_image]
          refine ⟨⟨e, he.1, rfl⟩, ?_⟩
          induction e using Sym2.ind with
          | _ u w =>
            simp only [fSym, Sym2.map_mk, Sym2.mem_iff] at he ⊢
            rcases he.2 with h | h
            · exact Or.inl (by rw [← h]; simp)
            · exact Or.inr (by rw [← h]; simp)
        · induction e using Sym2.ind with | _ u w => simp [fSym]
    refine ⟨S.image fSym, T.image fSym, ?_, ?_, ?_, ?_, ?_⟩
    · intro e he; rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩; exact (hmem_edge e').mpr (hS he')
    · intro e he; rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩; exact (hmem_edge e').mpr (hT he')
    · ext e; simp only [Finset.mem_union, Finset.mem_image]
      constructor
      · rintro (⟨e', he', rfl⟩ | ⟨e', he', rfl⟩)
        · exact (hmem_edge e').mpr (hS he')
        · exact (hmem_edge e').mpr (hT he')
      · intro he
        let e' := Sym2.map σ e
        have hfe' : fSym e' = e := by induction e using Sym2.ind with | _ u w => simp [e', fSym]
        have he'G : e' ∈ S ∪ T := by rw [hST]; rw [← hfe'] at he; exact (hmem_edge e').mp he
        rcases Finset.mem_union.mp he'G with h1 | h2
        · exact Or.inl ⟨e', h1, hfe'⟩
        · exact Or.inr ⟨e', h2, hfe'⟩
    · intro v; rw [hcard_filt S v]; exact hSe (σ v)
    · intro v; rw [hcard_filt T v]; exact hTe (σ v)

lemma exists_adj_of_card_ge5 (P : Fin 7 → Bool)
    (h : 5 ≤ (Finset.univ.filter (fun x : Fin 7 => P x = true)).card) :
    ∃ x : Fin 7, P x = true ∧ P ⟨(x.val + 1) % 7, Nat.mod_lt _ (by omega)⟩ = true := by
  by_contra hall
  push Not at hall
  let c : Fin 7 → Nat := fun x => if P x = true then 1 else 0
  have hsum : (Finset.univ.filter (fun x : Fin 7 => P x = true)).card =
      c 0 + c 1 + c 2 + c 3 + c 4 + c 5 + c 6 := by
    rw [Finset.card_filter]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    change c 0 + (c 1 + (c 2 + (c 3 + (c 4 + (c 5 + c 6))))) = _
    omega
  have hpair : ∀ x : Fin 7, c x + c ⟨(x.val + 1) % 7, Nat.mod_lt _ (by omega)⟩ ≤ 1 := by
    intro x
    have hx := hall x
    dsimp only [c]
    split_ifs with h1 h2
    · exact absurd h2 (hx h1)
    · omega
    · omega
    · omega
  have p0 := hpair 0
  have p1 := hpair 1
  have p2 := hpair 2
  have p3 := hpair 3
  have p4 := hpair 4
  have p5 := hpair 5
  have p6 := hpair 6
  change c 0 + c 1 ≤ 1 at p0
  change c 1 + c 2 ≤ 1 at p1
  change c 2 + c 3 ≤ 1 at p2
  change c 3 + c 4 ≤ 1 at p3
  change c 4 + c 5 ≤ 1 at p4
  change c 5 + c 6 ≤ 1 at p5
  change c 6 + c 0 ≤ 1 at p6
  omega

lemma validMate_false {mate : Fin 16 → Fin 16} (hm : ValidMate mate) : False := by
  let P : Fin 7 → Bool := fun x => decide (7 ≤ (mate ⟨x.val, by omega⟩).val)
  have hP5 : 5 ≤ (Finset.univ.filter (fun x : Fin 7 => P x = true)).card := by
    have hcard : (Finset.univ.filter (fun x : Fin 7 => P x = true)).card =
        (Finset.univ.filter (fun x : Fin 16 => x.val < 7 ∧ 7 ≤ (mate x).val)).card := by
      refine Finset.card_bij (fun x _ => (⟨x.val, by omega⟩ : Fin 16)) ?_ ?_ ?_
      · intro x hx
        simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hx ⊢
        exact ⟨x.isLt, hx⟩
      · intro x₁ _ x₂ _ h; exact Fin.ext (congrArg (fun z : Fin 16 => z.val) h)
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        refine ⟨⟨y.val, hy.1⟩, ?_, rfl⟩
        simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
        exact hy.2
    rw [hcard]; exact hm.cross5
  obtain ⟨x0, hx0_1, hx0_2⟩ := exists_adj_of_card_ge5 P hP5
  simp only [P, decide_eq_true_eq] at hx0_1 hx0_2
  let x0_N : Fin 16 := ⟨x0.val, by omega⟩
  let x1_N : Fin 16 := ⟨(x0.val + 1) % 7, by omega⟩
  have hx0_ge : 7 ≤ (mate x0_N).val := hx0_1
  have hx1_ge : 7 ≤ (mate x1_N).val := hx0_2
  let r : Fin 7 := ⟨(7 - x0.val) % 7, Nat.mod_lt _ (by omega)⟩
  let s : Fin 9 := ⟨(9 - ((mate x0_N).val - 7)) % 9, Nat.mod_lt _ (by omega)⟩
  let σA : Fin 16 ≃ Fin 16 := Equiv.ofBijective (rotA r) (Finite.injective_iff_bijective.mp (rotA_props r).1)
  let σB : Fin 16 ≃ Fin 16 := Equiv.ofBijective (rotB s) (Finite.injective_iff_bijective.mp (rotB_props s).1)
  let mA := fun x => σA (mate (σA.symm x))
  have hmA : ValidMate mA := validMate_conj hm σA (rotA_props r).2.1 (rotA_props r).2.2
  let m1 := fun x => σB (mA (σB.symm x))
  have hm1 : ValidMate m1 := validMate_conj hmA σB (rotB_props s).2.1 (rotB_props s).2.2
  have hm1_0 : m1 0 = 7 := by
    have hσA_x0 : σA x0_N = 0 := by
      apply Fin.ext; change (rotA r x0_N).val = 0
      unfold rotA; rw [dif_pos (show x0_N.val < 7 from x0.isLt)]
      dsimp only [r, x0_N]; omega
    have hσB_0 : σB 0 = 0 := by
      apply Fin.ext; change (rotB s 0).val = 0; unfold rotB; simp
    have hσA_mx0 : σA (mate x0_N) = mate x0_N := by
      apply Fin.ext; change (rotA r (mate x0_N)).val = (mate x0_N).val
      unfold rotA; rw [dif_neg (by omega)]
    have hσB_mx0 : σB (mate x0_N) = 7 := by
      apply Fin.ext; change (rotB s (mate x0_N)).val = 7
      unfold rotB; rw [dif_neg (by omega)]
      dsimp only [s]; omega
    have h1 : σB.symm 0 = 0 := σB.symm_apply_eq.mpr hσB_0.symm
    have h2 : σA.symm 0 = x0_N := σA.symm_apply_eq.mpr hσA_x0.symm
    dsimp only [m1, mA]
    rw [h1, h2, hσA_mx0, hσB_mx0]
  have hm1_1_ge : 7 ≤ (m1 1).val := by
    have hσA_x1 : σA x1_N = 1 := by
      apply Fin.ext; change (rotA r x1_N).val = 1
      unfold rotA; rw [dif_pos (by dsimp only [x1_N]; omega)]
      dsimp only [r, x1_N]; omega
    have hσB_1 : σB 1 = 1 := by
      apply Fin.ext; change (rotB s 1).val = 1; unfold rotB; simp
    have hσA_mx1 : σA (mate x1_N) = mate x1_N := by
      apply Fin.ext; change (rotA r (mate x1_N)).val = (mate x1_N).val
      unfold rotA; rw [dif_neg (by omega)]
    have h1 : σB.symm 1 = 1 := σB.symm_apply_eq.mpr hσB_1.symm
    have h2 : σA.symm 1 = x1_N := σA.symm_apply_eq.mpr hσA_x1.symm
    dsimp only [m1, mA]
    rw [h1, h2, hσA_mx1]
    change 7 ≤ (rotB s (mate x1_N)).val
    unfold rotB; rw [dif_neg (by omega)]
    dsimp only; omega
  let σfB : Fin 16 ≃ Fin 16 := Equiv.ofBijective flipB (Finite.injective_iff_bijective.mp flipB_props.1)
  let m2 := fun x => σfB (m1 (σfB.symm x))
  have hm2 : ValidMate m2 := validMate_conj hm1 σfB flipB_props.2.1 flipB_props.2.2
  have hfalse_of_norm : ∀ (mn : Fin 16 → Fin 16) (hmn : ValidMate mn),
      mn 0 = 7 → 7 ≤ (mn 1).val → (mn 1).val ≤ 11 → False := by
    intro mn hmn hmn0 hge hle
    have hneA : (mn 1).val ≠ 7 := by
      intro hA0
      have h1A : mn 1 = 7 := Fin.ext hA0
      have h01 : (0 : Fin 16) = 1 := hmn.invol.injective (by rw [hmn0, h1A])
      exact (by decide : (0 : Fin 16) ≠ 1) h01
    have hneA1 : (mn 1).val ≠ 8 := by
      intro hA1
      have h0' : (⟨(0 : Fin 7).val, by omega⟩ : Fin 16) = 0 := rfl
      have h1' : (⟨nextF (0 : Fin 7).val, nextF_ltN (by omega)⟩ : Fin 16) = 1 := rfl
      exact cross4_contradiction hmn 0
        (by rw [h0', hmn0]; decide)
        (by rw [h1']; omega)
        (Or.inr (by rw [h0', h1', hmn0, hA1]; decide))
    have hag1 := agrees_setPair_raw hmn.invol hmn.noFix (agrees_m0 hmn hmn0) 1
    have hcases : (mn 1).val = 9 ∨ (mn 1).val = 10 ∨ (mn 1).val = 11 := by omega
    rcases hcases with hv9 | hv10 | hv11
    · rw [hv9] at hag1
      exact checkCert_sound hmn cert9 (setPair m0 1 9) hag1 cert_valid_9
    · rw [hv10] at hag1
      exact checkCert_sound hmn cert10 (setPair m0 1 10) hag1 cert_valid_10
    · rw [hv11] at hag1
      exact checkCert_sound hmn cert11 (setPair m0 1 11) hag1 cert_valid_11
  by_cases hle : (m1 1).val ≤ 11
  · exact hfalse_of_norm m1 hm1 hm1_0 hm1_1_ge hle
  · have hm2_0 : m2 0 = 7 := by
      have h0 : σfB 0 = 0 := by decide
      have hA0 : σfB 7 = 7 := by decide
      have h0s : σfB.symm 0 = 0 := σfB.symm_apply_eq.mpr h0.symm
      dsimp only [m2]; rw [h0s, hm1_0, hA0]
    have hm2_range : 7 ≤ (m2 1).val ∧ (m2 1).val ≤ 11 := by
      have h1 : σfB 1 = 1 := by decide
      have h1s : σfB.symm 1 = 1 := σfB.symm_apply_eq.mpr h1.symm
      dsimp only [m2]; rw [h1s]
      change 7 ≤ (flipB (m1 1)).val ∧ (flipB (m1 1)).val ≤ 11
      unfold flipB; rw [dif_neg (by omega)]
      dsimp only
      have hN := (m1 1).isLt
      omega
    exact hfalse_of_norm m2 hm2 hm2_0 hm2_range.1 hm2_range.2

theorem refute {V : Type} [Fintype V] [DecidableEq V]
    (G F : SimpleGraph V) [DecidableRel G.Adj]
    (mate : V → V) {a1 a2 : V} (c1 : F.Walk a1 a1) (c2 : F.Walk a2 a2)
    (hc1 : c1.IsCycle) (hc2 : c2.IsCycle) (hl1 : c1.length = 7) (hl2 : c2.length = 9)
    (hdisj : Disjoint c1.toSubgraph.verts c2.toSubgraph.verts)
    (hcover : ∀ v : V, v ∈ c1.toSubgraph.verts ∨ v ∈ c2.toSubgraph.verts)
    (hF : ∀ v, (F.neighborSet v).ncard = 2)
    (hm : Function.Involutive mate) (hn : ∀ v, mate v ≠ v)
    (hsep : ∀ v, ¬ F.Adj v (mate v)) (ha : ∀ u v, G.Adj u v ↔ F.Adj u v ∨ mate u = v)
    (htri : G.CliqueFree 3)
    (hcut : ∀ L : Set V,
      (∃ a, ∃ p : G.Walk a a, p.IsCycle ∧ p.toSubgraph.verts ⊆ L) →
      (∃ a, ∃ p : G.Walk a a, p.IsCycle ∧ p.toSubgraph.verts ⊆ Lᶜ) →
      4 ≤ ({f : Sym2 V | ∃ a b, f = s(a, b) ∧ a ∈ L ∧ b ∉ L ∧ G.Adj a b} : Set (Sym2 V)).ncard)
    (hNp : ¬ ∃ S T : Finset (Sym2 V), S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧
      S ∪ T = G.edgeFinset ∧ (∀ v, Even (S.filter (v ∈ ·)).card) ∧ (∀ v, Even (T.filter (v ∈ ·)).card)) :
    False := by
  classical
  let eFun : Fin 16 → V := fun x =>
    if x.val < 7 then c1.getVert x.val else c2.getVert (x.val - 7)
  have heFun_mem1 : ∀ x : Fin 16, x.val < 7 → eFun x ∈ c1.toSubgraph.verts := by
    intro x hx
    dsimp only [eFun]; rw [if_pos hx]
    exact (mem_cycle_verts_iff hc1 _).mpr ⟨x.val, by omega, rfl⟩
  have heFun_mem2 : ∀ x : Fin 16, ¬ (x.val < 7) → eFun x ∈ c2.toSubgraph.verts := by
    intro x hx
    dsimp only [eFun]; rw [if_neg hx]
    exact (mem_cycle_verts_iff hc2 _).mpr ⟨x.val - 7, by omega, rfl⟩
  have heInj : Function.Injective eFun := by
    intro x y hxy
    by_cases hx : x.val < 7 <;> by_cases hy : y.val < 7
    · dsimp only [eFun] at hxy; rw [if_pos hx, if_pos hy] at hxy
      exact Fin.ext (cycle_getVert_inj hc1 (by omega) (by omega) hxy)
    · exfalso; have h1 := heFun_mem1 x hx; have h2 := heFun_mem2 y hy
      rw [hxy] at h1; exact Set.disjoint_left.mp hdisj h1 h2
    · exfalso; have h1 := heFun_mem1 y hy; have h2 := heFun_mem2 x hx
      rw [← hxy] at h1; exact Set.disjoint_left.mp hdisj h1 h2
    · dsimp only [eFun] at hxy; rw [if_neg hx, if_neg hy] at hxy
      have hsub := cycle_getVert_inj hc2 (by omega) (by omega) hxy
      exact Fin.ext (by omega)
  have heSurj : Function.Surjective eFun := by
    intro v
    rcases hcover v with hv1 | hv2
    · obtain ⟨i, hi, rfl⟩ := (mem_cycle_verts_iff hc1 v).mp hv1
      refine ⟨⟨i, by omega⟩, ?_⟩; dsimp only [eFun]; rw [if_pos (by omega)]
    · obtain ⟨j, hj, rfl⟩ := (mem_cycle_verts_iff hc2 v).mp hv2
      refine ⟨⟨7 + j, by omega⟩, ?_⟩; dsimp only [eFun]; rw [if_neg (by omega)]; simp
  let e : Fin 16 ≃ V := Equiv.ofBijective eFun ⟨heInj, heSurj⟩
  have hF_fwd : ∀ x : Fin 16, F.Adj (e x) (e ⟨nextF x.val, nextF_ltN x.isLt⟩) := by
    intro x
    change F.Adj (eFun x) (eFun ⟨nextF x.val, nextF_ltN x.isLt⟩)
    by_cases hx : x.val < 7
    · have hnx : nextF x.val < 7 := by simp only [nextF, Nat.blt_eq, beq_iff_eq]; split_ifs <;> omega
      dsimp only [eFun]; rw [if_pos hx, if_pos hnx]
      have hmod : nextF x.val = (x.val + 1) % c1.length := by
        rw [hl1]; simp only [nextF, Nat.blt_eq, beq_iff_eq]; split_ifs <;> omega
      rw [hmod]; exact cycle_adj_succ (by omega)
    · have hnx : ¬ (nextF x.val < 7) := by simp only [nextF, Nat.blt_eq, beq_iff_eq]; split_ifs <;> omega
      dsimp only [eFun]; rw [if_neg hx, if_neg hnx]
      have hmod : nextF x.val - 7 = ((x.val - 7) + 1) % c2.length := by
        rw [hl2]; simp only [nextF, Nat.blt_eq, beq_iff_eq]; split_ifs <;> omega
      rw [hmod]; exact cycle_adj_succ (by omega)
  have hF_bwd : ∀ x : Fin 16, F.Adj (e x) (e ⟨prevF x.val, prevF_ltN x.isLt⟩) := by
    intro x
    have hpn : nextF (prevF x.val) = x.val := nextF_prevF x
    have h := hF_fwd ⟨prevF x.val, prevF_ltN x.isLt⟩
    have heq : (⟨nextF (prevF x.val), nextF_ltN (prevF_ltN x.isLt)⟩ : Fin 16) = x := Fin.ext hpn
    rw [heq] at h; exact h.symm
  have hF_iff : ∀ x y : Fin 16, F.Adj (e x) (e y) ↔ adjFB x.val y.val = true := by
    intro x y
    let p : Fin 16 := ⟨prevF x.val, prevF_ltN x.isLt⟩
    let q : Fin 16 := ⟨nextF x.val, nextF_ltN x.isLt⟩
    have hpq : e p ≠ e q := fun h => prevF_ne_nextF x (congrArg Fin.val (e.injective h))
    have hpair_sub : ({e p, e q} : Set V) ⊆ F.neighborSet (e x) := by
      intro w hw
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl
      · exact hF_bwd x
      · exact hF_fwd x
    have hpair_ncard : ({e p, e q} : Set V).ncard = 2 := Set.ncard_pair hpq
    have hnbr_eq : ({e p, e q} : Set V) = F.neighborSet (e x) :=
      Set.eq_of_subset_of_ncard_le hpair_sub (by rw [hpair_ncard, hF (e x)]) (Set.toFinite _)
    constructor
    · intro hadj
      have hmem : e y ∈ ({e p, e q} : Set V) := hnbr_eq.symm ▸ hadj
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      rcases hmem with h1 | h2
      · have hy : y = p := e.injective h1; rw [hy]; exact prevF_adjFB x
      · have hy : y = q := e.injective h2; rw [hy]; exact nextF_adjFB x
    · intro hadj
      unfold adjFB at hadj
      simp only [Bool.or_eq_true, beq_iff_eq] at hadj
      rcases hadj with h1 | h2
      · have hy : y = p := Fin.ext h1; rw [hy]; exact hF_bwd x
      · have hy : y = q := Fin.ext h2; rw [hy]; exact hF_fwd x
  let m : Fin 16 → Fin 16 := fun x => e.symm (mate (e x))
  have hm_invol : Function.Involutive m := fun x => by
    dsimp only [m]; rw [Equiv.apply_symm_apply, hm, Equiv.symm_apply_apply]
  have hm_noFix : ∀ x, m x ≠ x := fun x h => by
    have := congrArg e h; simp only [m, Equiv.apply_symm_apply] at this; exact hn (e x) this
  have hm_noF : ∀ x, adjFB x.val (m x).val = false := by
    intro x; by_contra h
    have ht : adjFB x.val (m x).val = true := Bool.eq_true_of_not_eq_false h
    have hf := (hF_iff x (m x)).mpr ht
    simp only [m, Equiv.apply_symm_apply] at hf; exact hsep (e x) hf
  have hm_noDist2 : ∀ x y : Fin 16, adjFB x.val y.val = true → adjFB y.val (m x).val = false := by
    intro x y hxy; by_contra h
    have hyz : adjFB y.val (m x).val = true := Bool.eq_true_of_not_eq_false h
    have hGxy : G.Adj (e x) (e y) := (ha _ _).mpr (Or.inl ((hF_iff x y).mpr hxy))
    have hGyz : G.Adj (e y) (e (m x)) := (ha _ _).mpr (Or.inl ((hF_iff y (m x)).mpr hyz))
    have hGxz : G.Adj (e x) (e (m x)) := (ha _ _).mpr (Or.inr (by simp [m]))
    have hne_xy : e x ≠ e y := hGxy.ne
    have hne_yz : e y ≠ e (m x) := hGyz.ne
    have hne_xz : e x ≠ e (m x) := hGxz.ne
    apply htri ({e x, e y, e (m x)} : Finset V)
    refine ⟨?_, ?_⟩
    · intro u hu v hv huv
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
      · exact absurd rfl huv
      · exact hGxy
      · exact hGxz
      · exact hGxy.symm
      · exact absurd rfl huv
      · exact hGyz
      · exact hGxz.symm
      · exact hGyz.symm
      · exact absurd rfl huv
    · rw [Finset.card_insert_of_notMem (by simp [hne_xy, hne_xz]), Finset.card_pair hne_yz]
  have hFtoG : F ≤ G := fun u v h => (ha u v).mpr (Or.inl h)
  have hm_cross5 : 5 ≤ (Finset.univ.filter (fun x : Fin 16 => x.val < 7 ∧ 7 ≤ (m x).val)).card := by
    let L : Set V := c1.toSubgraph.verts
    have hPL : ∃ u0, ∃ p : G.Walk u0 u0, p.IsCycle ∧ p.toSubgraph.verts ⊆ L := by
      refine ⟨a1, c1.mapLe hFtoG, hc1.mapLe hFtoG, ?_⟩
      intro v hv
      rw [SimpleGraph.Walk.mem_verts_toSubgraph, SimpleGraph.Walk.mapLe,
        SimpleGraph.Walk.support_map] at hv
      rcases List.mem_map.mp hv with ⟨w, hw, rfl⟩
      exact (SimpleGraph.Walk.mem_verts_toSubgraph c1).mpr hw
    have hPLc : ∃ u0, ∃ p : G.Walk u0 u0, p.IsCycle ∧ p.toSubgraph.verts ⊆ Lᶜ := by
      refine ⟨a2, c2.mapLe hFtoG, hc2.mapLe hFtoG, ?_⟩
      intro v hv
      rw [SimpleGraph.Walk.mem_verts_toSubgraph, SimpleGraph.Walk.mapLe,
        SimpleGraph.Walk.support_map] at hv
      rcases List.mem_map.mp hv with ⟨w, hw, rfl⟩
      exact Set.disjoint_right.mp hdisj ((SimpleGraph.Walk.mem_verts_toSubgraph c2).mpr hw)
    have hcut4 := hcut L hPL hPLc
    let crossSet : Finset (Fin 16) := Finset.univ.filter (fun x : Fin 16 => x.val < 7 ∧ 7 ≤ (m x).val)
    have hcut_eq : ({e0 : Sym2 V | ∃ u v, e0 = s(u, v) ∧ u ∈ L ∧ v ∉ L ∧ G.Adj u v} : Set (Sym2 V)) =
        ((crossSet.image (fun x => s(e x, e (m x))) : Finset (Sym2 V)) : Set (Sym2 V)) := by
      ext e0
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_image, crossSet,
        Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨u, v, rfl, haL, hbL, hab⟩
        let x := e.symm u; let y := e.symm v
        have hxA : x.val < 7 := by
          by_contra h
          have h2 := heFun_mem2 x h; have h1 : eFun x = u := e.apply_symm_apply u
          rw [h1] at h2; exact Set.disjoint_left.mp hdisj haL h2
        have hyA : 7 ≤ y.val := by
          by_contra h
          have h1 := heFun_mem1 y (by omega); have h2 : eFun y = v := e.apply_symm_apply v
          rw [h2] at h1; exact hbL h1
        have hnotF : ¬ F.Adj u v := by
          intro hf
          have hfb : adjFB x.val y.val = true := by
            have := (hF_iff x y).mp; simp only [x, y, Equiv.apply_symm_apply] at this; exact this hf
          have hno : ∀ u0 v0 : Fin 16, u0.val < 7 → 7 ≤ v0.val → adjFB u0.val v0.val = false := by decide
          rw [hno x y hxA hyA] at hfb; cases hfb
        have hmate : mate u = v := by
          rcases (ha u v).mp hab with hf | hmt
          · exact absurd hf hnotF
          · exact hmt
        have hmx : m x = y := by dsimp only [m, x, y]; rw [Equiv.apply_symm_apply, hmate]
        refine ⟨x, ⟨hxA, by rw [hmx]; exact hyA⟩, ?_⟩
        simp [x, y, hmx]
      · rintro ⟨x, ⟨hxA, hmxA⟩, rfl⟩
        refine ⟨e x, e (m x), rfl, heFun_mem1 x hxA, ?_, (ha _ _).mpr (Or.inr (by simp [m]))⟩
        intro hmem; exact Set.disjoint_left.mp hdisj hmem (heFun_mem2 (m x) (by omega))
    have h4le : 4 ≤ crossSet.card := by
      rw [hcut_eq, Set.ncard_coe_finset] at hcut4
      exact le_trans hcut4 Finset.card_image_le
    let AA := Finset.univ.filter (fun x : Fin 16 => x.val < 7)
    let intA := Finset.univ.filter (fun x : Fin 16 => x.val < 7 ∧ (m x).val < 7)
    have hAA_card : AA.card = 7 := by decide
    have hpart : intA.card + crossSet.card = AA.card := by
      have hdisjA : Disjoint intA crossSet :=
        Finset.disjoint_left.mpr fun x h1 h2 => by
          simp only [intA, crossSet, Finset.mem_filter] at h1 h2; omega
      have hunion : intA ∪ crossSet = AA := by
        ext x
        simp only [intA, crossSet, AA, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      rw [← Finset.card_union_of_disjoint hdisjA, hunion]
    have hint_even : Even intA.card := by
      refine even_card_of_invol_filter intA m hm_invol hm_noFix ?_
      intro x hx
      simp only [intA, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact ⟨hx.2, by rw [hm_invol x]; exact hx.1⟩
    rcases hint_even with ⟨r, hr⟩
    change 5 ≤ crossSet.card
    omega
  have hm_noCutA : ∀ (P : Fin 16 → Bool) (u0 u1 u2 u3 : Fin 16),
      (∀ x : Fin 16, x.val < 7 → P x = true) →
      u0 ≠ u1 → u0 ≠ u2 → u0 ≠ u3 → u1 ≠ u2 → u1 ≠ u3 → u2 ≠ u3 →
      P u0 = false → P u1 = false → P u2 = false → P u3 = false →
      (mkGraphRaw m hm_invol hm_noFix).Adj u0 u1 →
      (mkGraphRaw m hm_invol hm_noFix).Adj u1 u2 →
      (mkGraphRaw m hm_invol hm_noFix).Adj u2 u3 →
      (mkGraphRaw m hm_invol hm_noFix).Adj u3 u0 →
      4 ≤ ({e0 : Sym2 (Fin 16) | ∃ u v : Fin 16,
        e0 = s(u, v) ∧ P u = true ∧ P v = false ∧ (mkGraphRaw m hm_invol hm_noFix).Adj u v} :
        Set (Sym2 (Fin 16))).ncard := by
    intro P u0 u1 u2 u3 hPA h01 h02 h03 h12 h13 h23 hPu0 hPu1 hPu2 hPu3 ha01 ha12 ha23 ha30
    let L : Set V := {w : V | P (e.symm w) = true}
    have hadj_G : ∀ x y : Fin 16, (mkGraphRaw m hm_invol hm_noFix).Adj x y → G.Adj (e x) (e y) := by
      intro x y hxy
      rw [ha (e x) (e y), hF_iff x y]
      rcases hxy with hfb | hmt
      · exact Or.inl hfb
      · exact Or.inr (by have := congrArg e hmt; simpa [m] using this)
    have hPL : ∃ a, ∃ p : G.Walk a a, p.IsCycle ∧ p.toSubgraph.verts ⊆ L := by
      refine ⟨a1, c1.mapLe hFtoG, hc1.mapLe hFtoG, ?_⟩
      intro v hv
      rw [SimpleGraph.Walk.mem_verts_toSubgraph, SimpleGraph.Walk.mapLe,
        SimpleGraph.Walk.support_map] at hv
      rcases List.mem_map.mp hv with ⟨w, hw, rfl⟩
      have hw1 : w ∈ c1.toSubgraph.verts := (SimpleGraph.Walk.mem_verts_toSubgraph c1).mpr hw
      have hxA : (e.symm w).val < 7 := by
        by_contra h
        have h2 := heFun_mem2 (e.symm w) h; have heq : eFun (e.symm w) = w := e.apply_symm_apply w
        rw [heq] at h2; exact Set.disjoint_left.mp hdisj hw1 h2
      exact hPA (e.symm w) hxA
    have hPLc : ∃ a, ∃ p : G.Walk a a, p.IsCycle ∧ p.toSubgraph.verts ⊆ Lᶜ := by
      have he01 : G.Adj (e u0) (e u1) := hadj_G u0 u1 ha01
      have he12 : G.Adj (e u1) (e u2) := hadj_G u1 u2 ha12
      have he23 : G.Adj (e u2) (e u3) := hadj_G u2 u3 ha23
      have he30 : G.Adj (e u3) (e u0) := hadj_G u3 u0 ha30
      let q : G.Walk (e u1) (e u0) :=
        SimpleGraph.Walk.cons he12 (SimpleGraph.Walk.cons he23 (SimpleGraph.Walk.cons he30 SimpleGraph.Walk.nil))
      have hne01 : e u0 ≠ e u1 := e.injective.ne h01
      have hne02 : e u0 ≠ e u2 := e.injective.ne h02
      have hne03 : e u0 ≠ e u3 := e.injective.ne h03
      have hne12 : e u1 ≠ e u2 := e.injective.ne h12
      have hne13 : e u1 ≠ e u3 := e.injective.ne h13
      have hne23 : e u2 ≠ e u3 := e.injective.ne h23
      have hq_path : q.IsPath := by
        rw [SimpleGraph.Walk.isPath_def]
        simp [q, hne01.symm, hne02.symm, hne03.symm, hne12, hne13, hne23]
      have hq_not_edge : s(e u0, e u1) ∉ q.edges := by
        simp only [q, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_cons,
          List.not_mem_nil, or_false, Sym2.eq_iff]
        tauto
      refine ⟨e u0, SimpleGraph.Walk.cons he01 q,
        (SimpleGraph.Walk.cons_isCycle_iff q he01).mpr ⟨hq_path, hq_not_edge⟩, ?_⟩
      intro v hv
      simp only [SimpleGraph.Walk.mem_verts_toSubgraph, q, SimpleGraph.Walk.support_cons,
        SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hv
      intro hmem
      change P (e.symm v) = true at hmem
      rcases hv with rfl | rfl | rfl | rfl | rfl
      · simp [hPu0] at hmem
      · simp [hPu1] at hmem
      · simp [hPu2] at hmem
      · simp [hPu3] at hmem
      · simp [hPu0] at hmem
    have hcut4 := hcut L hPL hPLc
    let fSym : Sym2 (Fin 16) → Sym2 V := Sym2.map e
    have himg : fSym '' ({e0 : Sym2 (Fin 16) | ∃ u v : Fin 16,
        e0 = s(u, v) ∧ P u = true ∧ P v = false ∧ (mkGraphRaw m hm_invol hm_noFix).Adj u v} :
        Set (Sym2 (Fin 16))) =
        ({e0 : Sym2 V | ∃ u v : V, e0 = s(u, v) ∧ u ∈ L ∧ v ∉ L ∧ G.Adj u v} : Set (Sym2 V)) := by
      ext e0
      simp only [Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨e1, ⟨u, v, rfl, hPu, hPv, hadj⟩, rfl⟩
        exact ⟨e u, e v, rfl, by simp [L, hPu], by simp [L, hPv], hadj_G u v hadj⟩
      · rintro ⟨u, v, rfl, huL, hvL, hadj⟩
        refine ⟨s(e.symm u, e.symm v), ⟨e.symm u, e.symm v, rfl, huL, ?_, ?_⟩, by simp [fSym]⟩
        · exact Bool.eq_false_iff.mpr hvL
        · have h1 := (ha u v).mp hadj
          rcases h1 with hf | hmt
          · left
            have hiff := (hF_iff (e.symm u) (e.symm v)).mp
            simp only [Equiv.apply_symm_apply] at hiff
            exact hiff hf
          · right; dsimp only [m]; rw [Equiv.apply_symm_apply, hmt]
    rw [← himg, Set.ncard_image_of_injective _ (Sym2.map.injective e.injective)] at hcut4
    exact hcut4
  have hm_noCover : ¬ ∃ S T : Finset (Sym2 (Fin 16)),
      let GN := mkGraphRaw m hm_invol hm_noFix
      S ⊆ GN.edgeFinset ∧ T ⊆ GN.edgeFinset ∧ S ∪ T = GN.edgeFinset ∧
        (∀ v, Even (S.filter (v ∈ ·)).card) ∧ (∀ v, Even (T.filter (v ∈ ·)).card) := by
    rintro ⟨S, T, hS, hT, hST, hSe, hTe⟩
    apply hNp
    let fSym : Sym2 (Fin 16) → Sym2 V := Sym2.map e
    have hmem_edge : ∀ e0 : Sym2 (Fin 16),
        fSym e0 ∈ G.edgeFinset ↔ e0 ∈ (mkGraphRaw m hm_invol hm_noFix).edgeFinset := by
      intro e0
      induction e0 using Sym2.ind with
      | _ u v =>
        simp only [fSym, Sym2.map_mk, SimpleGraph.mem_edgeFinset]
        change G.Adj (e u) (e v) ↔ (adjFB u.val v.val = true ∨ m u = v)
        rw [ha (e u) (e v), hF_iff u v]
        constructor
        · rintro (h | h); exact Or.inl h; exact Or.inr (by dsimp only [m]; rw [h, Equiv.symm_apply_apply])
        · rintro (h | h); exact Or.inl h; exact Or.inr (by have := congrArg e h; simpa [m] using this)
    have hcard_filt : ∀ (U : Finset (Sym2 (Fin 16))) (v : V),
        ((U.image fSym).filter (v ∈ ·)).card = (U.filter (e.symm v ∈ ·)).card := by
      intro U v
      refine Finset.card_bij (fun e0 _ => Sym2.map e.symm e0) ?_ ?_ ?_
      · intro e0 he0
        simp only [Finset.mem_filter, Finset.mem_image] at he0 ⊢
        rcases he0 with ⟨⟨e', he', rfl⟩, hv⟩
        have hcomp : Sym2.map e.symm (fSym e') = e' := by
          induction e' using Sym2.ind with | _ u w => simp [fSym]
        rw [hcomp]; refine ⟨he', ?_⟩
        induction e' using Sym2.ind with
        | _ u w =>
          simp only [fSym, Sym2.map_mk, Sym2.mem_iff] at hv ⊢
          rcases hv with rfl | rfl
          · exact Or.inl (by simp)
          · exact Or.inr (by simp)
      · intro e₁ _ e₂ _ h; exact Sym2.map.injective e.symm.injective h
      · intro e0 he0
        simp only [Finset.mem_filter] at he0
        refine ⟨fSym e0, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_image]
          refine ⟨⟨e0, he0.1, rfl⟩, ?_⟩
          induction e0 using Sym2.ind with
          | _ u w =>
            simp only [fSym, Sym2.map_mk, Sym2.mem_iff] at he0 ⊢
            rcases he0.2 with h | h
            · exact Or.inl (by rw [← h]; simp)
            · exact Or.inr (by rw [← h]; simp)
        · induction e0 using Sym2.ind with | _ u w => simp [fSym]
    refine ⟨S.image fSym, T.image fSym, ?_, ?_, ?_, ?_, ?_⟩
    · intro e0 he0; rcases Finset.mem_image.mp he0 with ⟨e', he', rfl⟩; exact (hmem_edge e').mpr (hS he')
    · intro e0 he0; rcases Finset.mem_image.mp he0 with ⟨e', he', rfl⟩; exact (hmem_edge e').mpr (hT he')
    · ext e0; simp only [Finset.mem_union, Finset.mem_image]
      constructor
      · rintro (⟨e', he', rfl⟩ | ⟨e', he', rfl⟩)
        · exact (hmem_edge e').mpr (hS he')
        · exact (hmem_edge e').mpr (hT he')
      · intro he0
        let e' := Sym2.map e.symm e0
        have hfe' : fSym e' = e0 := by induction e0 using Sym2.ind with | _ u w => simp [e', fSym]
        have he'G : e' ∈ S ∪ T := by rw [hST]; rw [← hfe'] at he0; exact (hmem_edge e').mp he0
        rcases Finset.mem_union.mp he'G with h1 | h2
        · exact Or.inl ⟨e', h1, hfe'⟩
        · exact Or.inr ⟨e', h2, hfe'⟩
    · intro v; rw [hcard_filt S v]; exact hSe (e.symm v)
    · intro v; rw [hcard_filt T v]; exact hTe (e.symm v)
  exact validMate_false ⟨hm_invol, hm_noFix, hm_noF, hm_noDist2, hm_cross5, hm_noCutA, hm_noCover⟩

end Snark16_7_9

namespace Snark16_457

open Finset SimpleGraph Snark16Common

def m0 : Vec18 := setPair mEmpty 0 4

def prevF (x : Nat) : Nat :=
  if Nat.blt x 4 then (if x == 0 then 3 else x - 1)
  else if Nat.blt x 9 then (if x == 4 then 8 else x - 1)
  else (if x == 9 then 15 else x - 1)

def nextF (x : Nat) : Nat :=
  if Nat.blt x 4 then (if x == 3 then 0 else x + 1)
  else if Nat.blt x 9 then (if x == 8 then 4 else x + 1)
  else (if x == 15 then 9 else x + 1)

def adjFB (x y : Nat) : Bool :=
  y == prevF x || y == nextF x

def forbidB (x y : Nat) : Bool :=
  x == y || adjFB x y || adjFB (prevF x) y || adjFB (nextF x) y ||
  (Nat.ble 4 x && Nat.blt x 9 && Nat.ble 4 y && Nat.blt y 9)

def createsCrossBC (m : Vec18) (u v : Nat) : Bool :=
  if Nat.ble 4 u && Nat.blt u 9 && Nat.ble 9 v then
    let a0 := getAt m (prevF u)
    let b0 := getAt m (nextF u)
    (Nat.ble 9 a0 && Nat.blt a0 16 && (a0 == prevF v || a0 == nextF v)) ||
    (Nat.ble 9 b0 && Nat.blt b0 16 && (b0 == prevF v || b0 == nextF v))
  else if Nat.ble 4 v && Nat.blt v 9 && Nat.ble 9 u then
    let a0 := getAt m (prevF v)
    let b0 := getAt m (nextF v)
    (Nat.ble 9 a0 && Nat.blt a0 16 && (a0 == prevF u || a0 == nextF u)) ||
    (Nat.ble 9 b0 && Nat.blt b0 16 && (b0 == prevF u || b0 == nextF u))
  else false

def countCrossCPossible (m : Vec18) : Nat :=
  let c (u : Nat) : Nat :=
    let mu := getAt m u
    if mu == 16 || Nat.blt mu 9 then 1 else 0
  c 9 + c 10 + c 11 + c 12 + c 13 + c 14 + c 15

def evalChoice (m : Vec18) (p x : Nat) : Nat :=
  let t := (p / pow3 x) % 3
  if t == 0 then prevF x else if t == 1 then nextF x else getAt m x

def checkMatchAt (m : Vec18) (p1 p2 x : Nat) : Bool :=
  let y1 := evalChoice m p1 x
  let y2 := evalChoice m p2 x
  Nat.blt y1 16 && Nat.blt y2 16 &&
    !(y1 == x) && !(y2 == x) && !(y1 == y2) &&
    evalChoice m p1 y1 == x && evalChoice m p2 y2 == x

def checkMatchPair (m : Vec18) (p1 p2 : Nat) : Bool :=
  checkMatchAt m p1 p2 0 && checkMatchAt m p1 p2 1 && checkMatchAt m p1 p2 2 &&
  checkMatchAt m p1 p2 3 && checkMatchAt m p1 p2 4 && checkMatchAt m p1 p2 5 &&
  checkMatchAt m p1 p2 6 && checkMatchAt m p1 p2 7 && checkMatchAt m p1 p2 8 &&
  checkMatchAt m p1 p2 9 && checkMatchAt m p1 p2 10 && checkMatchAt m p1 p2 11 &&
  checkMatchAt m p1 p2 12 && checkMatchAt m p1 p2 13 && checkMatchAt m p1 p2 14 &&
  checkMatchAt m p1 p2 15

def checkCutAt (m : Vec18) (mask x : Nat) : Nat :=
  (if bitB mask x != bitB mask (nextF x) then 1 else 0) +
  (if bitB mask x && !(bitB mask (getAt m x)) then 1 else 0)

def checkCutSum (m : Vec18) (mask : Nat) : Nat :=
  checkCutAt m mask 0 + checkCutAt m mask 1 + checkCutAt m mask 2 + checkCutAt m mask 3 +
  checkCutAt m mask 4 + checkCutAt m mask 5 + checkCutAt m mask 6 + checkCutAt m mask 7 +
  checkCutAt m mask 8 + checkCutAt m mask 9 + checkCutAt m mask 10 + checkCutAt m mask 11 +
  checkCutAt m mask 12 + checkCutAt m mask 13 + checkCutAt m mask 14 + checkCutAt m mask 15

def checkCut (m : Vec18) (mask : Nat) : Bool :=
  allAssigned m &&
  bitB mask 0 && bitB mask 1 && bitB mask 2 && bitB mask 3 &&
  !(bitB mask 4) && !(bitB mask 5) && !(bitB mask 6) && !(bitB mask 7) && !(bitB mask 8) &&
  Nat.blt (checkCutSum m mask) 4

def isCand (m : Vec18) (u v : Nat) : Bool :=
  !(forbidB u v) && getAt m v == 16 && !(createsCrossBC m u v)

def validCands (m : Vec18) (u : Nat) : List Nat :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15].filter (isCand m u)

inductive Cert where
  | C : Cert
  | M : Nat → Nat → Cert
  | CUT : Nat → Cert
  | B : Nat → List Cert → Cert

open Cert

def checkCert : Vec18 → Cert → Bool
  | m, C => Nat.blt (countCrossCPossible m) 5
  | m, M p1 p2 => checkMatchPair m p1 p2
  | m, CUT mask => checkCut m mask
  | m, B u cs =>
    Nat.blt u 16 && getAt m u == 16 &&
      checkChildren m u (validCands m u) cs
where
  checkChildren (m : Vec18) (u : Nat) : List Nat → List Cert → Bool
    | [], [] => true
    | v :: vs, c :: cs => checkCert (setPair m u v) c && checkChildren m u vs cs
    | _, _ => false

def cert1 : Cert :=
(B 12 [
  (B 5 [
    (B 13 [
      (M 18740710 5538315),
      (B 14 [
        (B 6 [(M 16167225 5389360), (M 16167125 13362159)]),
        (B 6 [(M 16166986 5389599), (M 16167125 13362159)])]),
      (B 7 [(M 16018165 13489005), (B 10 [(M 16018509 5516206)]), (M 16018409 13489005)]),
      (M 40280025 18740710)]),
    (M 40279710 5454955),
    (B 6 [
      (M 5455299 18823816),
      (B 7 [(M 5538315 18675100), (M 16018165 13510875), (M 16167135 13362149)]),
      (B 7 [(B 15 [(M 34975325 16166581)]), (B 13 [(M 18823831 5455299), (M 16145265 5487865)])]),
      (M 16084119 13510865)]),
    (B 6 [
      (M 5455209 18823816),
      (M 16166881 13427769),
      (B 7 [(M 5538405 18675100), (B 15 [(M 18824465 5389045)]), (M 16167225 13362149)]),
      (M 16167125 13427769)]),
    (B 6 [
      (B 10 [(B 11 [(M 18824465 5454655)]), (M 5516191 40279710), (M 5454655 40280025)]),
      (B 7 [
        (B 13 [(M 18675100 5516445)]),
        (M 16166881 13362159),
        (B 11 [(M 35062666 16018409), (M 16145355 13362149)])]),
      (B 7 [
        (M 5538405 18675100),
        (B 10 [(M 18824221 5389599), (M 16145011 13362159)]),
        (M 16167225 13362149)])]),
    (M 40279710 5455199)]),
  (B 5 [
    (B 13 [
      (M 18740710 5538315),
      (B 14 [
        (B 6 [(M 16167225 5389360), (M 16167125 13427724)]),
        (B 6 [(M 16166986 5389599), (M 16167125 13427724)])]),
      (M 34963876 16145265),
      (M 40280025 18740710)]),
    (M 5454955 40279710),
    (M 34963876 16084119),
    (M 34963876 16084029),
    (B 6 [
      (B 10 [(M 13510830 16018165), (M 5516191 40279710), (M 16083475 13511145)]),
      (B 7 [
        (M 16166881 13362114),
        (M 5487775 40279710),
        (B 11 [(M 13511235 16018409), (M 34963876 16145355)])]),
      (B 7 [
        (M 5538405 18675100),
        (B 10 [(M 18824221 5389599), (M 5516191 40279710)]),
        (M 34963876 16116929)])]),
    (M 5455199 40279710)]),
  (B 6 [
    (B 13 [
      (M 5454685 18824340),
      (B 10 [(M 34964146 13460574), (M 16145011 13460574), (M 16018180 13510830)]),
      (B 10 [(M 40356300 18824086), (M 16018165 13510830), (M 40279710 5516206)]),
      (M 16083505 13511145)]),
    (B 13 [(M 5454685 18824340), (M 35062291 16018419), (M 35062291 16145265), (M 5454685 40280025)]),
    (B 13 [
      (M 16166881 13427769),
      (M 34964400 16083505),
      (B 14 [
        (B 3 [(M 18801916 5389599), (M 18824191 5389599), (B 8 [(CUT 49679)])]),
        (B 2 [(M 18801916 5389599), (M 18824191 5389599), (B 8 [(CUT 49679)])]),
        (M 5538166 16018419)]),
      (M 5538061 40356300)]),
    (B 7 [
      (B 10 [(B 13 [(M 16166581 42948165)]), (M 16145011 13362114), (M 16166581 13362429)]),
      (B 10 [(B 13 [(M 16166581 34975335)]), (M 5516191 40279710), (M 5454685 40280025)]),
      (B 11 [
        (B 13 [(M 5537761 18741369), (M 40279710 5549011)]),
        (M 34964490 16083505),
        (M 5538410 16018165)]),
      (B 10 [
        (B 13 [(M 18824101 5389689), (B 3 [(CUT 34319)])]),
        (B 13 [(M 18824101 5389689), (B 2 [(CUT 34319)])]),
        (M 5538076 16018509)])]),
    (B 7 [
      (M 16167125 13362114),
      (B 11 [(M 40279710 18774164), (M 34975425 16083505), (M 5538410 16083505)]),
      (B 11 [(M 16167125 13362519), (M 34964490 16083505), (M 5538305 16018270)]),
      (M 5389689 40378160),
      (M 5389599 40378160)])]),
  (B 13 [
    (B 5 [
      (M 18741234 5537791),
      (M 16166611 13428039),
      (B 7 [(M 5537791 18675624), (M 16166611 13362429), (M 16018409 13510875)]),
      (M 16084019 13510875)]),
    (B 5 [(M 18741234 5537791), (M 5454955 40279710), (M 34964400 16083475), (M 5455199 40279710)]),
    (B 7 [
      (B 10 [(M 16166611 42948165), (M 16083775 13521810), (M 16145026 13362114)]),
      (M 34975335 16166611),
      (M 5537791 40290960),
      (B 11 [
        (B 3 [(M 18741324 5537791), (B 5 [(CUT 3599)]), (M 5537791 18675719)]),
        (B 2 [(M 18741324 5537791), (B 5 [(CUT 3599)]), (M 16145265 13362119)]),
        (M 5537791 16018514)])]),
    (B 5 [
      (M 16166611 13428039),
      (B 7 [
        (M 16166611 13362429),
        (B 8 [(M 16017865 13489275), (M 5516535 16018180)]),
        (B 8 [(M 13488960 16018409), (M 35041035 16166611)])]),
      (M 5454655 40280025),
      (M 5455199 40279710)])]),
  (B 13 [
    (B 6 [
      (M 18824340 5389075),
      (M 16166881 13362159),
      (B 5 [
        (M 5537761 18741234),
        (M 16166581 13428039),
        (B 10 [(M 18824101 5455299), (M 16145011 13362159)])]),
      (M 16167125 13362159)]),
    (B 6 [
      (M 18824340 5389075),
      (B 5 [(M 16166881 13427724), (M 34964400 16083475), (M 5455199 40279710)]),
      (B 5 [
        (M 5537761 18741234),
        (M 5454955 40279710),
        (B 10 [(M 18824101 5455299), (M 5516191 40279710)])]),
      (B 5 [(M 16167125 13427724), (M 5454955 40279710), (M 5488139 40279710)])]),
    (B 6 [
      (B 10 [(M 43035645 16017895), (M 16145011 13460574), (M 16083790 13510830)]),
      (M 35062815 16017895),
      (M 5389075 40378440),
      (B 11 [
        (B 3 [(M 18802560 5389075), (B 8 [(CUT 3599)]), (M 18824435 5389075)]),
        (B 2 [(M 18802560 5389075), (B 8 [(CUT 3599)]), (M 18824435 5389075)]),
        (M 5538410 16017895)])]),
    (B 6 [
      (M 16017895 13511145),
      (B 8 [(M 13489275 16017895), (M 5515891 40280025), (M 5516435 40279710)]),
      (B 5 [
        (M 16166581 13428039),
        (B 8 [(M 16017895 13489275), (M 35040935 16166581)]),
        (M 5538076 16084119)]),
      (B 5 [
        (M 16167125 13427724),
        (B 8 [(M 43013460 16167125), (M 35040391 16167125)]),
        (M 5488139 40279710)])])]),
  (B 7 [
    (B 13 [
      (M 5515921 18675624),
      (B 10 [(M 18675370 40356300), (M 16166881 13362114), (M 40279710 5454970)]),
      (B 10 [(M 13521810 34964146), (M 16144741 13460844), (M 16166896 13362114)]),
      (M 16144741 13362429)]),
    (B 13 [(M 5515921 18675624), (M 34974811 16084029), (M 34974811 16167135), (M 5515921 40280025)]),
    (B 13 [
      (M 16144741 13362429),
      (M 34964400 16144741),
      (M 5389345 40356300),
      (B 14 [
        (B 3 [(M 16144741 35062815), (M 5538315 18675475), (B 5 [(CUT 49679)])]),
        (B 2 [(M 18740680 5538315), (M 16144741 13362519), (B 5 [(CUT 49679)])]),
        (M 5538315 16018270)])]),
    (B 6 [
      (B 10 [(B 13 [(M 16144741 43035645)]), (M 16083775 13510830), (M 16017865 13511145)]),
      (B 10 [(B 13 [(M 16144741 35062815)]), (M 5454955 40279710), (M 5515921 40280025)]),
      (B 11 [
        (B 13 [(M 18802605 5389045), (M 40356300 5538061)]),
        (M 34964490 16144741),
        (M 5516570 16017865)]),
      (B 10 [
        (B 13 [(M 5538405 18675385), (B 3 [(CUT 34319)])]),
        (B 13 [(M 5538405 18675385), (B 2 [(CUT 34319)])]),
        (M 5538405 16018180)])]),
    (B 6 [
      (M 16018409 13510830),
      (B 11 [(M 18824430 40290680), (M 35062905 16144741), (M 5515921 16018514)]),
      (B 11 [(M 16018409 13511235), (M 34964490 16144741), (M 5515921 16018514)]),
      (M 5538405 40290680),
      (M 5538315 40290680)])]),
  (B 5 [
    (B 6 [
      (B 11 [(M 40279710 18774164), (M 5516535 40279745), C]),
      (M 16166881 13427724),
      (M 16167225 13427759),
      (M 16167135 13427759),
      (B 7 [(B 11 [(M 5516570 18773485)]), (B 11 [(M 5537761 18741359)]), (M 16166581 5389724)])]),
    (B 6 [
      (B 11 [(M 13510830 16018544), (M 5516535 40279745), C]),
      (B 7 [
        (M 16166881 13362114),
        (B 8 [(M 13488995 16018419), (M 35041035 16166881)]),
        (B 13 [(M 16166881 13362164)])]),
      (B 7 [
        (M 16167225 13362149),
        (B 8 [(M 16018419 13488995), (M 35040691 16167225)]),
        (M 5538440 16017865)]),
      (B 7 [
        (M 16167135 13362149),
        (B 8 [(M 13488995 35062815), (M 35040391 16167135)]),
        (B 8 [(M 16018509 13488995), (M 5515891 16018544)])]),
      (B 7 [(B 11 [(M 16145390 35062261)]), (B 11 [(M 16166581 13362554)]), (M 5537761 16018544)])]),
    (M 5454955 40279710),
    (M 5455299 40279745),
    (M 5455209 40279745),
    (B 6 [
      (B 11 [(M 5454655 18824465), (M 16018509 13510865), (M 40279710 5516570)]),
      (B 11 [(M 5454655 18824465), (M 35062261 16018544), (M 35062261 16145390)]),
      (B 7 [
        (M 16166881 13362114),
        (B 11 [(M 5538061 18675714), (M 34975425 16166881)]),
        (M 5487775 40279710)]),
      (M 5538440 16083475)])])])

def cert2 : Cert :=
(B 12 [
  (B 5 [
    (B 13 [
      (B 7 [(M 13510875 16018165), (B 10 [(M 16167135 5389450)]), (M 16167135 13362149)]),
      (B 14 [
        (B 6 [(M 16167225 5389360), (M 16167125 13362159)]),
        (B 6 [(M 16166986 5389599), (M 16167125 13362159)])]),
      (M 40278286 5516445),
      (M 40278286 18742449)]),
    (B 6 [
      (M 5454955 18825240),
      (M 16083775 13510875),
      (B 7 [(B 13 [(M 16166581 34975335)]), (B 13 [(M 5537761 18742449), (M 16145265 5487865)])]),
      (B 7 [(M 5538305 18676524), (M 16018509 13510865), (M 16167125 13362159)])]),
    (M 40278286 5455299),
    (M 40278286 5455209),
    (B 6 [
      (B 10 [(M 18825240 5389345), (B 11 [(M 5455304 40278286)]), (M 5454655 18825555)]),
      (B 7 [
        (M 5538061 18676524),
        (M 16166881 13362159),
        (B 11 [(M 18825645 5389589), (M 16145355 13362149)])]),
      (B 7 [
        (B 15 [(M 34975325 16083475)]),
        (B 10 [(M 35062666 16018419), (M 16145011 13362159)]),
        (M 16167225 13362149)])]),
    (B 6 [
      (M 5455199 18825240),
      (B 7 [(M 5538061 18676524), (M 16166881 13362159), (B 13 [(M 18825555 5389045)])]),
      (M 16167225 13427759),
      (M 16167135 13427759)])]),
  (B 5 [
    (B 13 [
      (B 7 [(M 18825285 5389345), (B 10 [(M 16167135 5389450)]), (M 18825285 5389589)]),
      (B 14 [
        (B 6 [(M 16167225 5389360), (M 18825275 5389599)]),
        (B 6 [(M 16166986 5389599), (M 18825275 5389599)])]),
      (M 34963876 16145265),
      (M 34963876 13428039)]),
    (B 6 [
      (M 16083775 13510830),
      (M 18825285 5454955),
      (B 7 [(B 13 [(M 5537761 40289745)]), (B 13 [(M 16166581 13428039), (M 16145265 5487865)])]),
      (B 7 [(M 16167125 13362114), (M 18825275 5389689), (M 18825275 5389599)])]),
    (M 16084119 34963876),
    (M 16084029 34963876),
    (B 6 [
      (B 10 [(M 13510830 16018165), (B 11 [(M 16084124 34963876)]), (M 16083475 13511145)]),
      (B 7 [
        (M 16166881 13362114),
        (M 18676569 5538061),
        (B 11 [(M 13511235 16018409), (M 18836615 5454655)])]),
      (B 7 [
        (B 15 [(M 40289735 5454655)]),
        (B 10 [(M 40377076 18676569), (M 18836625 5454655)]),
        (M 18676559 5538405)])]),
    (B 6 [
      (M 16084019 13510830),
      (B 7 [(M 16166881 13362114), (M 18676569 5538061), (B 13 [(M 13511145 16017865)])]),
      (M 18742169 5538405),
      (M 18825285 5455199)])]),
  (B 6 [
    (B 13 [(M 16083505 34964400), (M 40376701 5389599), (M 40376701 5516445), (M 16083505 13511145)]),
    (B 13 [(M 5454685 40278810), (M 16018419 35062291), (M 16145265 35062291), (M 18825555 5454685)]),
    (B 13 [
      (M 16166881 13427769),
      (M 18825555 5454685),
      (B 14 [
        (B 3 [(M 16083505 34975335), (M 18825645 5454685), (B 8 [(CUT 49679)])]),
        (B 1 [(M 5454685 40289745), (M 13511235 16083505), (B 8 [(CUT 49679)])]),
        (M 16166986 5389599)]),
      (B 7 [
        (M 16166881 13362114),
        (M 18836490 5454685),
        (B 1 [(M 16145265 13460969), (M 16145265 13362119)])])]),
    (B 7 [
      (B 10 [(B 13 [(M 5537761 40289745)]), (M 16145011 13362114), (M 16166581 13362429)]),
      (B 10 [(B 13 [(M 16166581 34975335)]), (M 18676524 5516191), (M 18676524 5538076)]),
      (B 11 [(M 40278900 5454685), (M 16083505 34964490), (M 16167230 5389345)]),
      (B 10 [
        (B 13 [(M 34964400 16083505), (B 3 [(CUT 34319)])]),
        (B 13 [(M 40376716 18676929), (B 1 [(CUT 34319)])]),
        (M 16166896 5389689)])]),
    (B 7 [
      (M 16167125 13362114),
      (M 18676524 5538305),
      (B 11 [(M 16167125 13362519), (M 18676929 5538305), (M 16167125 5389450)]),
      (B 1 [(M 16116959 13488960), (M 16167125 13362519), (M 16167125 13427769), (M 40278256 5488139)]),
      (B 1 [
        (M 40289745 5454685),
        (B 8 [(M 16083505 34975335), (M 40278556 5516535)]),
        (M 40278900 5454685),
        (M 16018419 13510835)])])]),
  (B 13 [
    (B 5 [
      (B 7 [(M 16166611 13362429), (B 10 [(M 16166611 43013775)]), (M 13510875 16018409)]),
      (M 16166611 13428039),
      (M 40278810 5454655),
      (M 16084019 13510875)]),
    (B 5 [
      (B 7 [(M 18825285 5389345), (B 10 [(M 16166611 43013775)]), (M 18825285 5389589)]),
      (M 18825285 5454955),
      (M 16083475 34964400),
      (M 18825285 5455199)]),
    (B 7 [
      (M 40289745 5537791),
      (M 16166611 34975335),
      (B 1 [
        (M 40355355 5537791),
        (M 16166611 13362519),
        (M 40278256 5516445),
        (B 5 [(M 18742134 40278800), (M 40355360 5537791)])]),
      (B 11 [
        (B 3 [(M 35040945 16166611), (B 5 [(CUT 3599)]), (M 5516445 18676529)]),
        (B 1 [(M 5516445 40376701), (B 5 [(CUT 3599)]), (M 16145265 13362119)]),
        (M 16166611 5389694)])]),
    (B 5 [
      (M 16166611 13428039),
      (M 18742449 5537791),
      (B 7 [
        (M 16166611 13362429),
        (M 18676839 5537791),
        (B 1 [(M 16018409 13488960), (M 16018409 13511280)])]),
      (B 7 [
        (M 16166611 13362429),
        (M 18676839 5537791),
        (B 1 [(M 16017865 13489275), (M 16017865 13511280)])])])]),
  (B 13 [
    (B 6 [
      (B 8 [(M 16145011 13362159), (M 5515891 40278810), (M 16145255 13362159)]),
      (M 16166881 13362159),
      (B 5 [
        (B 10 [(M 16166581 43013775)]),
        (M 16166581 13428039),
        (B 10 [(M 34964146 16084119), (M 16145011 13362159)])]),
      (M 16167125 13362159)]),
    (B 6 [
      (B 8 [(M 18803685 5389075), (M 16144711 34964400), (M 5516435 18676569)]),
      (M 18825555 5389075),
      (B 5 [
        (B 10 [(M 16166581 43013775)]),
        (M 18742449 5537761),
        (B 10 [(M 40377076 18676569), (M 18803685 5389075)])]),
      (M 18676569 5538305)]),
    (B 6 [
      (M 40377225 5389075),
      (M 16017895 35062815),
      (B 1 [
        (M 40289221 5455209),
        (M 16017895 13511235),
        (M 40278256 5455209),
        (B 8 [(M 16017895 35040945), (M 40278800 5515891)])]),
      (B 11 [
        (B 3 [(M 35040945 16017895), (B 8 [(CUT 3599)]), (M 18825245 5455209)]),
        (B 1 [(M 5455209 40289221), (B 8 [(CUT 3599)]), (M 13510835 16084029)]),
        (M 16167230 5389075)])]),
    (B 6 [
      (M 16017895 13511145),
      (M 18825555 5389075),
      (B 5 [(M 16166581 13428039), (M 18742134 5538076), (M 16166896 5455299)]),
      (B 5 [
        (M 16167125 13427724),
        (M 18742134 5538305),
        (B 1 [(M 16017895 13489275), (M 16017895 13511150)])])])]),
  (B 7 [
    (B 13 [(M 16144741 34964400), (M 40289221 5455209), (M 40289221 5538315), (M 16144741 13362429)]),
    (B 13 [(M 5515921 40278810), (M 16084029 34974811), (M 16167135 34974811), (M 18676839 5515921)]),
    (B 13 [
      (M 16144741 13362429),
      (M 18803415 5389345),
      (B 6 [
        (M 16144741 13460844),
        (M 18825240 5389345),
        (B 1 [(M 16144741 13362519), (M 16144741 13460849)])]),
      (B 14 [
        (B 3 [(M 16144741 35062815), (M 5515921 18676929), (B 5 [(CUT 49679)])]),
        (B 1 [(M 5515921 40377225), (M 16144741 13362519), (B 5 [(CUT 49679)])]),
        (M 16167135 5389450)])]),
    (B 6 [
      (B 10 [(B 13 [(M 5515921 40377225)]), (M 16083775 13510830), (M 16017865 13511145)]),
      (B 10 [(B 13 [(M 16144741 35062815)]), (M 18825240 5454955), (M 18825240 5389360)]),
      (B 11 [(M 40278900 5515921), (M 16144741 34964490), (M 16145390 5389045)]),
      (B 10 [
        (B 13 [(M 16144741 34964400), (B 3 [(CUT 34319)])]),
        (B 13 [(M 16144741 42937230), (B 1 [(CUT 34319)])]),
        (M 16167225 5389360)])]),
    (B 6 [
      (M 16018409 13510830),
      (M 18825240 5389589),
      (B 11 [(M 16018409 13511235), (M 18825645 5389589), (M 16144741 5389694)]),
      (B 1 [(M 16178195 13427724), (M 16167225 13362419), (M 16018409 13489005), (M 40278256 5549375)]),
      (B 1 [
        (M 40354831 5538315),
        (B 5 [(M 16144741 35062815), (M 40355236 5538315)]),
        (M 40278900 5515921),
        (M 16167135 13362119)])])]),
  (B 5 [
    (B 6 [
      (B 11 [(M 18825240 5389724), (M 16145355 43035365), C]),
      (M 16166881 13427724),
      (M 16167225 13427759),
      (M 16167135 13427759),
      (B 7 [(B 11 [(M 34975460 16166581)]), (B 11 [(M 5537761 18676964)]), (M 16166581 5389724)])]),
    (B 6 [
      (B 11 [(M 13510830 16018544), (M 16145355 43035365), C]),
      (M 18742134 5538061),
      (M 18742134 5538440),
      (M 18742169 5538315),
      (B 7 [(B 11 [(M 35041070 16166581)]), (B 11 [(M 16166581 13362554)]), (M 16166581 5389724)])]),
    (B 6 [
      (M 16083775 13510830),
      (M 18825240 5454955),
      (B 7 [
        (M 16167135 13362149),
        (M 18676559 5538315),
        (B 1 [(M 16018509 13488995), (M 16018509 13510880)])]),
      (B 7 [
        (B 11 [(M 5537761 18742574), (M 16145355 13362149)]),
        (B 11 [(M 16166581 13428164), (M 18676524 5516570)]),
        (M 16166581 5389724)])]),
    (B 6 [
      (M 16084119 13510865),
      (M 18825240 5455334),
      (B 7 [
        (M 16167135 13362149),
        (M 18676559 5538315),
        (B 1 [(M 16018165 13488960), (M 16018165 13510880)])]),
      (M 16166581 5455334)]),
    (B 6 [
      (M 16084029 13510865),
      (M 18825275 5455209),
      (B 7 [
        (M 16166881 13362114),
        (M 18676524 5538061),
        (B 1 [(M 16116595 13488960), (M 16017865 13511270)])]),
      (B 7 [(M 16167225 13362149), (M 18676524 5538440), (M 16167260 5389045)])]),
    (B 6 [
      (B 11 [(M 16083475 34964525), (M 16018509 13510865), (M 40376671 5516570)]),
      (B 11 [(M 5454655 40278935), (M 18825240 5389724), (M 16145390 35062261)]),
      (B 7 [
        (M 16166881 13362114),
        (M 18676524 5538061),
        (B 1 [(M 16018419 13488995), (M 16018419 13511270)])]),
      (M 16167260 5454655)])])])

set_option maxHeartbeats 4000000 in
theorem cert_valid_1 : checkCert (setPair m0 1 9) cert1 = true := by decide

set_option maxHeartbeats 4000000 in
theorem cert_valid_2 : checkCert (setPair m0 2 9) cert2 = true := by decide

lemma prevF_ltN {x : Nat} (hx : x < 16) : prevF x < 16 := by
  simp only [prevF, Nat.blt_eq, beq_iff_eq]; split_ifs <;> omega

lemma nextF_ltN {x : Nat} (hx : x < 16) : nextF x < 16 := by
  simp only [nextF, Nat.blt_eq, beq_iff_eq]; split_ifs <;> omega

def crossBCM1 (u : Fin 5) (v : Fin 7) (dir : Bool) (x : Fin 16) : Fin 16 :=
  if hx4 : x.val < 4 then
    if x.val % 2 = 0 then ⟨nextF x.val, nextF_ltN x.isLt⟩
    else ⟨prevF x.val, prevF_ltN x.isLt⟩
  else if hx9 : x.val < 9 then
    let b0 := x.val - 4
    let pos := (b0 + 5 - ((u.val + 1) % 5)) % 5
    if pos = 4 then ⟨9 + v.val, by omega⟩
    else if pos % 2 = 0 then ⟨nextF x.val, nextF_ltN x.isLt⟩
    else ⟨prevF x.val, prevF_ltN x.isLt⟩
  else
    let c0 := x.val - 9
    let pos := if dir then (c0 + 7 - v.val) % 7 else (v.val + 7 - c0) % 7
    if pos = 0 then ⟨4 + u.val, by omega⟩
    else if pos % 2 = 1 then
      ⟨if dir then nextF x.val else prevF x.val, by
        split_ifs
        · exact nextF_ltN x.isLt
        · exact prevF_ltN x.isLt⟩
    else
      ⟨if dir then prevF x.val else nextF x.val, by
        split_ifs
        · exact prevF_ltN x.isLt
        · exact nextF_ltN x.isLt⟩

def crossBCM2 (u : Fin 5) (v : Fin 7) (dir : Bool) (x : Fin 16) : Fin 16 :=
  let v' : Nat := if dir then prevF (9 + v.val) else nextF (9 + v.val)
  if hx4 : x.val < 4 then
    if x.val % 2 = 1 then ⟨nextF x.val, nextF_ltN x.isLt⟩
    else ⟨prevF x.val, prevF_ltN x.isLt⟩
  else if hx9 : x.val < 9 then
    let b0 := x.val - 4
    let pos := (b0 + 5 - ((u.val + 1) % 5)) % 5
    if pos = 0 then ⟨v', by
      dsimp only [v']; split_ifs
      · exact prevF_ltN (by omega)
      · exact nextF_ltN (by omega)⟩
    else if pos % 2 = 1 then ⟨nextF x.val, nextF_ltN x.isLt⟩
    else ⟨prevF x.val, prevF_ltN x.isLt⟩
  else
    let c0 := x.val - 9
    let pos := if dir then (c0 + 7 - v.val) % 7 else (v.val + 7 - c0) % 7
    if pos = 6 then ⟨nextF (4 + u.val), nextF_ltN (by omega)⟩
    else if pos % 2 = 0 then
      ⟨if dir then nextF x.val else prevF x.val, by
        split_ifs
        · exact nextF_ltN x.isLt
        · exact prevF_ltN x.isLt⟩
    else
      ⟨if dir then prevF x.val else nextF x.val, by
        split_ifs
        · exact prevF_ltN x.isLt
        · exact nextF_ltN x.isLt⟩

lemma crossBC_matchings_valid :
    ∀ (u : Fin 5) (v : Fin 7) (dir : Bool) (x : Fin 16),
      let M₁ := crossBCM1 u v dir
      let M₂ := crossBCM2 u v dir
      let v' : Nat := if dir then prevF (9 + v.val) else nextF (9 + v.val)
      M₁ (M₁ x) = x ∧ M₂ (M₂ x) = x ∧ M₁ x ≠ x ∧ M₂ x ≠ x ∧ M₁ x ≠ M₂ x ∧
      (adjFB x.val (M₁ x).val = true ∨
        (x.val = 4 + u.val ∧ (M₁ x).val = 9 + v.val) ∨
        (x.val = 9 + v.val ∧ (M₁ x).val = 4 + u.val)) ∧
      (adjFB x.val (M₂ x).val = true ∨
        (x.val = nextF (4 + u.val) ∧ (M₂ x).val = v') ∨
        (x.val = v' ∧ (M₂ x).val = nextF (4 + u.val))) := by
  decide

lemma adjFB_symm : ∀ x y : Fin 16, adjFB x.val y.val = adjFB y.val x.val := by decide
lemma adjFB_irrefl : ∀ x : Fin 16, adjFB x.val x.val = false := by decide
lemma prevF_adjFB : ∀ x : Fin 16, adjFB x.val (prevF x.val) = true := by decide
lemma nextF_adjFB : ∀ x : Fin 16, adjFB x.val (nextF x.val) = true := by decide
lemma nextF_prevF : ∀ x : Fin 16, nextF (prevF x.val) = x.val := by decide
lemma prevF_ne_nextF : ∀ x : Fin 16, prevF x.val ≠ nextF x.val := by decide
lemma forbidB_A : ∀ x y : Fin 16, x.val < 4 → y.val < 4 → forbidB x.val y.val = true := by decide

lemma evalChoice_entry (m : Vec18) (p x : Nat) :
    evalChoice m p x = prevF x ∨ evalChoice m p x = nextF x ∨ evalChoice m p x = getAt m x := by
  unfold evalChoice
  dsimp only
  by_cases h0 : (p / pow3 x % 3 == 0) = true
  · simp [h0]
  · by_cases h1 : (p / pow3 x % 3 == 1) = true
    · simp [h0, h1]
    · simp [h0, h1]

def mkGraphRaw (mate : Fin 16 → Fin 16) (hinvol : Function.Involutive mate)
    (hnoFix : ∀ x, mate x ≠ x) : SimpleGraph (Fin 16) where
  Adj u v := adjFB u.val v.val = true ∨ mate u = v
  symm := ⟨fun u v h => by
    rcases h with h | h
    · exact Or.inl (by rwa [adjFB_symm])
    · exact Or.inr (by rw [← h, hinvol u])⟩
  loopless := ⟨fun u h => by
    rcases h with h | h
    · rw [adjFB_irrefl] at h; exact Bool.false_ne_true h
    · exact hnoFix u h⟩

instance instDecidableRelMkGraphRaw (mate : Fin 16 → Fin 16) (hinvol : Function.Involutive mate)
    (hnoFix : ∀ x, mate x ≠ x) : DecidableRel (mkGraphRaw mate hinvol hnoFix).Adj :=
  fun u v => inferInstanceAs (Decidable (adjFB u.val v.val = true ∨ mate u = v))

structure ValidMate (mate : Fin 16 → Fin 16) : Prop where
  invol : Function.Involutive mate
  noFix : ∀ x, mate x ≠ x
  noF : ∀ x, adjFB x.val (mate x).val = false
  noDist2 : ∀ x y : Fin 16, adjFB x.val y.val = true → adjFB y.val (mate x).val = false
  noIntB : ∀ x : Fin 16, 4 ≤ x.val → x.val < 9 → ¬ (4 ≤ (mate x).val ∧ (mate x).val < 9)
  crossC5 : 5 ≤ (Finset.univ.filter (fun x : Fin 16 => 9 ≤ x.val ∧ (mate x).val < 9)).card
  noCutAB : ∀ P : Fin 16 → Bool,
    (∀ x : Fin 16, x.val < 4 → P x = true) →
    (∀ x : Fin 16, 4 ≤ x.val → x.val < 9 → P x = false) →
    4 ≤ ({e0 : Sym2 (Fin 16) | ∃ u v : Fin 16,
      e0 = s(u, v) ∧ P u = true ∧ P v = false ∧ (mkGraphRaw mate invol noFix).Adj u v} :
      Set (Sym2 (Fin 16))).ncard
  noCover : ¬ ∃ S T : Finset (Sym2 (Fin 16)),
    let G := mkGraphRaw mate invol noFix
    S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧ S ∪ T = G.edgeFinset ∧
      (∀ v, Even (S.filter (v ∈ ·)).card) ∧ (∀ v, Even (T.filter (v ∈ ·)).card)

def mkGraph {mate : Fin 16 → Fin 16} (hm : ValidMate mate) : SimpleGraph (Fin 16) :=
  mkGraphRaw mate hm.invol hm.noFix

instance instDecidableRelMkGraph {mate : Fin 16 → Fin 16} (hm : ValidMate mate) :
    DecidableRel (mkGraph hm).Adj :=
  instDecidableRelMkGraphRaw mate hm.invol hm.noFix

lemma mkGraph_degree {mate : Fin 16 → Fin 16} (hm : ValidMate mate)
    [DecidableRel (mkGraph hm).Adj] (v : Fin 16) :
    (mkGraph hm).degree v = 3 := by
  let p : Fin 16 := ⟨prevF v.val, prevF_ltN v.isLt⟩
  let q : Fin 16 := ⟨nextF v.val, nextF_ltN v.isLt⟩
  have hpq : p ≠ q := fun h => prevF_ne_nextF v (congrArg Fin.val h)
  have hpm : p ≠ mate v := by
    intro h; have h1 := hm.noF v; rw [← h, prevF_adjFB v] at h1; cases h1
  have hqm : q ≠ mate v := by
    intro h; have h1 := hm.noF v; rw [← h, nextF_adjFB v] at h1; cases h1
  have hnbrs : (mkGraph hm).neighborFinset v = {p, q, mate v} := by
    ext w
    rw [SimpleGraph.mem_neighborFinset]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    change (adjFB v.val w.val = true ∨ mate v = w) ↔ _
    constructor
    · rintro (hadj | hmw)
      · unfold adjFB at hadj
        simp only [Bool.or_eq_true, beq_iff_eq] at hadj
        rcases hadj with h1 | h2
        · exact Or.inl (Fin.ext h1)
        · exact Or.inr (Or.inl (Fin.ext h2))
      · exact Or.inr (Or.inr hmw.symm)
    · rintro (rfl | rfl | rfl)
      · exact Or.inl (prevF_adjFB v)
      · exact Or.inl (nextF_adjFB v)
      · exact Or.inr rfl
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnbrs,
    Finset.card_insert_of_notMem (by simp [hpq, hpm]),
    Finset.card_pair hqm]

lemma ValidMate.forbidB_false {mate : Fin 16 → Fin 16} (hm : ValidMate mate) (x : Fin 16) :
    forbidB x.val (mate x).val = false := by
  unfold forbidB
  have h1 : (x.val == (mate x).val) = false := beq_false_of_ne (fun h => hm.noFix x (Fin.ext h.symm))
  have h2 : adjFB x.val (mate x).val = false := hm.noF x
  have h3 : adjFB (prevF x.val) (mate x).val = false :=
    hm.noDist2 x ⟨prevF x.val, prevF_ltN x.isLt⟩ (prevF_adjFB x)
  have h4 : adjFB (nextF x.val) (mate x).val = false :=
    hm.noDist2 x ⟨nextF x.val, nextF_ltN x.isLt⟩ (nextF_adjFB x)
  have h5 : (Nat.ble 4 x.val && Nat.blt x.val 9 && Nat.ble 4 (mate x).val && Nat.blt (mate x).val 9) = false := by
    apply Bool.eq_false_iff.mpr
    intro ht
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at ht
    exact hm.noIntB x ht.1.1.1 ht.1.1.2 ⟨ht.1.2, ht.2⟩
  simp [h1, h2, h3, h4, h5]

lemma ValidMate.noIntA {mate : Fin 16 → Fin 16} (hm : ValidMate mate) (x : Fin 16)
    (hx : x.val < 4) : 4 ≤ (mate x).val := by
  by_contra hlt
  have h1 := forbidB_A x (mate x) hx (by omega)
  have h2 := hm.forbidB_false x
  rw [h1] at h2; cases h2

lemma agrees_m0 {mate : Fin 16 → Fin 16} (hm : ValidMate mate) (h0 : mate 0 = 4) :
    Agrees mate m0 := by
  have h := agrees_setPair_raw hm.invol hm.noFix agrees_mEmpty 0
  simpa [m0, h0] using h

lemma crossBC_contradiction {mate : Fin 16 → Fin 16} (hm : ValidMate mate) (u : Fin 5)
    (hmuC : 9 ≤ (mate ⟨4 + u.val, by omega⟩).val)
    (_hmu2C : 9 ≤ (mate ⟨nextF (4 + u.val), nextF_ltN (by omega)⟩).val)
    (hadj : (mate ⟨nextF (4 + u.val), nextF_ltN (by omega)⟩).val = prevF (mate ⟨4 + u.val, by omega⟩).val ∨
            (mate ⟨nextF (4 + u.val), nextF_ltN (by omega)⟩).val = nextF (mate ⟨4 + u.val, by omega⟩).val) :
    False := by
  let uN : Fin 16 := ⟨4 + u.val, by omega⟩
  have hmuC' : 9 ≤ (mate uN).val := hmuC
  let u2 : Fin 16 := ⟨nextF (4 + u.val), nextF_ltN (by omega)⟩
  let v : Fin 7 := ⟨(mate uN).val - 9, by omega⟩
  have hv_eq : 9 + v.val = (mate uN).val := by dsimp only [v]; omega
  let dir : Bool := decide ((mate u2).val = prevF (mate uN).val)
  have hdir_eq : (mate u2).val = if dir then prevF (9 + v.val) else nextF (9 + v.val) := by
    rw [hv_eq]
    dsimp only [dir]
    rcases hadj with hp | hn
    · rw [if_pos (decide_eq_true hp)]; exact hp
    · by_cases hp : (mate u2).val = prevF (mate uN).val
      · rw [if_pos (decide_eq_true hp)]; exact hp
      · rw [if_neg (by simp [hp])]; exact hn
  apply hm.noCover
  refine even_cover_of_two_matchings (mkGraphRaw mate hm.invol hm.noFix) (mkGraph_degree hm)
    (crossBCM1 u v dir) (crossBCM2 u v dir) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x; exact (crossBC_matchings_valid u v dir x).1
  · intro x; exact (crossBC_matchings_valid u v dir x).2.1
  · intro x; exact (crossBC_matchings_valid u v dir x).2.2.1
  · intro x; exact (crossBC_matchings_valid u v dir x).2.2.2.1
  · intro x; exact (crossBC_matchings_valid u v dir x).2.2.2.2.1
  · intro x
    rcases (crossBC_matchings_valid u v dir x).2.2.2.2.2.1 with hf | ⟨hx, hm1⟩ | ⟨hx, hm1⟩
    · exact Or.inl hf
    · refine Or.inr (Fin.ext ?_)
      have hxu : x = uN := Fin.ext hx
      rw [hm1, hxu, hv_eq]
    · refine Or.inr (Fin.ext ?_)
      have hxm : x = mate uN := Fin.ext (by rw [hx, hv_eq])
      rw [hm1, hxm, hm.invol uN]
  · intro x
    rcases (crossBC_matchings_valid u v dir x).2.2.2.2.2.2 with hf | ⟨hx, hm2⟩ | ⟨hx, hm2⟩
    · exact Or.inl hf
    · refine Or.inr (Fin.ext ?_)
      have hxu : x = u2 := Fin.ext hx
      rw [hm2, hxu, ← hdir_eq]
    · refine Or.inr (Fin.ext ?_)
      have hxm : x = mate u2 := Fin.ext (by rw [hx, ← hdir_eq])
      rw [hm2, hxm, hm.invol u2]

lemma not_createsCrossBC {mate : Fin 16 → Fin 16} (hm : ValidMate mate) {m : Vec18}
    (hag : Agrees mate m) (u : Fin 16) : createsCrossBC m u.val (mate u).val = false := by
  by_contra h
  have htrue : createsCrossBC m u.val (mate u).val = true := Bool.eq_true_of_not_eq_false h
  have hhelper : ∀ (x : Fin 16), 4 ≤ x.val → x.val < 9 → 9 ≤ (mate x).val →
      ((let a0 := getAt m (prevF x.val)
        let b0 := getAt m (nextF x.val)
        (9 ≤ a0 ∧ a0 < 16 ∧ (a0 = prevF (mate x).val ∨ a0 = nextF (mate x).val)) ∨
        (9 ≤ b0 ∧ b0 < 16 ∧ (b0 = prevF (mate x).val ∨ b0 = nextF (mate x).val)))) → False := by
    intro x hxB1 hxB2 hmxC hcond
    rcases hcond with ⟨hCa, hNa, hadja⟩ | ⟨hCb, hNb, hadjb⟩
    · have hprev_range : 4 ≤ prevF x.val ∧ prevF x.val < 9 := by
        simp only [prevF, Nat.blt_eq, beq_iff_eq]; split_ifs <;> omega
      let px : Fin 5 := ⟨prevF x.val - 4, by omega⟩
      have h4px : 4 + px.val = prevF x.val := by dsimp only [px]; omega
      have hnpx : nextF (4 + px.val) = x.val := by rw [h4px]; exact nextF_prevF x
      have hpa : getAt m (4 + px.val) = (mate ⟨4 + px.val, by omega⟩).val := by
        rcases hag.1 ⟨4 + px.val, by omega⟩ with hN | heq
        · dsimp only at hN; rw [h4px] at hN; omega
        · exact heq
      have heqx : (⟨nextF (4 + px.val), nextF_ltN (by omega)⟩ : Fin 16) = x := Fin.ext hnpx
      have hsym : (mate x).val = prevF (mate ⟨4 + px.val, by omega⟩).val ∨
                  (mate x).val = nextF (mate ⟨4 + px.val, by omega⟩).val := by
        have hfb : adjFB (mate x).val (mate ⟨4 + px.val, by omega⟩).val = true := by
          unfold adjFB
          simp only [Bool.or_eq_true, beq_iff_eq]
          rw [← hpa, h4px]
          exact hadja
        rw [adjFB_symm] at hfb
        unfold adjFB at hfb
        simpa [Bool.or_eq_true, beq_iff_eq] using hfb
      exact crossBC_contradiction hm px (by rw [← hpa, h4px]; exact hCa) (by rw [heqx]; exact hmxC)
        (by rw [heqx]; exact hsym)
    · let ux : Fin 5 := ⟨x.val - 4, by omega⟩
      have h4ux : 4 + ux.val = x.val := by dsimp only [ux]; omega
      have hux_eq : (⟨4 + ux.val, by omega⟩ : Fin 16) = x := Fin.ext h4ux
      let nx : Fin 16 := ⟨nextF x.val, nextF_ltN x.isLt⟩
      have hnx_eq : (⟨nextF (4 + ux.val), nextF_ltN (by omega)⟩ : Fin 16) = nx :=
        Fin.ext (by dsimp only [nx]; rw [h4ux])
      have hnb : getAt m nx.val = (mate nx).val := by
        rcases hag.1 nx with hN | heq
        · dsimp only [nx] at hN; omega
        · exact heq
      exact crossBC_contradiction hm ux (by rw [hux_eq]; exact hmxC)
        (by rw [hnx_eq, ← hnb]; exact hCb)
        (by rw [hux_eq, hnx_eq, ← hnb]; exact hadjb)
  unfold createsCrossBC at htrue
  split_ifs at htrue with h1 h2
  · simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h1
    simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, beq_iff_eq] at htrue
    exact hhelper u h1.1.1 h1.1.2 h1.2 (by
      rcases htrue with ⟨⟨hCa, hNa⟩, ha0⟩ | ⟨⟨hCb, hNb⟩, hb0⟩
      · exact Or.inl ⟨hCa, hNa, ha0⟩
      · exact Or.inr ⟨hCb, hNb, hb0⟩)
  · simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h2
    simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, beq_iff_eq] at htrue
    have hmu := hhelper (mate u) h2.1.1 h2.1.2 (by rw [hm.invol u]; exact h2.2)
    rw [hm.invol u] at hmu
    exact hmu (by
      rcases htrue with ⟨⟨hCa, hNa⟩, ha0⟩ | ⟨⟨hCb, hNb⟩, hb0⟩
      · exact Or.inl ⟨hCa, hNa, ha0⟩
      · exact Or.inr ⟨hCb, hNb, hb0⟩)

lemma not_checkMatchPair {mate : Fin 16 → Fin 16} (hm : ValidMate mate) {m : Vec18}
    (hag : Agrees mate m) (p1 p2 : Nat) : checkMatchPair m p1 p2 = false := by
  by_contra h
  have htrue : checkMatchPair m p1 p2 = true := Bool.eq_true_of_not_eq_false h
  unfold checkMatchPair at htrue
  have hall : ∀ x : Fin 16, checkMatchAt m p1 p2 x.val = true := by
    simp only [Bool.and_eq_true] at htrue
    rcases htrue with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩
    intro x
    fin_cases x <;> assumption
  have hspec : ∀ x : Fin 16,
      evalChoice m p1 x.val < 16 ∧ evalChoice m p2 x.val < 16 ∧
      evalChoice m p1 x.val ≠ x.val ∧ evalChoice m p2 x.val ≠ x.val ∧
      evalChoice m p1 x.val ≠ evalChoice m p2 x.val ∧
      evalChoice m p1 (evalChoice m p1 x.val) = x.val ∧
      evalChoice m p2 (evalChoice m p2 x.val) = x.val := by
    intro x
    have hx := hall x
    unfold checkMatchAt at hx
    simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true', beq_eq_false_iff_ne,
      beq_iff_eq] at hx
    rcases hx with ⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩
    exact ⟨a1, a2, a3, a4, a5, a6, a7⟩
  let M₁ : Fin 16 → Fin 16 := fun x => ⟨evalChoice m p1 x.val, (hspec x).1⟩
  let M₂ : Fin 16 → Fin 16 := fun x => ⟨evalChoice m p2 x.val, (hspec x).2.1⟩
  have hadj : ∀ (p : Nat) (x : Fin 16) (hy : evalChoice m p x.val < 16),
      (mkGraph hm).Adj x ⟨evalChoice m p x.val, hy⟩ := by
    intro p x hy
    rcases evalChoice_entry m p x.val with hpr | hnx | hmt
    · left
      change adjFB x.val (evalChoice m p x.val) = true
      rw [hpr]; exact prevF_adjFB x
    · left
      change adjFB x.val (evalChoice m p x.val) = true
      rw [hnx]; exact nextF_adjFB x
    · right
      rcases hag.1 x with hN | heq
      · omega
      · exact Fin.ext (by rw [← heq, ← hmt])
  apply hm.noCover
  refine even_cover_of_two_matchings (mkGraphRaw mate hm.invol hm.noFix) (mkGraph_degree hm) M₁ M₂ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x; exact Fin.ext (hspec x).2.2.2.2.2.1
  · intro x; exact Fin.ext (hspec x).2.2.2.2.2.2
  · intro x h; exact (hspec x).2.2.1 (congrArg Fin.val h)
  · intro x h; exact (hspec x).2.2.2.1 (congrArg Fin.val h)
  · intro x h; exact (hspec x).2.2.2.2.1 (congrArg Fin.val h)
  · intro x; exact hadj p1 x (hspec x).1
  · intro x; exact hadj p2 x (hspec x).2.1

lemma crossCCount_le_possible {mate : Fin 16 → Fin 16} {m : Vec18} (hag : Agrees mate m) :
    (Finset.univ.filter (fun x : Fin 16 => 9 ≤ x.val ∧ (mate x).val < 9)).card ≤
      countCrossCPossible m := by
  let f : Fin 7 → Nat := fun u =>
    let mu := getAt m (9 + u.val)
    if mu == 16 || Nat.blt mu 9 then 1 else 0
  have hsum : countCrossCPossible m = ∑ u : Fin 7, f u := by
    unfold countCrossCPossible
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, f, add_zero]
    norm_num
    omega
  rw [hsum]
  let g : Fin 7 → Nat := fun u =>
    if (mate ⟨9 + u.val, by omega⟩).val < 9 then 1 else 0
  have hcard : (Finset.univ.filter (fun x : Fin 16 => 9 ≤ x.val ∧ (mate x).val < 9)).card =
      ∑ u : Fin 7, g u := by
    have h1 : ∑ u : Fin 7, g u =
        (Finset.univ.filter (fun u : Fin 7 => (mate ⟨9 + u.val, by omega⟩).val < 9)).card := by
      simp [g]
    rw [h1]
    refine Finset.card_bij (fun x hx => (⟨x.val - 9, by have := (Finset.mem_filter.mp hx).2.1; omega⟩ : Fin 7)) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      have heq : (⟨9 + (x.val - 9), by omega⟩ : Fin 16) = x := Fin.ext (by dsimp only; omega)
      rw [heq]; exact hx.2
    · intro x₁ hx₁ x₂ hx₂ h
      have h1' := (Finset.mem_filter.mp hx₁).2.1
      have h2' := (Finset.mem_filter.mp hx₂).2.1
      have hv := congrArg (fun z : Fin 7 => z.val) h
      dsimp only at hv
      exact Fin.ext (by omega)
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      refine ⟨⟨9 + u.val, by omega⟩, ?_, Fin.ext (by dsimp only; omega)⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨by omega, hu⟩
  rw [hcard]
  refine Finset.sum_le_sum fun u _ => ?_
  dsimp only [g, f]
  split_ifs with h1 h2
  · exact le_rfl
  · exfalso
    have h2' : ¬ (getAt m (9 + u.val) = 16 ∨ getAt m (9 + u.val) < 9) := by
      simpa [Bool.or_eq_true, beq_iff_eq, Nat.blt_eq] using h2
    rcases hag.1 ⟨9 + u.val, by omega⟩ with hN | heq
    · exact h2' (Or.inl hN)
    · exact h2' (Or.inr (by rw [heq]; exact h1))
  · exact Nat.zero_le _
  · exact le_rfl

lemma not_checkCut {mate : Fin 16 → Fin 16} (hm : ValidMate mate) {m : Vec18}
    (hag : Agrees mate m) (mask : Nat) : checkCut m mask = false := by
  by_contra h
  have htrue : checkCut m mask = true := Bool.eq_true_of_not_eq_false h
  unfold checkCut at htrue
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq] at htrue
  rcases htrue with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hallB, hb0⟩, hb1⟩, hb2⟩, hb3⟩, hb4⟩, hb5⟩, hb6⟩, hb7⟩, hb8⟩, hlt4⟩
  have hall : ∀ x : Fin 16, getAt m x.val = (mate x).val := by
    have hlt : ∀ x : Fin 16, getAt m x.val < 16 := by
      unfold allAssigned at hallB
      simp only [Bool.and_eq_true, Nat.blt_eq] at hallB
      rcases hallB with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩
      intro x; fin_cases x <;> assumption
    intro x
    rcases hag.1 x with hN | heq
    · have := hlt x; omega
    · exact heq
  let P : Fin 16 → Bool := fun x => bitB mask x.val
  have hPA : ∀ x : Fin 16, x.val < 4 → P x = true := by
    intro x hx
    have hcases : x.val = 0 ∨ x.val = 1 ∨ x.val = 2 ∨ x.val = 3 := by omega
    rcases hcases with h | h | h | h <;> simp [P, h, hb0, hb1, hb2, hb3]
  have hPB : ∀ x : Fin 16, 4 ≤ x.val → x.val < 9 → P x = false := by
    intro x hx1 hx2
    have hcases : x.val = 4 ∨ x.val = 5 ∨ x.val = 6 ∨ x.val = 7 ∨ x.val = 8 := by omega
    rcases hcases with h | h | h | h | h <;> simp [P, h, hb4, hb5, hb6, hb7, hb8]
  have hcut4 := hm.noCutAB P hPA hPB
  let Fcross : Finset (Fin 16) :=
    Finset.univ.filter (fun x : Fin 16 => (P x != P ⟨nextF x.val, nextF_ltN x.isLt⟩) = true)
  let Mcross : Finset (Fin 16) :=
    Finset.univ.filter (fun x : Fin 16 => (P x && !(P (mate x))) = true)
  let coverSet : Finset (Sym2 (Fin 16)) :=
    Fcross.image (fun x => s(x, (⟨nextF x.val, nextF_ltN x.isLt⟩ : Fin 16))) ∪
    Mcross.image (fun x => s(x, mate x))
  have hsub : ({e0 : Sym2 (Fin 16) | ∃ u v : Fin 16,
      e0 = s(u, v) ∧ P u = true ∧ P v = false ∧ (mkGraphRaw mate hm.invol hm.noFix).Adj u v} :
      Set (Sym2 (Fin 16))) ⊆ (coverSet : Set (Sym2 (Fin 16))) := by
    intro e0 he0
    rcases he0 with ⟨u, v, rfl, hPu, hPv, hadj⟩
    simp only [Finset.mem_coe, coverSet, Finset.mem_union, Finset.mem_image, Fcross, Mcross,
      Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hadj with hfb | hmt
    · left
      unfold adjFB at hfb
      simp only [Bool.or_eq_true, beq_iff_eq] at hfb
      rcases hfb with hpr | hnx
      · have hnv : (⟨nextF v.val, nextF_ltN v.isLt⟩ : Fin 16) = u := Fin.ext (by
          dsimp only; rw [hpr]; exact nextF_prevF u)
        refine ⟨v, ?_, by rw [hnv, Sym2.eq_swap]⟩
        rw [hnv, hPv, hPu]; rfl
      · have hnu : (⟨nextF u.val, nextF_ltN u.isLt⟩ : Fin 16) = v := Fin.ext hnx.symm
        refine ⟨u, ?_, by rw [hnu]⟩
        rw [hnu, hPu, hPv]; rfl
    · right
      refine ⟨u, ?_, by rw [hmt]⟩
      rw [hmt, hPu, hPv]; rfl
  have hncard_le : ({e0 : Sym2 (Fin 16) | ∃ u v : Fin 16,
      e0 = s(u, v) ∧ P u = true ∧ P v = false ∧ (mkGraphRaw mate hm.invol hm.noFix).Adj u v} :
      Set (Sym2 (Fin 16))).ncard ≤ Fcross.card + Mcross.card := by
    have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_coe_finset] at h1
    have h2 : coverSet.card ≤
        (Fcross.image (fun x => s(x, (⟨nextF x.val, nextF_ltN x.isLt⟩ : Fin 16)))).card +
        (Mcross.image (fun x => s(x, mate x))).card :=
      Finset.card_union_le _ _
    have h3 := Finset.card_image_le (s := Fcross) (f := fun x => s(x, (⟨nextF x.val, nextF_ltN x.isLt⟩ : Fin 16)))
    have h4 := Finset.card_image_le (s := Mcross) (f := fun x => s(x, mate x))
    omega
  have hsum_eq : Fcross.card + Mcross.card = checkCutSum m mask := by
    have hFc : Fcross.card = ∑ x : Fin 16,
        (if (P x != P ⟨nextF x.val, nextF_ltN x.isLt⟩) = true then 1 else 0) :=
      Finset.card_filter _ _
    have hMc : Mcross.card = ∑ x : Fin 16,
        (if (P x && !(P (mate x))) = true then 1 else 0) :=
      Finset.card_filter _ _
    rw [hFc, hMc, ← Finset.sum_add_distrib]
    have hcongr : (∑ x : Fin 16,
        ((if (P x != P ⟨nextF x.val, nextF_ltN x.isLt⟩) = true then 1 else 0) +
         (if (P x && !(P (mate x))) = true then 1 else 0))) =
        ∑ x : Fin 16, checkCutAt m mask x.val := by
      refine Finset.sum_congr rfl fun x _ => ?_
      unfold checkCutAt
      dsimp only [P]
      rw [hall x]
    rw [hcongr]
    unfold checkCutSum
    exact sum_fin16_eq (checkCutAt m mask)
  omega

lemma checkCert_sound {mate : Fin 16 → Fin 16} (hm : ValidMate mate) :
    ∀ (t : Cert) (m : Vec18), Agrees mate m → checkCert m t = true → False
  | C, m, hag, hchk => by
    unfold checkCert at hchk
    simp only [Nat.blt_eq] at hchk
    have := crossCCount_le_possible hag
    have := hm.crossC5
    omega
  | M p1 p2, m, hag, hchk => by
    unfold checkCert at hchk
    rw [not_checkMatchPair hm hag p1 p2] at hchk
    cases hchk
  | CUT mask, m, hag, hchk => by
    unfold checkCert at hchk
    rw [not_checkCut hm hag mask] at hchk
    cases hchk
  | B u cs, m, hag, hchk => by
    unfold checkCert at hchk
    simp only [Bool.and_eq_true, Nat.blt_eq, beq_iff_eq] at hchk
    rcases hchk with ⟨⟨huN, hmuN⟩, hch⟩
    let uFin : Fin 16 := ⟨u, huN⟩
    let vFin : Fin 16 := mate uFin
    have hv_cand : isCand m u vFin.val = true := by
      unfold isCand
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq]
      refine ⟨⟨hm.forbidB_false uFin, ?_⟩, not_createsCrossBC hm hag uFin⟩
      rcases hag.1 vFin with hN | heq
      · exact hN
      · exfalso
        have hsym := hag.2 vFin uFin (by rw [heq, hm.invol uFin])
        dsimp only [uFin] at hsym
        have := vFin.isLt
        omega
    have hv_mem : vFin.val ∈ validCands m u := by
      unfold validCands
      rw [List.mem_filter]
      refine ⟨?_, hv_cand⟩
      have hN := vFin.isLt
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega
    have hrec : ∀ (vs : List Nat) (ts : List Cert),
        (∀ c ∈ ts, ∀ m', Agrees mate m' → checkCert m' c = true → False) →
        checkCert.checkChildren m u vs ts = true →
        vFin.val ∈ vs → False := by
      intro vs
      induction vs with
      | nil => intro _ _ _ hmem; cases hmem
      | cons w ws ih =>
        intro ts hts hcc hmem
        cases ts with
        | nil => simp [checkCert.checkChildren] at hcc
        | cons c cs' =>
          simp only [checkCert.checkChildren, Bool.and_eq_true] at hcc
          rcases List.mem_cons.mp hmem with rfl | hmem'
          · exact hts c (List.mem_cons_self ..) (setPair m u vFin.val)
              (agrees_setPair_raw hm.invol hm.noFix hag uFin) hcc.1
          · exact ih cs' (fun c' hc' => hts c' (List.mem_cons_of_mem c hc')) hcc.2 hmem'
    exact hrec (validCands m u) cs (fun c _ => checkCert_sound hm c) hch hv_mem

def rotA (r : Fin 4) (x : Fin 16) : Fin 16 :=
  if h : x.val < 4 then ⟨(x.val + r.val) % 4, by omega⟩ else x

def rotB (s : Fin 5) (x : Fin 16) : Fin 16 :=
  if h1 : x.val < 4 then x
  else if h2 : x.val < 9 then ⟨4 + ((x.val - 4) + s.val) % 5, by omega⟩
  else x

def rotC (t : Fin 7) (x : Fin 16) : Fin 16 :=
  if h : x.val < 9 then x else ⟨9 + ((x.val - 9) + t.val) % 7, by omega⟩

lemma rotA_props : ∀ r : Fin 4,
    (∀ x y : Fin 16, rotA r x = rotA r y → x = y) ∧
    (∀ x y : Fin 16, adjFB (rotA r x).val (rotA r y).val = adjFB x.val y.val) ∧
    (∀ x : Fin 16, (rotA r x).val < 4 ↔ x.val < 4) ∧
    (∀ x : Fin 16, (rotA r x).val < 9 ↔ x.val < 9) := by decide

lemma rotB_props : ∀ s : Fin 5,
    (∀ x y : Fin 16, rotB s x = rotB s y → x = y) ∧
    (∀ x y : Fin 16, adjFB (rotB s x).val (rotB s y).val = adjFB x.val y.val) ∧
    (∀ x : Fin 16, (rotB s x).val < 4 ↔ x.val < 4) ∧
    (∀ x : Fin 16, (rotB s x).val < 9 ↔ x.val < 9) := by decide

lemma rotC_props : ∀ t : Fin 7,
    (∀ x y : Fin 16, rotC t x = rotC t y → x = y) ∧
    (∀ x y : Fin 16, adjFB (rotC t x).val (rotC t y).val = adjFB x.val y.val) ∧
    (∀ x : Fin 16, (rotC t x).val < 4 ↔ x.val < 4) ∧
    (∀ x : Fin 16, (rotC t x).val < 9 ↔ x.val < 9) := by decide

lemma validMate_conj {mate : Fin 16 → Fin 16} (hm : ValidMate mate)
    (σ : Fin 16 ≃ Fin 16)
    (hF : ∀ x y : Fin 16, adjFB (σ x).val (σ y).val = adjFB x.val y.val)
    (h4 : ∀ x : Fin 16, (σ x).val < 4 ↔ x.val < 4)
    (h9 : ∀ x : Fin 16, (σ x).val < 9 ↔ x.val < 9) :
    ValidMate (fun x => σ (mate (σ.symm x))) := by
  have hFsymm : ∀ x y : Fin 16, adjFB (σ.symm x).val (σ.symm y).val = adjFB x.val y.val := by
    intro x y; simpa using (hF (σ.symm x) (σ.symm y)).symm
  have h4symm : ∀ x : Fin 16, (σ.symm x).val < 4 ↔ x.val < 4 := by
    intro x; simpa using (h4 (σ.symm x)).symm
  have h9symm : ∀ x : Fin 16, (σ.symm x).val < 9 ↔ x.val < 9 := by
    intro x; simpa using (h9 (σ.symm x)).symm
  have hinv' : Function.Involutive (fun x => σ (mate (σ.symm x))) := fun x => by
    dsimp only; rw [Equiv.symm_apply_apply, hm.invol, Equiv.apply_symm_apply]
  have hnf' : ∀ x, σ (mate (σ.symm x)) ≠ x := fun x h => by
    have := congrArg σ.symm h; simp only [Equiv.symm_apply_apply] at this
    exact hm.noFix (σ.symm x) this
  refine ⟨hinv', hnf', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    have := hF (σ.symm x) (mate (σ.symm x))
    rw [Equiv.apply_symm_apply] at this; rw [this, hm.noF]
  · intro x y hxy
    have h1 : adjFB (σ.symm x).val (σ.symm y).val = true := by rwa [hFsymm]
    have h2 := hm.noDist2 (σ.symm x) (σ.symm y) h1
    have h3 := hF (σ.symm y) (mate (σ.symm x))
    rw [Equiv.apply_symm_apply] at h3; rw [h3, h2]
  · intro x hx4 hx9 ⟨hm4, hm9⟩
    have hsx4 : 4 ≤ (σ.symm x).val := by
      by_contra hlt; exact absurd ((h4symm x).mp (by omega)) (by omega)
    have hsx9 : (σ.symm x).val < 9 := (h9symm x).mpr hx9
    have hsm4 : 4 ≤ (mate (σ.symm x)).val := by
      by_contra hlt; have := (h4 (mate (σ.symm x))).mpr (by omega); omega
    have hsm9 : (mate (σ.symm x)).val < 9 := (h9 (mate (σ.symm x))).mp hm9
    exact hm.noIntB (σ.symm x) hsx4 hsx9 ⟨hsm4, hsm9⟩
  · have hcard : (Finset.univ.filter (fun x : Fin 16 => 9 ≤ x.val ∧ (σ (mate (σ.symm x))).val < 9)).card =
        (Finset.univ.filter (fun x : Fin 16 => 9 ≤ x.val ∧ (mate x).val < 9)).card := by
      refine Finset.card_bij (fun x _ => σ.symm x) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        refine ⟨?_, (h9 (mate (σ.symm x))).mp hx.2⟩
        by_contra hlt; have := (h9symm x).mp (by omega); omega
      · intro x₁ _ x₂ _ h; exact σ.symm.injective h
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        refine ⟨σ y, ?_, σ.symm_apply_apply y⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
        refine ⟨?_, (h9 (mate y)).mpr hy.2⟩
        by_contra hlt; have := (h9 y).mp (by omega); omega
    rw [hcard]; exact hm.crossC5
  · intro P hPA hPB
    let Q : Fin 16 → Bool := fun x => P (σ x)
    have hQA : ∀ x : Fin 16, x.val < 4 → Q x = true := fun x hx => hPA (σ x) ((h4 x).mpr hx)
    have hQB : ∀ x : Fin 16, 4 ≤ x.val → x.val < 9 → Q x = false := fun x hx4 hx9 =>
      hPB (σ x) (by by_contra hlt; have := (h4 x).mp (by omega); omega) ((h9 x).mpr hx9)
    have hQcut := hm.noCutAB Q hQA hQB
    let fSym : Sym2 (Fin 16) → Sym2 (Fin 16) := Sym2.map σ
    have himg : fSym '' ({e0 : Sym2 (Fin 16) | ∃ u v : Fin 16,
        e0 = s(u, v) ∧ Q u = true ∧ Q v = false ∧ (mkGraphRaw mate hm.invol hm.noFix).Adj u v} :
        Set (Sym2 (Fin 16))) =
        ({e0 : Sym2 (Fin 16) | ∃ u v : Fin 16,
        e0 = s(u, v) ∧ P u = true ∧ P v = false ∧
        (mkGraphRaw (fun x => σ (mate (σ.symm x))) hinv' hnf').Adj u v} :
        Set (Sym2 (Fin 16))) := by
      ext e0
      simp only [Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨e1, ⟨u, v, rfl, hQu, hQv, hadj⟩, rfl⟩
        refine ⟨σ u, σ v, rfl, hQu, hQv, ?_⟩
        rcases hadj with hfb | hmt
        · exact Or.inl (by rw [hF u v]; exact hfb)
        · exact Or.inr (by simp [hmt])
      · rintro ⟨u, v, rfl, hPu, hPv, hadj⟩
        refine ⟨s(σ.symm u, σ.symm v), ⟨σ.symm u, σ.symm v, rfl, ?_, ?_, ?_⟩, ?_⟩
        · dsimp only [Q]; simpa using hPu
        · dsimp only [Q]; simpa using hPv
        · rcases hadj with hfb | hmt
          · exact Or.inl (by rw [hFsymm u v]; exact hfb)
          · exact Or.inr (by have := congrArg σ.symm hmt; simpa using this)
        · simp [fSym]
    rw [← himg, Set.ncard_image_of_injective _ (Sym2.map.injective σ.injective)]
    exact hQcut
  · classical
    rintro ⟨S, T, hS, hT, hST, hSe, hTe⟩
    apply hm.noCover
    let fSym : Sym2 (Fin 16) → Sym2 (Fin 16) := Sym2.map σ.symm
    have hadj_iff : ∀ u v : Fin 16,
        (adjFB u.val v.val = true ∨ mate u = v) ↔
        (adjFB (σ u).val (σ v).val = true ∨ σ (mate (σ.symm (σ u))) = σ v) := by
      intro u v; rw [hF u v, Equiv.symm_apply_apply]
      constructor
      · rintro (h | h); exact Or.inl h; exact Or.inr (congrArg σ h)
      · rintro (h | h); exact Or.inl h; exact Or.inr (σ.injective h)
    have hmem_edge : ∀ e : Sym2 (Fin 16),
        fSym e ∈ (mkGraphRaw mate hm.invol hm.noFix).edgeFinset ↔
          e ∈ (mkGraphRaw (fun x => σ (mate (σ.symm x))) hinv' hnf').edgeFinset := by
      intro e
      induction e using Sym2.ind with
      | _ u v =>
        simp only [fSym, Sym2.map_mk, SimpleGraph.mem_edgeFinset]
        change (adjFB (σ.symm u).val (σ.symm v).val = true ∨ mate (σ.symm u) = σ.symm v) ↔
          (adjFB u.val v.val = true ∨ σ (mate (σ.symm u)) = v)
        have := hadj_iff (σ.symm u) (σ.symm v); simpa using this
    have hcard_filt : ∀ (U : Finset (Sym2 (Fin 16))) (v : Fin 16),
        ((U.image fSym).filter (v ∈ ·)).card = (U.filter (σ v ∈ ·)).card := by
      intro U v
      refine Finset.card_bij (fun e _ => Sym2.map σ e) ?_ ?_ ?_
      · intro e he
        simp only [Finset.mem_filter, Finset.mem_image] at he ⊢
        rcases he with ⟨⟨e', he', rfl⟩, hv⟩
        have hcomp : Sym2.map σ (fSym e') = e' := by
          induction e' using Sym2.ind with | _ u w => simp [fSym]
        rw [hcomp]; refine ⟨he', ?_⟩
        induction e' using Sym2.ind with
        | _ u w =>
          simp only [fSym, Sym2.map_mk, Sym2.mem_iff] at hv ⊢
          rcases hv with rfl | rfl
          · exact Or.inl (by simp)
          · exact Or.inr (by simp)
      · intro e₁ _ e₂ _ h; exact Sym2.map.injective σ.injective h
      · intro e he
        simp only [Finset.mem_filter] at he
        refine ⟨fSym e, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_image]
          refine ⟨⟨e, he.1, rfl⟩, ?_⟩
          induction e using Sym2.ind with
          | _ u w =>
            simp only [fSym, Sym2.map_mk, Sym2.mem_iff] at he ⊢
            rcases he.2 with h | h
            · exact Or.inl (by rw [← h]; simp)
            · exact Or.inr (by rw [← h]; simp)
        · induction e using Sym2.ind with | _ u w => simp [fSym]
    refine ⟨S.image fSym, T.image fSym, ?_, ?_, ?_, ?_, ?_⟩
    · intro e he; rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩; exact (hmem_edge e').mpr (hS he')
    · intro e he; rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩; exact (hmem_edge e').mpr (hT he')
    · ext e; simp only [Finset.mem_union, Finset.mem_image]
      constructor
      · rintro (⟨e', he', rfl⟩ | ⟨e', he', rfl⟩)
        · exact (hmem_edge e').mpr (hS he')
        · exact (hmem_edge e').mpr (hT he')
      · intro he
        let e' := Sym2.map σ e
        have hfe' : fSym e' = e := by induction e using Sym2.ind with | _ u w => simp [e', fSym]
        have he'G : e' ∈ S ∪ T := by rw [hST]; rw [← hfe'] at he; exact (hmem_edge e').mp he
        rcases Finset.mem_union.mp he'G with h1 | h2
        · exact Or.inl ⟨e', h1, hfe'⟩
        · exact Or.inr ⟨e', h2, hfe'⟩
    · intro v; rw [hcard_filt S v]; exact hSe (σ v)
    · intro v; rw [hcard_filt T v]; exact hTe (σ v)

lemma validMate_AB_bounds {mate : Fin 16 → Fin 16} (hm : ValidMate mate) :
    let AB := Finset.univ.filter (fun x : Fin 16 => x.val < 4 ∧ 4 ≤ (mate x).val ∧ (mate x).val < 9)
    1 ≤ AB.card ∧ AB.card ≤ 2 := by
  let AB := Finset.univ.filter (fun x : Fin 16 => x.val < 4 ∧ 4 ≤ (mate x).val ∧ (mate x).val < 9)
  let AC := Finset.univ.filter (fun x : Fin 16 => x.val < 4 ∧ 9 ≤ (mate x).val)
  let BA := Finset.univ.filter (fun x : Fin 16 => 4 ≤ x.val ∧ x.val < 9 ∧ (mate x).val < 4)
  let BC := Finset.univ.filter (fun x : Fin 16 => 4 ≤ x.val ∧ x.val < 9 ∧ 9 ≤ (mate x).val)
  let CA := Finset.univ.filter (fun x : Fin 16 => 9 ≤ x.val ∧ (mate x).val < 4)
  let CB := Finset.univ.filter (fun x : Fin 16 => 9 ≤ x.val ∧ 4 ≤ (mate x).val ∧ (mate x).val < 9)
  let Aset := Finset.univ.filter (fun x : Fin 16 => x.val < 4)
  let Bset := Finset.univ.filter (fun x : Fin 16 => 4 ≤ x.val ∧ x.val < 9)
  let Cset := Finset.univ.filter (fun x : Fin 16 => 9 ≤ x.val)
  let crossC := Finset.univ.filter (fun x : Fin 16 => 9 ≤ x.val ∧ (mate x).val < 9)
  have hAcard : Aset.card = 4 := by decide
  have hBcard : Bset.card = 5 := by decide
  have hCcard : Cset.card = 7 := by decide
  have hA_sum : AB.card + AC.card = 4 := by
    have hd : Disjoint AB AC := Finset.disjoint_left.mpr fun x h1 h2 => by
      simp only [AB, AC, Finset.mem_filter] at h1 h2; omega
    have hu : AB ∪ AC = Aset := by
      ext x; simp only [AB, AC, Aset, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hx; have := hm.noIntA x hx; omega
    rw [← Finset.card_union_of_disjoint hd, hu, hAcard]
  have hB_sum : BA.card + BC.card = 5 := by
    have hd : Disjoint BA BC := Finset.disjoint_left.mpr fun x h1 h2 => by
      simp only [BA, BC, Finset.mem_filter] at h1 h2; omega
    have hu : BA ∪ BC = Bset := by
      ext x; simp only [BA, BC, Bset, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨h1, h2, _⟩ | ⟨h1, h2, _⟩) <;> exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; have := hm.noIntB x h1 h2; omega
    rw [← Finset.card_union_of_disjoint hd, hu, hBcard]
  have hC_sum : CA.card + CB.card = crossC.card := by
    have hd : Disjoint CA CB := Finset.disjoint_left.mpr fun x h1 h2 => by
      simp only [CA, CB, Finset.mem_filter] at h1 h2; omega
    have hu : CA ∪ CB = crossC := by
      ext x; simp only [CA, CB, crossC, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    rw [← Finset.card_union_of_disjoint hd, hu]
  have hC_le : crossC.card ≤ 7 := by
    rw [← hCcard]
    refine Finset.card_le_card fun x hx => ?_
    simp only [crossC, Cset, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hx.1
  have hAB_BA : AB.card = BA.card := by
    refine Finset.card_bij (fun x _ => mate x) ?_ (fun _ _ _ _ h => hm.invol.injective h) ?_
    · intro x hx
      simp only [AB, BA, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact ⟨hx.2.1, hx.2.2, by rw [hm.invol x]; exact hx.1⟩
    · intro y hy
      simp only [BA, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine ⟨mate y, ?_, hm.invol y⟩
      simp only [AB, Finset.mem_filter, Finset.mem_univ, true_and, hm.invol y]
      exact ⟨hy.2.2, hy.1, hy.2.1⟩
  have hAC_CA : AC.card = CA.card := by
    refine Finset.card_bij (fun x _ => mate x) ?_ (fun _ _ _ _ h => hm.invol.injective h) ?_
    · intro x hx
      simp only [AC, CA, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact ⟨hx.2, by rw [hm.invol x]; exact hx.1⟩
    · intro y hy
      simp only [CA, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine ⟨mate y, ?_, hm.invol y⟩
      simp only [AC, Finset.mem_filter, Finset.mem_univ, true_and, hm.invol y]
      exact ⟨hy.2, hy.1⟩
  have hBC_CB : BC.card = CB.card := by
    refine Finset.card_bij (fun x _ => mate x) ?_ (fun _ _ _ _ h => hm.invol.injective h) ?_
    · intro x hx
      simp only [BC, CB, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact ⟨hx.2.2, by rw [hm.invol x]; exact hx.1, by rw [hm.invol x]; exact hx.2.1⟩
    · intro y hy
      simp only [CB, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine ⟨mate y, ?_, hm.invol y⟩
      simp only [BC, Finset.mem_filter, Finset.mem_univ, true_and, hm.invol y]
      exact ⟨hy.2.1, hy.2.2, hy.1⟩
  have hC5 : 5 ≤ crossC.card := hm.crossC5
  change 1 ≤ AB.card ∧ AB.card ≤ 2
  omega

lemma validMate_false {mate : Fin 16 → Fin 16} (hm : ValidMate mate) : False := by
  have hAB1 := (validMate_AB_bounds hm).1
  have hAB_ne : (Finset.univ.filter (fun x : Fin 16 => x.val < 4 ∧ 4 ≤ (mate x).val ∧ (mate x).val < 9)).Nonempty :=
    Finset.card_pos.mp (by omega)
  obtain ⟨x0, hx0⟩ := hAB_ne
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx0
  rcases hx0 with ⟨hx0_4, hmx0_4, hmx0_9⟩
  let r : Fin 4 := ⟨(4 - x0.val) % 4, Nat.mod_lt _ (by omega)⟩
  let s : Fin 5 := ⟨(5 - ((mate x0).val - 4)) % 5, Nat.mod_lt _ (by omega)⟩
  let σA : Fin 16 ≃ Fin 16 := Equiv.ofBijective (rotA r) (Finite.injective_iff_bijective.mp (rotA_props r).1)
  let σB : Fin 16 ≃ Fin 16 := Equiv.ofBijective (rotB s) (Finite.injective_iff_bijective.mp (rotB_props s).1)
  let mA := fun x => σA (mate (σA.symm x))
  have hmA : ValidMate mA := validMate_conj hm σA (rotA_props r).2.1 (rotA_props r).2.2.1 (rotA_props r).2.2.2
  let m1 := fun x => σB (mA (σB.symm x))
  have hm1 : ValidMate m1 := validMate_conj hmA σB (rotB_props s).2.1 (rotB_props s).2.2.1 (rotB_props s).2.2.2
  have hm1_0 : m1 0 = 4 := by
    have hσA_x0 : σA x0 = 0 := by
      apply Fin.ext; change (rotA r x0).val = 0
      unfold rotA; rw [dif_pos hx0_4]; dsimp only [r]; omega
    have hσB_0 : σB 0 = 0 := by
      apply Fin.ext; change (rotB s 0).val = 0; unfold rotB; simp
    have hσA_mx0 : σA (mate x0) = mate x0 := by
      apply Fin.ext; change (rotA r (mate x0)).val = (mate x0).val
      unfold rotA; rw [dif_neg (by omega)]
    have hσB_mx0 : σB (mate x0) = 4 := by
      apply Fin.ext; change (rotB s (mate x0)).val = 4
      unfold rotB; rw [dif_neg (by omega), dif_pos hmx0_9]
      dsimp only [s]; omega
    have h1 : σB.symm 0 = 0 := σB.symm_apply_eq.mpr hσB_0.symm
    have h2 : σA.symm 0 = x0 := σA.symm_apply_eq.mpr hσA_x0.symm
    dsimp only [m1, mA]
    rw [h1, h2, hσA_mx0, hσB_mx0]
  have h1or2 : 9 ≤ (m1 1).val ∨ 9 ≤ (m1 2).val := by
    by_contra hlt
    push Not at hlt
    have hAB2 := (validMate_AB_bounds hm1).2
    have hsub : ({(0 : Fin 16), 1, 2} : Finset (Fin 16)) ⊆
        Finset.univ.filter (fun x : Fin 16 => x.val < 4 ∧ 4 ≤ (m1 x).val ∧ (m1 x).val < 9) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hx with rfl | rfl | rfl
      · rw [hm1_0]; decide
      · exact ⟨by decide, hm1.noIntA 1 (by decide), hlt.1⟩
      · exact ⟨by decide, hm1.noIntA 2 (by decide), hlt.2⟩
    have hcard3 : ({(0 : Fin 16), 1, 2} : Finset (Fin 16)).card = 3 := by decide
    have hle := Finset.card_le_card hsub
    omega
  rcases h1or2 with hm1_1 | hm1_2
  · let t : Fin 7 := ⟨(7 - ((m1 1).val - 9)) % 7, Nat.mod_lt _ (by omega)⟩
    let σC : Fin 16 ≃ Fin 16 := Equiv.ofBijective (rotC t) (Finite.injective_iff_bijective.mp (rotC_props t).1)
    let m2 := fun x => σC (m1 (σC.symm x))
    have hm2 : ValidMate m2 := validMate_conj hm1 σC (rotC_props t).2.1 (rotC_props t).2.2.1 (rotC_props t).2.2.2
    have hm2_0 : m2 0 = 4 := by
      have h0 : σC 0 = 0 := by apply Fin.ext; change (rotC t 0).val = 0; unfold rotC; simp
      have h4 : σC 4 = 4 := by apply Fin.ext; change (rotC t 4).val = 4; unfold rotC; simp
      have h0s : σC.symm 0 = 0 := σC.symm_apply_eq.mpr h0.symm
      dsimp only [m2]; rw [h0s, hm1_0, h4]
    have hm2_1 : m2 1 = 9 := by
      have h1 : σC 1 = 1 := by apply Fin.ext; change (rotC t 1).val = 1; unfold rotC; simp
      have h1s : σC.symm 1 = 1 := σC.symm_apply_eq.mpr h1.symm
      have hm1_9 : σC (m1 1) = 9 := by
        apply Fin.ext; change (rotC t (m1 1)).val = 9
        unfold rotC; rw [dif_neg (by omega)]; dsimp only [t]
        have := (m1 1).isLt; omega
      dsimp only [m2]; rw [h1s, hm1_9]
    have hag1 := agrees_setPair_raw hm2.invol hm2.noFix (agrees_m0 hm2 hm2_0) 1
    rw [hm2_1] at hag1
    exact checkCert_sound hm2 cert1 (setPair m0 1 9) hag1 cert_valid_1
  · let t : Fin 7 := ⟨(7 - ((m1 2).val - 9)) % 7, Nat.mod_lt _ (by omega)⟩
    let σC : Fin 16 ≃ Fin 16 := Equiv.ofBijective (rotC t) (Finite.injective_iff_bijective.mp (rotC_props t).1)
    let m2 := fun x => σC (m1 (σC.symm x))
    have hm2 : ValidMate m2 := validMate_conj hm1 σC (rotC_props t).2.1 (rotC_props t).2.2.1 (rotC_props t).2.2.2
    have hm2_0 : m2 0 = 4 := by
      have h0 : σC 0 = 0 := by apply Fin.ext; change (rotC t 0).val = 0; unfold rotC; simp
      have h4 : σC 4 = 4 := by apply Fin.ext; change (rotC t 4).val = 4; unfold rotC; simp
      have h0s : σC.symm 0 = 0 := σC.symm_apply_eq.mpr h0.symm
      dsimp only [m2]; rw [h0s, hm1_0, h4]
    have hm2_2 : m2 2 = 9 := by
      have h2 : σC 2 = 2 := by apply Fin.ext; change (rotC t 2).val = 2; unfold rotC; simp
      have h2s : σC.symm 2 = 2 := σC.symm_apply_eq.mpr h2.symm
      have hm2_9 : σC (m1 2) = 9 := by
        apply Fin.ext; change (rotC t (m1 2)).val = 9
        unfold rotC; rw [dif_neg (by omega)]; dsimp only [t]
        have := (m1 2).isLt; omega
      dsimp only [m2]; rw [h2s, hm2_9]
    have hag2 := agrees_setPair_raw hm2.invol hm2.noFix (agrees_m0 hm2 hm2_0) 2
    rw [hm2_2] at hag2
    exact checkCert_sound hm2 cert2 (setPair m0 2 9) hag2 cert_valid_2

theorem refute {V : Type} [Fintype V] [DecidableEq V]
    (G F : SimpleGraph V) [DecidableRel G.Adj]
    (mate : V → V) {a1 a2 a3 : V} (c1 : F.Walk a1 a1) (c2 : F.Walk a2 a2) (c3 : F.Walk a3 a3)
    (hc1 : c1.IsCycle) (hc2 : c2.IsCycle) (hc3 : c3.IsCycle)
    (hl1 : c1.length = 4) (hl2 : c2.length = 5) (hl3 : c3.length = 7)
    (hdisj12 : Disjoint c1.toSubgraph.verts c2.toSubgraph.verts)
    (hdisj13 : Disjoint c1.toSubgraph.verts c3.toSubgraph.verts)
    (hdisj23 : Disjoint c2.toSubgraph.verts c3.toSubgraph.verts)
    (hcover : ∀ v : V, v ∈ c1.toSubgraph.verts ∨ v ∈ c2.toSubgraph.verts ∨ v ∈ c3.toSubgraph.verts)
    (hF : ∀ v, (F.neighborSet v).ncard = 2)
    (hm : Function.Involutive mate) (hn : ∀ v, mate v ≠ v)
    (hsep : ∀ v, ¬ F.Adj v (mate v)) (ha : ∀ u v, G.Adj u v ↔ F.Adj u v ∨ mate u = v)
    (htri : G.CliqueFree 3)
    (hcut : ∀ L : Set V,
      (∃ a, ∃ p : G.Walk a a, p.IsCycle ∧ p.toSubgraph.verts ⊆ L) →
      (∃ a, ∃ p : G.Walk a a, p.IsCycle ∧ p.toSubgraph.verts ⊆ Lᶜ) →
      4 ≤ ({f : Sym2 V | ∃ a b, f = s(a, b) ∧ a ∈ L ∧ b ∉ L ∧ G.Adj a b} : Set (Sym2 V)).ncard)
    (hNp : ¬ ∃ S T : Finset (Sym2 V), S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧
      S ∪ T = G.edgeFinset ∧ (∀ v, Even (S.filter (v ∈ ·)).card) ∧ (∀ v, Even (T.filter (v ∈ ·)).card)) :
    False := by
  classical
  let eFun : Fin 16 → V := fun x =>
    if x.val < 4 then c1.getVert x.val
    else if x.val < 9 then c2.getVert (x.val - 4)
    else c3.getVert (x.val - 9)
  have heFun_mem1 : ∀ x : Fin 16, x.val < 4 → eFun x ∈ c1.toSubgraph.verts := by
    intro x hx; dsimp only [eFun]; rw [if_pos hx]
    exact (mem_cycle_verts_iff hc1 _).mpr ⟨x.val, by omega, rfl⟩
  have heFun_mem2 : ∀ x : Fin 16, 4 ≤ x.val → x.val < 9 → eFun x ∈ c2.toSubgraph.verts := by
    intro x hx1 hx2; dsimp only [eFun]; rw [if_neg (by omega), if_pos hx2]
    exact (mem_cycle_verts_iff hc2 _).mpr ⟨x.val - 4, by omega, rfl⟩
  have heFun_mem3 : ∀ x : Fin 16, 9 ≤ x.val → eFun x ∈ c3.toSubgraph.verts := by
    intro x hx; dsimp only [eFun]; rw [if_neg (by omega), if_neg (by omega)]
    exact (mem_cycle_verts_iff hc3 _).mpr ⟨x.val - 9, by omega, rfl⟩
  have heInj : Function.Injective eFun := by
    intro x y hxy
    by_cases hx4 : x.val < 4
    · by_cases hy4 : y.val < 4
      · dsimp only [eFun] at hxy; rw [if_pos hx4, if_pos hy4] at hxy
        exact Fin.ext (cycle_getVert_inj hc1 (by omega) (by omega) hxy)
      · by_cases hy9 : y.val < 9
        · exfalso; have h1 := heFun_mem1 x hx4; have h2 := heFun_mem2 y (by omega) hy9
          rw [hxy] at h1; exact Set.disjoint_left.mp hdisj12 h1 h2
        · exfalso; have h1 := heFun_mem1 x hx4; have h2 := heFun_mem3 y (by omega)
          rw [hxy] at h1; exact Set.disjoint_left.mp hdisj13 h1 h2
    · by_cases hx9 : x.val < 9
      · by_cases hy4 : y.val < 4
        · exfalso; have h1 := heFun_mem1 y hy4; have h2 := heFun_mem2 x (by omega) hx9
          rw [← hxy] at h1; exact Set.disjoint_left.mp hdisj12 h1 h2
        · by_cases hy9 : y.val < 9
          · dsimp only [eFun] at hxy
            rw [if_neg hx4, if_pos hx9, if_neg hy4, if_pos hy9] at hxy
            have hsub := cycle_getVert_inj hc2 (by omega) (by omega) hxy
            exact Fin.ext (by omega)
          · exfalso; have h1 := heFun_mem2 x (by omega) hx9; have h2 := heFun_mem3 y (by omega)
            rw [hxy] at h1; exact Set.disjoint_left.mp hdisj23 h1 h2
      · by_cases hy4 : y.val < 4
        · exfalso; have h1 := heFun_mem1 y hy4; have h2 := heFun_mem3 x (by omega)
          rw [← hxy] at h1; exact Set.disjoint_left.mp hdisj13 h1 h2
        · by_cases hy9 : y.val < 9
          · exfalso; have h1 := heFun_mem2 y (by omega) hy9; have h2 := heFun_mem3 x (by omega)
            rw [← hxy] at h1; exact Set.disjoint_left.mp hdisj23 h1 h2
          · dsimp only [eFun] at hxy
            rw [if_neg hx4, if_neg hx9, if_neg hy4, if_neg hy9] at hxy
            have hsub := cycle_getVert_inj hc3 (by omega) (by omega) hxy
            exact Fin.ext (by omega)
  have heSurj : Function.Surjective eFun := by
    intro v
    rcases hcover v with hv1 | hv2 | hv3
    · obtain ⟨i, hi, rfl⟩ := (mem_cycle_verts_iff hc1 v).mp hv1
      refine ⟨⟨i, by omega⟩, ?_⟩; dsimp only [eFun]; rw [if_pos (by omega)]
    · obtain ⟨j, hj, rfl⟩ := (mem_cycle_verts_iff hc2 v).mp hv2
      refine ⟨⟨4 + j, by omega⟩, ?_⟩; dsimp only [eFun]; rw [if_neg (by omega), if_pos (by omega)]; simp
    · obtain ⟨k, hk, rfl⟩ := (mem_cycle_verts_iff hc3 v).mp hv3
      refine ⟨⟨9 + k, by omega⟩, ?_⟩; dsimp only [eFun]; rw [if_neg (by omega), if_neg (by omega)]; simp
  let e : Fin 16 ≃ V := Equiv.ofBijective eFun ⟨heInj, heSurj⟩
  have hF_fwd : ∀ x : Fin 16, F.Adj (e x) (e ⟨nextF x.val, nextF_ltN x.isLt⟩) := by
    intro x
    change F.Adj (eFun x) (eFun ⟨nextF x.val, nextF_ltN x.isLt⟩)
    by_cases hx4 : x.val < 4
    · have hnx : nextF x.val < 4 := by simp only [nextF, Nat.blt_eq, beq_iff_eq]; split_ifs <;> omega
      dsimp only [eFun]; rw [if_pos hx4, if_pos hnx]
      have hmod : nextF x.val = (x.val + 1) % c1.length := by
        rw [hl1]; simp only [nextF, Nat.blt_eq, beq_iff_eq]; split_ifs <;> omega
      rw [hmod]; exact cycle_adj_succ (by omega)
    · by_cases hx9 : x.val < 9
      · have hnx4 : ¬ (nextF x.val < 4) := by simp only [nextF, Nat.blt_eq, beq_iff_eq]; split_ifs <;> omega
        have hnx9 : nextF x.val < 9 := by simp only [nextF, Nat.blt_eq, beq_iff_eq]; split_ifs <;> omega
        dsimp only [eFun]; rw [if_neg hx4, if_pos hx9, if_neg hnx4, if_pos hnx9]
        have hmod : nextF x.val - 4 = ((x.val - 4) + 1) % c2.length := by
          rw [hl2]; simp only [nextF, Nat.blt_eq, beq_iff_eq]; split_ifs <;> omega
        rw [hmod]; exact cycle_adj_succ (by omega)
      · have hnx4 : ¬ (nextF x.val < 4) := by simp only [nextF, Nat.blt_eq, beq_iff_eq]; split_ifs <;> omega
        have hnx9 : ¬ (nextF x.val < 9) := by simp only [nextF, Nat.blt_eq, beq_iff_eq]; split_ifs <;> omega
        dsimp only [eFun]; rw [if_neg hx4, if_neg hx9, if_neg hnx4, if_neg hnx9]
        have hmod : nextF x.val - 9 = ((x.val - 9) + 1) % c3.length := by
          rw [hl3]; simp only [nextF, Nat.blt_eq, beq_iff_eq]; split_ifs <;> omega
        rw [hmod]; exact cycle_adj_succ (by omega)
  have hF_bwd : ∀ x : Fin 16, F.Adj (e x) (e ⟨prevF x.val, prevF_ltN x.isLt⟩) := by
    intro x
    have hpn : nextF (prevF x.val) = x.val := nextF_prevF x
    have h := hF_fwd ⟨prevF x.val, prevF_ltN x.isLt⟩
    have heq : (⟨nextF (prevF x.val), nextF_ltN (prevF_ltN x.isLt)⟩ : Fin 16) = x := Fin.ext hpn
    rw [heq] at h; exact h.symm
  have hF_iff : ∀ x y : Fin 16, F.Adj (e x) (e y) ↔ adjFB x.val y.val = true := by
    intro x y
    let p : Fin 16 := ⟨prevF x.val, prevF_ltN x.isLt⟩
    let q : Fin 16 := ⟨nextF x.val, nextF_ltN x.isLt⟩
    have hpq : e p ≠ e q := fun h => prevF_ne_nextF x (congrArg Fin.val (e.injective h))
    have hpair_sub : ({e p, e q} : Set V) ⊆ F.neighborSet (e x) := by
      intro w hw
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl
      · exact hF_bwd x
      · exact hF_fwd x
    have hpair_ncard : ({e p, e q} : Set V).ncard = 2 := Set.ncard_pair hpq
    have hnbr_eq : ({e p, e q} : Set V) = F.neighborSet (e x) :=
      Set.eq_of_subset_of_ncard_le hpair_sub (by rw [hpair_ncard, hF (e x)]) (Set.toFinite _)
    constructor
    · intro hadj
      have hmem : e y ∈ ({e p, e q} : Set V) := hnbr_eq.symm ▸ hadj
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      rcases hmem with h1 | h2
      · have hy : y = p := e.injective h1; rw [hy]; exact prevF_adjFB x
      · have hy : y = q := e.injective h2; rw [hy]; exact nextF_adjFB x
    · intro hadj
      unfold adjFB at hadj
      simp only [Bool.or_eq_true, beq_iff_eq] at hadj
      rcases hadj with h1 | h2
      · have hy : y = p := Fin.ext h1; rw [hy]; exact hF_bwd x
      · have hy : y = q := Fin.ext h2; rw [hy]; exact hF_fwd x
  let m : Fin 16 → Fin 16 := fun x => e.symm (mate (e x))
  have hm_invol : Function.Involutive m := fun x => by
    dsimp only [m]; rw [Equiv.apply_symm_apply, hm, Equiv.symm_apply_apply]
  have hm_noFix : ∀ x, m x ≠ x := fun x h => by
    have := congrArg e h; simp only [m, Equiv.apply_symm_apply] at this; exact hn (e x) this
  have hm_noF : ∀ x, adjFB x.val (m x).val = false := by
    intro x; by_contra h
    have ht : adjFB x.val (m x).val = true := Bool.eq_true_of_not_eq_false h
    have hf := (hF_iff x (m x)).mpr ht
    simp only [m, Equiv.apply_symm_apply] at hf; exact hsep (e x) hf
  have hm_noDist2 : ∀ x y : Fin 16, adjFB x.val y.val = true → adjFB y.val (m x).val = false := by
    intro x y hxy; by_contra h
    have hyz : adjFB y.val (m x).val = true := Bool.eq_true_of_not_eq_false h
    have hGxy : G.Adj (e x) (e y) := (ha _ _).mpr (Or.inl ((hF_iff x y).mpr hxy))
    have hGyz : G.Adj (e y) (e (m x)) := (ha _ _).mpr (Or.inl ((hF_iff y (m x)).mpr hyz))
    have hGxz : G.Adj (e x) (e (m x)) := (ha _ _).mpr (Or.inr (by simp [m]))
    have hne_xy : e x ≠ e y := hGxy.ne
    have hne_yz : e y ≠ e (m x) := hGyz.ne
    have hne_xz : e x ≠ e (m x) := hGxz.ne
    apply htri ({e x, e y, e (m x)} : Finset V)
    refine ⟨?_, ?_⟩
    · intro u hu v hv huv
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
      · exact absurd rfl huv
      · exact hGxy
      · exact hGxz
      · exact hGxy.symm
      · exact absurd rfl huv
      · exact hGyz
      · exact hGxz.symm
      · exact hGyz.symm
      · exact absurd rfl huv
    · rw [Finset.card_insert_of_notMem (by simp [hne_xy, hne_xz]), Finset.card_pair hne_yz]
  have hFtoG : F ≤ G := fun u v h => (ha u v).mpr (Or.inl h)
  have hm_noIntB : ∀ x : Fin 16, 4 ≤ x.val → x.val < 9 → ¬ (4 ≤ (m x).val ∧ (m x).val < 9) := by
    let L : Set V := c2.toSubgraph.verts
    have hPL : ∃ u0, ∃ p : G.Walk u0 u0, p.IsCycle ∧ p.toSubgraph.verts ⊆ L := by
      refine ⟨a2, c2.mapLe hFtoG, hc2.mapLe hFtoG, ?_⟩
      intro v hv
      rw [SimpleGraph.Walk.mem_verts_toSubgraph, SimpleGraph.Walk.mapLe,
        SimpleGraph.Walk.support_map] at hv
      rcases List.mem_map.mp hv with ⟨w, hw, rfl⟩
      exact (SimpleGraph.Walk.mem_verts_toSubgraph c2).mpr hw
    have hPLc : ∃ u0, ∃ p : G.Walk u0 u0, p.IsCycle ∧ p.toSubgraph.verts ⊆ Lᶜ := by
      refine ⟨a1, c1.mapLe hFtoG, hc1.mapLe hFtoG, ?_⟩
      intro v hv
      rw [SimpleGraph.Walk.mem_verts_toSubgraph, SimpleGraph.Walk.mapLe,
        SimpleGraph.Walk.support_map] at hv
      rcases List.mem_map.mp hv with ⟨w, hw, rfl⟩
      exact Set.disjoint_left.mp hdisj12 ((SimpleGraph.Walk.mem_verts_toSubgraph c1).mpr hw)
    have hcut4 := hcut L hPL hPLc
    let crossB : Finset (Fin 16) :=
      Finset.univ.filter (fun x : Fin 16 => 4 ≤ x.val ∧ x.val < 9 ∧ ¬ (4 ≤ (m x).val ∧ (m x).val < 9))
    have hcut_eq : ({e0 : Sym2 V | ∃ u v, e0 = s(u, v) ∧ u ∈ L ∧ v ∉ L ∧ G.Adj u v} : Set (Sym2 V)) =
        ((crossB.image (fun x => s(e x, e (m x))) : Finset (Sym2 V)) : Set (Sym2 V)) := by
      ext e0
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_image, crossB,
        Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨u, v, rfl, haL, hbL, hab⟩
        let x := e.symm u; let y := e.symm v
        have hxB : 4 ≤ x.val ∧ x.val < 9 := by
          by_contra h
          by_cases h4 : x.val < 4
          · have h1 := heFun_mem1 x h4; have heq : eFun x = u := e.apply_symm_apply u
            rw [heq] at h1; exact Set.disjoint_left.mp hdisj12 h1 haL
          · have h3 := heFun_mem3 x (by omega); have heq : eFun x = u := e.apply_symm_apply u
            rw [heq] at h3; exact Set.disjoint_left.mp hdisj23 haL h3
        have hyB : ¬ (4 ≤ y.val ∧ y.val < 9) := by
          rintro ⟨h1, h2⟩
          have hm2 := heFun_mem2 y h1 h2; have heq : eFun y = v := e.apply_symm_apply v
          rw [heq] at hm2; exact hbL hm2
        have hnotF : ¬ F.Adj u v := by
          intro hf
          have hfb : adjFB x.val y.val = true := by
            have := (hF_iff x y).mp; simp only [x, y, Equiv.apply_symm_apply] at this; exact this hf
          have hno : ∀ u0 v0 : Fin 16, 4 ≤ u0.val → u0.val < 9 → ¬ (4 ≤ v0.val ∧ v0.val < 9) → adjFB u0.val v0.val = false := by decide
          rw [hno x y hxB.1 hxB.2 hyB] at hfb; cases hfb
        have hmate : mate u = v := by
          rcases (ha u v).mp hab with hf | hmt
          · exact absurd hf hnotF
          · exact hmt
        have hmx : m x = y := by dsimp only [m, x, y]; rw [Equiv.apply_symm_apply, hmate]
        refine ⟨x, ⟨hxB.1, hxB.2, by rw [hmx]; exact hyB⟩, ?_⟩
        simp [x, y, hmx]
      · rintro ⟨x, ⟨hx1, hx2, hmx⟩, rfl⟩
        refine ⟨e x, e (m x), rfl, heFun_mem2 x hx1 hx2, ?_, (ha _ _).mpr (Or.inr (by simp [m]))⟩
        intro hmem
        by_cases h4 : (m x).val < 4
        · exact Set.disjoint_left.mp hdisj12 (heFun_mem1 (m x) h4) hmem
        · exact Set.disjoint_left.mp hdisj23 hmem (heFun_mem3 (m x) (by omega))
    have h4le : 4 ≤ crossB.card := by
      rw [hcut_eq, Set.ncard_coe_finset] at hcut4
      exact le_trans hcut4 Finset.card_image_le
    let BB := Finset.univ.filter (fun x : Fin 16 => 4 ≤ x.val ∧ x.val < 9)
    let intB := Finset.univ.filter (fun x : Fin 16 => 4 ≤ x.val ∧ x.val < 9 ∧ 4 ≤ (m x).val ∧ (m x).val < 9)
    have hBB_card : BB.card = 5 := by decide
    have hpart : intB.card + crossB.card = BB.card := by
      have hdisjB : Disjoint intB crossB :=
        Finset.disjoint_left.mpr fun x h1 h2 => by
          simp only [intB, crossB, Finset.mem_filter] at h1 h2; omega
      have hunion : intB ∪ crossB = BB := by
        ext x
        simp only [intB, crossB, BB, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      rw [← Finset.card_union_of_disjoint hdisjB, hunion]
    have hint_even : Even intB.card := by
      refine even_card_of_invol_filter intB m hm_invol hm_noFix ?_
      intro x hx
      simp only [intB, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact ⟨hx.2.2.1, hx.2.2.2, by rw [hm_invol x]; exact hx.1, by rw [hm_invol x]; exact hx.2.1⟩
    rcases hint_even with ⟨r, hr⟩
    have hint0 : intB.card = 0 := by omega
    intro x hx1 hx2 hmx
    have hxmem : x ∈ intB := by
      simp only [intB, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hx1, hx2, hmx.1, hmx.2⟩
    have hpos := Finset.card_pos.mpr ⟨x, hxmem⟩
    omega
  have hm_crossC5 : 5 ≤ (Finset.univ.filter (fun x : Fin 16 => 9 ≤ x.val ∧ (m x).val < 9)).card := by
    let L : Set V := c3.toSubgraph.verts
    have hPL : ∃ u0, ∃ p : G.Walk u0 u0, p.IsCycle ∧ p.toSubgraph.verts ⊆ L := by
      refine ⟨a3, c3.mapLe hFtoG, hc3.mapLe hFtoG, ?_⟩
      intro v hv
      rw [SimpleGraph.Walk.mem_verts_toSubgraph, SimpleGraph.Walk.mapLe,
        SimpleGraph.Walk.support_map] at hv
      rcases List.mem_map.mp hv with ⟨w, hw, rfl⟩
      exact (SimpleGraph.Walk.mem_verts_toSubgraph c3).mpr hw
    have hPLc : ∃ u0, ∃ p : G.Walk u0 u0, p.IsCycle ∧ p.toSubgraph.verts ⊆ Lᶜ := by
      refine ⟨a1, c1.mapLe hFtoG, hc1.mapLe hFtoG, ?_⟩
      intro v hv
      rw [SimpleGraph.Walk.mem_verts_toSubgraph, SimpleGraph.Walk.mapLe,
        SimpleGraph.Walk.support_map] at hv
      rcases List.mem_map.mp hv with ⟨w, hw, rfl⟩
      exact Set.disjoint_left.mp hdisj13 ((SimpleGraph.Walk.mem_verts_toSubgraph c1).mpr hw)
    have hcut4 := hcut L hPL hPLc
    let crossC : Finset (Fin 16) := Finset.univ.filter (fun x : Fin 16 => 9 ≤ x.val ∧ (m x).val < 9)
    have hcut_eq : ({e0 : Sym2 V | ∃ u v, e0 = s(u, v) ∧ u ∈ L ∧ v ∉ L ∧ G.Adj u v} : Set (Sym2 V)) =
        ((crossC.image (fun x => s(e x, e (m x))) : Finset (Sym2 V)) : Set (Sym2 V)) := by
      ext e0
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_image, crossC,
        Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨u, v, rfl, haL, hbL, hab⟩
        let x := e.symm u; let y := e.symm v
        have hxC : 9 ≤ x.val := by
          by_contra h
          by_cases h4 : x.val < 4
          · have h1 := heFun_mem1 x h4; have heq : eFun x = u := e.apply_symm_apply u
            rw [heq] at h1; exact Set.disjoint_left.mp hdisj13 h1 haL
          · have h2 := heFun_mem2 x (by omega) (by omega); have heq : eFun x = u := e.apply_symm_apply u
            rw [heq] at h2; exact Set.disjoint_left.mp hdisj23 h2 haL
        have hyC : y.val < 9 := by
          by_contra h
          have h3 := heFun_mem3 y (by omega); have heq : eFun y = v := e.apply_symm_apply v
          rw [heq] at h3; exact hbL h3
        have hnotF : ¬ F.Adj u v := by
          intro hf
          have hfb : adjFB x.val y.val = true := by
            have := (hF_iff x y).mp; simp only [x, y, Equiv.apply_symm_apply] at this; exact this hf
          have hno : ∀ u0 v0 : Fin 16, 9 ≤ u0.val → v0.val < 9 → adjFB u0.val v0.val = false := by decide
          rw [hno x y hxC hyC] at hfb; cases hfb
        have hmate : mate u = v := by
          rcases (ha u v).mp hab with hf | hmt
          · exact absurd hf hnotF
          · exact hmt
        have hmx : m x = y := by dsimp only [m, x, y]; rw [Equiv.apply_symm_apply, hmate]
        refine ⟨x, ⟨hxC, by rw [hmx]; exact hyC⟩, ?_⟩
        simp [x, y, hmx]
      · rintro ⟨x, ⟨hxC, hmxC⟩, rfl⟩
        refine ⟨e x, e (m x), rfl, heFun_mem3 x hxC, ?_, (ha _ _).mpr (Or.inr (by simp [m]))⟩
        intro hmem
        by_cases h4 : (m x).val < 4
        · exact Set.disjoint_left.mp hdisj13 (heFun_mem1 (m x) h4) hmem
        · exact Set.disjoint_left.mp hdisj23 (heFun_mem2 (m x) (by omega) hmxC) hmem
    have h4le : 4 ≤ crossC.card := by
      rw [hcut_eq, Set.ncard_coe_finset] at hcut4
      exact le_trans hcut4 Finset.card_image_le
    let CC := Finset.univ.filter (fun x : Fin 16 => 9 ≤ x.val)
    let intC := Finset.univ.filter (fun x : Fin 16 => 9 ≤ x.val ∧ 9 ≤ (m x).val)
    have hCC_card : CC.card = 7 := by decide
    have hpart : intC.card + crossC.card = CC.card := by
      have hdisjC : Disjoint intC crossC :=
        Finset.disjoint_left.mpr fun x h1 h2 => by
          simp only [intC, crossC, Finset.mem_filter] at h1 h2; omega
      have hunion : intC ∪ crossC = CC := by
        ext x
        simp only [intC, crossC, CC, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      rw [← Finset.card_union_of_disjoint hdisjC, hunion]
    have hint_even : Even intC.card := by
      refine even_card_of_invol_filter intC m hm_invol hm_noFix ?_
      intro x hx
      simp only [intC, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact ⟨hx.2, by rw [hm_invol x]; exact hx.1⟩
    rcases hint_even with ⟨r, hr⟩
    change 5 ≤ crossC.card
    omega
  have hm_noCutAB : ∀ P : Fin 16 → Bool,
      (∀ x : Fin 16, x.val < 4 → P x = true) →
      (∀ x : Fin 16, 4 ≤ x.val → x.val < 9 → P x = false) →
      4 ≤ ({e0 : Sym2 (Fin 16) | ∃ u v : Fin 16,
        e0 = s(u, v) ∧ P u = true ∧ P v = false ∧ (mkGraphRaw m hm_invol hm_noFix).Adj u v} :
        Set (Sym2 (Fin 16))).ncard := by
    intro P hPA hPB
    let L : Set V := {w : V | P (e.symm w) = true}
    have hPL : ∃ u0, ∃ p : G.Walk u0 u0, p.IsCycle ∧ p.toSubgraph.verts ⊆ L := by
      refine ⟨a1, c1.mapLe hFtoG, hc1.mapLe hFtoG, ?_⟩
      intro v hv
      rw [SimpleGraph.Walk.mem_verts_toSubgraph, SimpleGraph.Walk.mapLe,
        SimpleGraph.Walk.support_map] at hv
      rcases List.mem_map.mp hv with ⟨w, hw, rfl⟩
      have hw1 : w ∈ c1.toSubgraph.verts := (SimpleGraph.Walk.mem_verts_toSubgraph c1).mpr hw
      have hx4 : (e.symm w).val < 4 := by
        by_contra h
        have heq : eFun (e.symm w) = w := e.apply_symm_apply w
        by_cases h9 : (e.symm w).val < 9
        · have h2 := heFun_mem2 (e.symm w) (by omega) h9
          rw [heq] at h2; exact Set.disjoint_left.mp hdisj12 hw1 h2
        · have h3 := heFun_mem3 (e.symm w) (by omega)
          rw [heq] at h3; exact Set.disjoint_left.mp hdisj13 hw1 h3
      exact hPA (e.symm w) hx4
    have hPLc : ∃ u0, ∃ p : G.Walk u0 u0, p.IsCycle ∧ p.toSubgraph.verts ⊆ Lᶜ := by
      refine ⟨a2, c2.mapLe hFtoG, hc2.mapLe hFtoG, ?_⟩
      intro v hv
      rw [SimpleGraph.Walk.mem_verts_toSubgraph, SimpleGraph.Walk.mapLe,
        SimpleGraph.Walk.support_map] at hv
      rcases List.mem_map.mp hv with ⟨w, hw, rfl⟩
      have hw2 : w ∈ c2.toSubgraph.verts := (SimpleGraph.Walk.mem_verts_toSubgraph c2).mpr hw
      have hxB : 4 ≤ (e.symm w).val ∧ (e.symm w).val < 9 := by
        by_contra h
        have heq : eFun (e.symm w) = w := e.apply_symm_apply w
        by_cases h4 : (e.symm w).val < 4
        · have h1 := heFun_mem1 (e.symm w) h4
          rw [heq] at h1; exact Set.disjoint_left.mp hdisj12 h1 hw2
        · have h3 := heFun_mem3 (e.symm w) (by omega)
          rw [heq] at h3; exact Set.disjoint_left.mp hdisj23 hw2 h3
      have hPf := hPB (e.symm w) hxB.1 hxB.2
      intro hmem; change P (e.symm w) = true at hmem; rw [hPf] at hmem; cases hmem
    have hcut4 := hcut L hPL hPLc
    let fSym : Sym2 (Fin 16) → Sym2 V := Sym2.map e
    have himg : fSym '' ({e0 : Sym2 (Fin 16) | ∃ u v : Fin 16,
        e0 = s(u, v) ∧ P u = true ∧ P v = false ∧ (mkGraphRaw m hm_invol hm_noFix).Adj u v} :
        Set (Sym2 (Fin 16))) =
        ({e0 : Sym2 V | ∃ u v : V, e0 = s(u, v) ∧ u ∈ L ∧ v ∉ L ∧ G.Adj u v} : Set (Sym2 V)) := by
      ext e0
      simp only [Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨e1, ⟨u, v, rfl, hPu, hPv, hadj⟩, rfl⟩
        refine ⟨e u, e v, rfl, by simp [L, hPu], by simp [L, hPv], ?_⟩
        rw [ha (e u) (e v), hF_iff u v]
        rcases hadj with hfb | hmt
        · exact Or.inl hfb
        · exact Or.inr (by have := congrArg e hmt; simpa [m] using this)
      · rintro ⟨u, v, rfl, huL, hvL, hadj⟩
        refine ⟨s(e.symm u, e.symm v), ⟨e.symm u, e.symm v, rfl, huL, ?_, ?_⟩, by simp [fSym]⟩
        · exact Bool.eq_false_iff.mpr hvL
        · have h1 := (ha u v).mp hadj
          rcases h1 with hf | hmt
          · left
            have hiff := (hF_iff (e.symm u) (e.symm v)).mp
            simp only [Equiv.apply_symm_apply] at hiff
            exact hiff hf
          · right; dsimp only [m]; rw [Equiv.apply_symm_apply, hmt]
    rw [← himg, Set.ncard_image_of_injective _ (Sym2.map.injective e.injective)] at hcut4
    exact hcut4
  have hm_noCover : ¬ ∃ S T : Finset (Sym2 (Fin 16)),
      let GN := mkGraphRaw m hm_invol hm_noFix
      S ⊆ GN.edgeFinset ∧ T ⊆ GN.edgeFinset ∧ S ∪ T = GN.edgeFinset ∧
        (∀ v, Even (S.filter (v ∈ ·)).card) ∧ (∀ v, Even (T.filter (v ∈ ·)).card) := by
    rintro ⟨S, T, hS, hT, hST, hSe, hTe⟩
    apply hNp
    let fSym : Sym2 (Fin 16) → Sym2 V := Sym2.map e
    have hmem_edge : ∀ e0 : Sym2 (Fin 16),
        fSym e0 ∈ G.edgeFinset ↔ e0 ∈ (mkGraphRaw m hm_invol hm_noFix).edgeFinset := by
      intro e0
      induction e0 using Sym2.ind with
      | _ u v =>
        simp only [fSym, Sym2.map_mk, SimpleGraph.mem_edgeFinset]
        change G.Adj (e u) (e v) ↔ (adjFB u.val v.val = true ∨ m u = v)
        rw [ha (e u) (e v), hF_iff u v]
        constructor
        · rintro (h | h); exact Or.inl h; exact Or.inr (by dsimp only [m]; rw [h, Equiv.symm_apply_apply])
        · rintro (h | h); exact Or.inl h; exact Or.inr (by have := congrArg e h; simpa [m] using this)
    have hcard_filt : ∀ (U : Finset (Sym2 (Fin 16))) (v : V),
        ((U.image fSym).filter (v ∈ ·)).card = (U.filter (e.symm v ∈ ·)).card := by
      intro U v
      refine Finset.card_bij (fun e0 _ => Sym2.map e.symm e0) ?_ ?_ ?_
      · intro e0 he0
        simp only [Finset.mem_filter, Finset.mem_image] at he0 ⊢
        rcases he0 with ⟨⟨e', he', rfl⟩, hv⟩
        have hcomp : Sym2.map e.symm (fSym e') = e' := by
          induction e' using Sym2.ind with | _ u w => simp [fSym]
        rw [hcomp]; refine ⟨he', ?_⟩
        induction e' using Sym2.ind with
        | _ u w =>
          simp only [fSym, Sym2.map_mk, Sym2.mem_iff] at hv ⊢
          rcases hv with rfl | rfl
          · exact Or.inl (by simp)
          · exact Or.inr (by simp)
      · intro e₁ _ e₂ _ h; exact Sym2.map.injective e.symm.injective h
      · intro e0 he0
        simp only [Finset.mem_filter] at he0
        refine ⟨fSym e0, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_image]
          refine ⟨⟨e0, he0.1, rfl⟩, ?_⟩
          induction e0 using Sym2.ind with
          | _ u w =>
            simp only [fSym, Sym2.map_mk, Sym2.mem_iff] at he0 ⊢
            rcases he0.2 with h | h
            · exact Or.inl (by rw [← h]; simp)
            · exact Or.inr (by rw [← h]; simp)
        · induction e0 using Sym2.ind with | _ u w => simp [fSym]
    refine ⟨S.image fSym, T.image fSym, ?_, ?_, ?_, ?_, ?_⟩
    · intro e0 he0; rcases Finset.mem_image.mp he0 with ⟨e', he', rfl⟩; exact (hmem_edge e').mpr (hS he')
    · intro e0 he0; rcases Finset.mem_image.mp he0 with ⟨e', he', rfl⟩; exact (hmem_edge e').mpr (hT he')
    · ext e0; simp only [Finset.mem_union, Finset.mem_image]
      constructor
      · rintro (⟨e', he', rfl⟩ | ⟨e', he', rfl⟩)
        · exact (hmem_edge e').mpr (hS he')
        · exact (hmem_edge e').mpr (hT he')
      · intro he0
        let e' := Sym2.map e.symm e0
        have hfe' : fSym e' = e0 := by induction e0 using Sym2.ind with | _ u w => simp [e', fSym]
        have he'G : e' ∈ S ∪ T := by rw [hST]; rw [← hfe'] at he0; exact (hmem_edge e').mp he0
        rcases Finset.mem_union.mp he'G with h1 | h2
        · exact Or.inl ⟨e', h1, hfe'⟩
        · exact Or.inr ⟨e', h2, hfe'⟩
    · intro v; rw [hcard_filt S v]; exact hSe (e.symm v)
    · intro v; rw [hcard_filt T v]; exact hTe (e.symm v)
  exact validMate_false ⟨hm_invol, hm_noFix, hm_noF, hm_noDist2, hm_noIntB, hm_crossC5, hm_noCutAB, hm_noCover⟩

end Snark16_457

namespace Snark16_556

open Finset SimpleGraph Snark16Common

def m0 : Vec18 := setPair mEmpty 0 5

def prevF (x : Nat) : Nat :=
  if Nat.blt x 5 then (if x == 0 then 4 else x - 1)
  else if Nat.blt x 10 then (if x == 5 then 9 else x - 1)
  else (if x == 10 then 15 else x - 1)

def nextF (x : Nat) : Nat :=
  if Nat.blt x 5 then (if x == 4 then 0 else x + 1)
  else if Nat.blt x 10 then (if x == 9 then 5 else x + 1)
  else (if x == 15 then 10 else x + 1)

def adjFB (x y : Nat) : Bool :=
  y == prevF x || y == nextF x

def forbidB (x y : Nat) : Bool :=
  x == y || adjFB x y || adjFB (prevF x) y || adjFB (nextF x) y

def createsCrossAB (m : Vec18) (u v : Nat) : Bool :=
  if Nat.blt u 5 && Nat.ble 5 v && Nat.blt v 10 then
    let a0 := getAt m (prevF u)
    let b0 := getAt m (nextF u)
    (Nat.ble 5 a0 && Nat.blt a0 10 && (a0 == prevF v || a0 == nextF v)) ||
    (Nat.ble 5 b0 && Nat.blt b0 10 && (b0 == prevF v || b0 == nextF v))
  else if Nat.blt v 5 && Nat.ble 5 u && Nat.blt u 10 then
    let a0 := getAt m (prevF v)
    let b0 := getAt m (nextF v)
    (Nat.ble 5 a0 && Nat.blt a0 10 && (a0 == prevF u || a0 == nextF u)) ||
    (Nat.ble 5 b0 && Nat.blt b0 10 && (b0 == prevF u || b0 == nextF u))
  else false

def countCrossCPossible (m : Vec18) : Nat :=
  let c (u : Nat) : Nat :=
    let mu := getAt m u
    if mu == 16 || Nat.blt mu 10 then 1 else 0
  c 10 + c 11 + c 12 + c 13 + c 14 + c 15

def evalChoice (m : Vec18) (p x : Nat) : Nat :=
  let t := (p / pow3 x) % 3
  if t == 0 then prevF x else if t == 1 then nextF x else getAt m x

def checkMatchAt (m : Vec18) (p1 p2 x : Nat) : Bool :=
  let y1 := evalChoice m p1 x
  let y2 := evalChoice m p2 x
  Nat.blt y1 16 && Nat.blt y2 16 &&
    !(y1 == x) && !(y2 == x) && !(y1 == y2) &&
    evalChoice m p1 y1 == x && evalChoice m p2 y2 == x

def checkMatchPair (m : Vec18) (p1 p2 : Nat) : Bool :=
  checkMatchAt m p1 p2 0 && checkMatchAt m p1 p2 1 && checkMatchAt m p1 p2 2 &&
  checkMatchAt m p1 p2 3 && checkMatchAt m p1 p2 4 && checkMatchAt m p1 p2 5 &&
  checkMatchAt m p1 p2 6 && checkMatchAt m p1 p2 7 && checkMatchAt m p1 p2 8 &&
  checkMatchAt m p1 p2 9 && checkMatchAt m p1 p2 10 && checkMatchAt m p1 p2 11 &&
  checkMatchAt m p1 p2 12 && checkMatchAt m p1 p2 13 && checkMatchAt m p1 p2 14 &&
  checkMatchAt m p1 p2 15

def isCand (m : Vec18) (u v : Nat) : Bool :=
  !(forbidB u v) && getAt m v == 16 && !(createsCrossAB m u v)

def validCands (m : Vec18) (u : Nat) : List Nat :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15].filter (isCand m u)

inductive Cert where
  | C : Cert
  | M : Nat → Nat → Cert
  | B : Nat → List Cert → Cert

open Cert

def checkCert : Vec18 → Cert → Bool
  | m, C => Nat.blt (countCrossCPossible m) 4
  | m, M p1 p2 => checkMatchPair m p1 p2
  | m, B u cs =>
    Nat.blt u 16 && getAt m u == 16 &&
      checkChildren m u (validCands m u) cs
where
  checkChildren (m : Vec18) (u : Nat) : List Nat → List Cert → Bool
    | [], [] => true
    | v :: vs, c :: cs => checkCert (setPair m u v) c && checkChildren m u vs cs
    | _, _ => false

def cert1 : Cert :=
(B 4 [
  (B 13 [
    (B 6 [
      (M 11384742 34152283),
      (B 8 [
        (M 16355341 34152465),
        (B 11 [(M 16372155 6069880), (M 16372155 34177933)]),
        (M 16355423 42124395)]),
      (B 8 [
        (M 16355311 42124395),
        (B 11 [(M 16372155 6048010), (M 16372155 34156063)]),
        (M 16355393 34152283)]),
      (M 11384642 34152465)]),
    (B 6 [
      (B 11 [(B 14 [(M 14041857 34156033)]), (M 11405154 34152283), (M 14041857 16372078)]),
      (M 34152283 11384742),
      (M 6069972 16371973),
      (M 6069760 16372155),
      (M 34152465 11384642)]),
    (B 3 [
      (B 11 [(M 6090157 42124485), (B 14 [(M 11384652 19032928)]), (M 6090262 40385730)]),
      (B 14 [(M 11384652 19029283), (M 34152465 16355221), (M 34177813 16372155)]),
      (M 6069972 16371973),
      (M 6069760 16372155),
      (B 12 [(M 11384652 19029395), (M 34152283 16355433), (M 34178025 16371973)])]),
    (B 3 [
      (B 11 [
        (M 6090157 42124485),
        (M 6090157 40385820),
        (B 2 [(B 12 [C]), (M 6090339 18094021), (M 6090339 42124385)])]),
      (B 14 [(M 19029283 11362782), (M 34152465 16355221), (M 34152465 16375633)]),
      (M 6048102 16371973),
      (M 6047890 16372155),
      (B 12 [(M 19029395 11362782), (M 34152283 16355433), (M 34152283 16375845)])]),
    (B 3 [
      (B 14 [
        (B 6 [(M 34178025 16371973), (M 11384642 34152465)]),
        (M 34177813 16372155),
        (M 34152465 16375633)]),
      (B 15 [
        (M 6090384 42124385),
        (M 6090384 40385720),
        (B 2 [(M 19012628 11405064), (M 16372155 14020112), (M 18136168 6048092)])]),
      (B 11 [
        (M 6090172 42124485),
        (M 6090172 40385820),
        (B 2 [(M 42149910 6047980), (M 18136380 6047980), (M 16371973 14020082)])]),
      (B 12 [
        (B 6 [(M 11384742 34152283), (M 34177813 16372155)]),
        (M 34178025 16371973),
        (M 34152283 16375845)])])]),
  (B 13 [
    (B 7 [
      (B 9 [(M 16375753 34152465), (M 16375723 42124395), (M 11405054 34152465)]),
      (B 9 [
        (M 16375753 34152465),
        (B 11 [(M 6097582 16322583), (M 16322583 34185223)]),
        (M 11405054 34152465)]),
      (B 9 [
        (M 11405154 34152283),
        (B 11 [(M 6090292 16322583), (M 16322583 34177933)]),
        (M 16375805 34152283)]),
      (B 9 [(M 11405154 34152283), (M 16375835 42124395), (M 16375805 34152283)])]),
    (B 6 [
      (B 11 [(M 11412444 18115741), (M 34152283 11405154), (M 34152388 14041857)]),
      (M 34152283 11384742),
      (B 15 [
        (M 42124385 6069972),
        (B 2 [(M 16355423 14062269), (M 42124485 16355423), (M 14069564 16322583)]),
        (M 6069972 40356560)]),
      (B 11 [
        (M 42124485 6069760),
        (B 2 [(M 14062269 16355311), (M 14069694 16322401), (M 42124385 16355311)]),
        (M 6069760 40356660)]),
      (M 34152465 11384642)]),
    (B 3 [
      (B 14 [
        (B 7 [(M 6097582 16322583), (M 18143630 11384652)]),
        (M 34152465 16355221),
        (M 34177813 16322583)]),
      (B 15 [
        (M 42124385 6069972),
        (B 2 [(M 19033040 11384652), (M 14069684 16322583), (M 18143630 11384652)]),
        (M 6069972 40356560)]),
      (B 11 [
        (M 42124485 6069760),
        (B 2 [(M 11384652 19032928), (M 18143578 11384652), (M 14069654 16322401)]),
        (M 6069760 40356660)]),
      (B 12 [
        (B 7 [(M 18143578 11384652), (M 6097634 16322401)]),
        (M 34152283 16355433),
        (M 34178025 16322401)])]),
    (B 3 [
      (B 11 [
        (M 34152283 14041947),
        (M 6069745 40356660),
        (B 2 [(B 12 [C]), (M 18143670 6069745), (M 34152465 14041847)])]),
      (B 14 [(M 11412354 18979711), (M 34152465 16355221), (M 34152465 16375633)]),
      (M 6097674 16322401),
      (M 6097462 16322583),
      (B 12 [(M 11412354 18979823), (M 34152283 16355433), (M 34152283 16375845)])]),
    (B 3 [
      (B 11 [(M 34152283 14041947), (B 14 [(M 40356570 18143548)]), (M 6069850 40356570)]),
      (B 14 [(M 11405064 18979711), (M 34177813 16322583), (M 34152465 16375633)]),
      (M 6090384 16322401),
      (M 6090172 16322583),
      (B 12 [(M 11405064 18979823), (M 34178025 16322401), (M 34152283 16375845)])])]),
  (B 6 [
    (M 40353015 18115741),
    (M 6069745 40353015),
    (M 34152465 16344406),
    (B 7 [
      (B 8 [(M 16322536 42157200), (M 16322506 42157200), (M 11362772 18143625)]),
      (B 8 [
        (M 6097629 16322536),
        (M 6080695 40353015),
        (B 12 [(M 19029313 11384652), (M 34152465 16364818)])]),
      (B 2 [(M 40385865 18093871), (M 16372108 42149910), (M 40353015 18115756), (M 11384652 18143660)]),
      (B 2 [
        (M 40353015 18126691),
        (M 16372078 42149910),
        (B 8 [(M 34152465 19012561), (M 11395592 34152465)]),
        (M 11384652 18143630)]),
      (B 2 [(M 11412344 18094053), (M 40353015 18136153), (M 11412344 18115968), (M 11384652 18143630)])]),
    (B 7 [
      (B 8 [
        (B 13 [(M 18143443 6048102), (M 16344376 34156155)]),
        (M 40353015 18126691),
        (M 11362772 18143625)]),
      (B 8 [(M 6097629 16322536), (M 6080695 40353015), (M 35070928 11362772)]),
      (B 2 [
        (B 3 [(M 16372108 14019987), (M 16372108 6069932)]),
        (M 40353015 18136153),
        (M 16344376 42124395),
        (M 16344376 42124385)]),
      (B 2 [
        (M 40353015 18126691),
        (M 40353015 18136153),
        (B 8 [(M 18143670 6047875), (M 11395592 34152465)]),
        (M 16344376 42124385)]),
      (B 2 [
        (M 11412344 18094053),
        (M 40353015 18136153),
        (B 8 [(M 34185275 18979741), (M 11362782 34185275)]),
        (M 16344376 42124395)])]),
    (M 34152465 11384642)]),
  (B 6 [
    (B 7 [
      (M 11412444 18115741),
      (B 15 [(M 19001693 11412354), (M 16322618 42157200), (M 11405054 34152465)]),
      (B 11 [
        (M 18115923 35038153),
        (B 13 [(M 6097462 18115923), (M 16364910 34152283)]),
        (M 16364818 34152465)]),
      (M 11412344 18115923)]),
    (B 7 [
      (M 6069927 16372108),
      (M 6069745 16372200),
      (B 11 [
        (M 19001611 34152465),
        (B 13 [(M 18143458 6069927), (M 6069927 16375768)]),
        (M 34152465 16364818)]),
      (B 13 [(M 19001703 11412344), (M 35071040 11362782), (M 34152283 16364910)])]),
    (M 34152465 16344406),
    (M 34152283 16344498),
    (B 7 [
      (B 8 [
        (M 11362872 18143443),
        (B 11 [(M 19029313 11362782), (M 16364818 34152465)]),
        (M 11362772 18143625)]),
      (B 8 [
        (M 6097629 16322536),
        (M 6097447 16322628),
        (B 11 [(M 14069649 16322618), (M 6080867 16364818)])]),
      (B 2 [
        (M 11412444 18093871),
        (B 3 [(M 18136153 35038245), (M 14062259 34152465)]),
        (M 11412444 18115756),
        (B 8 [(M 16372108 6048057), (M 16322628 34185193)])]),
      (B 2 [
        (B 3 [(M 16372200 6069850), (M 16372200 14019977)]),
        (B 3 [(M 18136335 35038153), (M 14062259 34152465)]),
        (M 11412354 18115846),
        (M 11412354 18115928)]),
      (B 2 [
        (M 11412344 18094053),
        (B 3 [(M 18136335 35038153), (M 18136153 35038245)]),
        (M 11412344 18115846),
        (B 8 [(M 16372190 14019987), (M 16322536 34185275)])])]),
    (M 34152465 11384642)]),
  (B 6 [
    (B 7 [
      (M 11412444 18115741),
      (B 15 [(M 14041847 16372200), (M 40352925 18126893), (M 11405054 34152465)]),
      (B 11 [(M 14041947 16371988), (M 40352925 18126781), (M 11405154 34152283)]),
      (M 11412344 18115923)]),
    (B 7 [
      (B 14 [(M 19001491 11412444), (M 6080785 40352925), (M 34152465 16364698)]),
      (M 6069745 16372200),
      (M 6069927 16371988),
      (B 12 [(M 19001703 11412344), (M 6080897 40352925), (M 34152283 16364910)])]),
    (M 34152283 11384742),
    (M 34152283 16344498),
    (M 34152465 16344286),
    (M 34152465 11384642)]),
  (B 6 [
    (B 7 [
      (M 11412444 18115741),
      (B 11 [
        (M 18115923 6097582),
        (B 13 [(M 6097674 16322506), (M 16364698 34152465)]),
        (M 11405154 34152283)]),
      (B 11 [(M 19001581 11412354), (M 16322506 42157200), (M 11405154 34152283)]),
      (M 11412344 18115923)]),
    (B 7 [
      (B 13 [(M 19001491 11412444), (M 35070928 11362782), (M 34152465 16364698)]),
      (B 11 [
        (M 6069927 18143578),
        (B 13 [(M 18143670 6069745), (M 6069927 16375768)]),
        (M 34152283 11405154)]),
      (M 6069927 16371988),
      (M 6069745 16372160)]),
    (M 34152283 11384742),
    (B 7 [
      (B 8 [
        (M 11362872 18143443),
        (B 11 [(M 18143625 6069880), (M 11405154 34152283)]),
        (M 11362772 18143625)]),
      (B 8 [
        (B 13 [(M 19029193 11362872), (M 34152465 16364698)]),
        (M 6097629 16322416),
        (M 6097447 16322588)]),
      (B 2 [
        (M 11412444 18093871),
        (B 3 [(M 18136335 35038033), (M 18136153 35038205)]),
        (B 8 [(M 16372078 14019987), (M 16322588 34185223)]),
        (M 11412444 18115958)]),
      (B 2 [
        (B 3 [(M 16371988 14020077), (M 16371988 6069962)]),
        (B 3 [(M 14062359 34152283), (M 18136153 35038205)]),
        (M 11412354 18115876),
        (M 11412354 18115958)]),
      (B 2 [
        (M 11412344 18094053),
        (B 3 [(M 14062359 34152283), (M 18136335 35038033)]),
        (B 8 [(M 16372160 6047875), (M 16322416 34185305)]),
        (M 11412344 18115968)])]),
    (M 34152465 16344286),
    (M 34152283 16344458)]),
  (B 6 [
    (M 40352915 18115923),
    (M 6069927 40352915),
    (M 34152283 11384742),
    (B 7 [
      (B 8 [
        (M 11362872 18143443),
        (M 40352915 18126903),
        (B 11 [(M 18143625 6069880), (M 16322588 34177933)])]),
      (B 8 [(M 35071040 11362872), (M 6080907 40352915), (M 6097447 16322588)]),
      (B 2 [
        (M 11412444 18093871),
        (M 40352915 18136335),
        (M 16344488 42124395),
        (B 8 [(M 34185223 18979793), (M 11362782 34185223)])]),
      (B 2 [
        (M 40352915 18126903),
        (M 40352915 18136335),
        (M 16344488 42124485),
        (B 8 [(M 18143458 6048057), (M 11395722 34152283)])]),
      (B 2 [
        (B 3 [(M 16372160 6069880), (M 16372160 14019987)]),
        (M 40352915 18136335),
        (M 16344488 42124485),
        (M 16344488 42124395)])]),
    (B 7 [
      (B 8 [(M 11362872 18143443), (M 16322618 42157200), (M 16322588 42157200)]),
      (B 8 [
        (B 12 [(M 19029395 11362872), (M 6097629 40356695)]),
        (M 6080907 40352915),
        (M 6097447 16322588)]),
      (B 2 [(M 11412444 18093871), (M 40352915 18136335), (M 11384652 18143578), (M 11412444 18115756)]),
      (B 2 [
        (M 40352915 18126903),
        (M 16372190 42149910),
        (M 11384652 18143578),
        (B 8 [(M 34152283 19012643), (M 11395722 34152283)])]),
      (B 2 [(M 40385735 18094053), (M 16372160 42149910), (M 11384652 18143548), (M 40352915 18115968)])]),
    (M 34152283 16344458)])])

set_option maxHeartbeats 4000000 in
theorem cert_valid_1 : checkCert (setPair m0 1 10) cert1 = true := by decide

lemma prevF_ltN {x : Nat} (hx : x < 16) : prevF x < 16 := by
  simp only [prevF, Nat.blt_eq, beq_iff_eq]; split_ifs <;> omega

lemma nextF_ltN {x : Nat} (hx : x < 16) : nextF x < 16 := by
  simp only [nextF, Nat.blt_eq, beq_iff_eq]; split_ifs <;> omega

def crossABM1 (u : Fin 5) (v : Fin 5) (dir : Bool) (x : Fin 16) : Fin 16 :=
  if hx5 : x.val < 5 then
    let pos := (x.val + 5 - ((u.val + 1) % 5)) % 5
    if pos = 4 then ⟨5 + v.val, by omega⟩
    else if pos % 2 = 0 then ⟨nextF x.val, nextF_ltN x.isLt⟩
    else ⟨prevF x.val, prevF_ltN x.isLt⟩
  else if hx10 : x.val < 10 then
    let b0 := x.val - 5
    let pos := if dir then (b0 + 5 - v.val) % 5 else (v.val + 5 - b0) % 5
    if pos = 0 then ⟨u.val, by omega⟩
    else if pos % 2 = 1 then
      ⟨if dir then nextF x.val else prevF x.val, by
        split_ifs
        · exact nextF_ltN x.isLt
        · exact prevF_ltN x.isLt⟩
    else
      ⟨if dir then prevF x.val else nextF x.val, by
        split_ifs
        · exact prevF_ltN x.isLt
        · exact nextF_ltN x.isLt⟩
  else
    if x.val % 2 = 0 then ⟨nextF x.val, nextF_ltN x.isLt⟩
    else ⟨prevF x.val, prevF_ltN x.isLt⟩

def crossABM2 (u : Fin 5) (v : Fin 5) (dir : Bool) (x : Fin 16) : Fin 16 :=
  let v' : Nat := if dir then prevF (5 + v.val) else nextF (5 + v.val)
  if hx5 : x.val < 5 then
    let pos := (x.val + 5 - ((u.val + 1) % 5)) % 5
    if pos = 0 then ⟨v', by
      dsimp only [v']; split_ifs
      · exact prevF_ltN (by omega)
      · exact nextF_ltN (by omega)⟩
    else if pos % 2 = 1 then ⟨nextF x.val, nextF_ltN x.isLt⟩
    else ⟨prevF x.val, prevF_ltN x.isLt⟩
  else if hx10 : x.val < 10 then
    let b0 := x.val - 5
    let pos := if dir then (b0 + 5 - v.val) % 5 else (v.val + 5 - b0) % 5
    if pos = 4 then ⟨nextF u.val, nextF_ltN (by omega)⟩
    else if pos % 2 = 0 then
      ⟨if dir then nextF x.val else prevF x.val, by
        split_ifs
        · exact nextF_ltN x.isLt
        · exact prevF_ltN x.isLt⟩
    else
      ⟨if dir then prevF x.val else nextF x.val, by
        split_ifs
        · exact prevF_ltN x.isLt
        · exact nextF_ltN x.isLt⟩
  else
    if x.val % 2 = 1 then ⟨nextF x.val, nextF_ltN x.isLt⟩
    else ⟨prevF x.val, prevF_ltN x.isLt⟩

lemma crossAB_matchings_valid :
    ∀ (u : Fin 5) (v : Fin 5) (dir : Bool) (x : Fin 16),
      let M₁ := crossABM1 u v dir
      let M₂ := crossABM2 u v dir
      let v' : Nat := if dir then prevF (5 + v.val) else nextF (5 + v.val)
      M₁ (M₁ x) = x ∧ M₂ (M₂ x) = x ∧ M₁ x ≠ x ∧ M₂ x ≠ x ∧ M₁ x ≠ M₂ x ∧
      (adjFB x.val (M₁ x).val = true ∨
        (x.val = u.val ∧ (M₁ x).val = 5 + v.val) ∨
        (x.val = 5 + v.val ∧ (M₁ x).val = u.val)) ∧
      (adjFB x.val (M₂ x).val = true ∨
        (x.val = nextF u.val ∧ (M₂ x).val = v') ∨
        (x.val = v' ∧ (M₂ x).val = nextF u.val)) := by
  decide

lemma adjFB_symm : ∀ x y : Fin 16, adjFB x.val y.val = adjFB y.val x.val := by decide
lemma adjFB_irrefl : ∀ x : Fin 16, adjFB x.val x.val = false := by decide
lemma prevF_adjFB : ∀ x : Fin 16, adjFB x.val (prevF x.val) = true := by decide
lemma nextF_adjFB : ∀ x : Fin 16, adjFB x.val (nextF x.val) = true := by decide
lemma nextF_prevF : ∀ x : Fin 16, nextF (prevF x.val) = x.val := by decide
lemma prevF_ne_nextF : ∀ x : Fin 16, prevF x.val ≠ nextF x.val := by decide
lemma forbidB_A : ∀ x y : Fin 16, x.val < 5 → y.val < 5 → forbidB x.val y.val = true := by decide
lemma forbidB_B : ∀ x y : Fin 16, 5 ≤ x.val → x.val < 10 → 5 ≤ y.val → y.val < 10 → forbidB x.val y.val = true := by decide

lemma evalChoice_entry (m : Vec18) (p x : Nat) :
    evalChoice m p x = prevF x ∨ evalChoice m p x = nextF x ∨ evalChoice m p x = getAt m x := by
  unfold evalChoice
  dsimp only
  by_cases h0 : (p / pow3 x % 3 == 0) = true
  · simp [h0]
  · by_cases h1 : (p / pow3 x % 3 == 1) = true
    · simp [h0, h1]
    · simp [h0, h1]

def mkGraphRaw (mate : Fin 16 → Fin 16) (hinvol : Function.Involutive mate)
    (hnoFix : ∀ x, mate x ≠ x) : SimpleGraph (Fin 16) where
  Adj u v := adjFB u.val v.val = true ∨ mate u = v
  symm := ⟨fun u v h => by
    rcases h with h | h
    · exact Or.inl (by rwa [adjFB_symm])
    · exact Or.inr (by rw [← h, hinvol u])⟩
  loopless := ⟨fun u h => by
    rcases h with h | h
    · rw [adjFB_irrefl] at h; exact Bool.false_ne_true h
    · exact hnoFix u h⟩

instance instDecidableRelMkGraphRaw (mate : Fin 16 → Fin 16) (hinvol : Function.Involutive mate)
    (hnoFix : ∀ x, mate x ≠ x) : DecidableRel (mkGraphRaw mate hinvol hnoFix).Adj :=
  fun u v => inferInstanceAs (Decidable (adjFB u.val v.val = true ∨ mate u = v))

structure ValidMate (mate : Fin 16 → Fin 16) : Prop where
  invol : Function.Involutive mate
  noFix : ∀ x, mate x ≠ x
  noF : ∀ x, adjFB x.val (mate x).val = false
  noDist2 : ∀ x y : Fin 16, adjFB x.val y.val = true → adjFB y.val (mate x).val = false
  crossC4 : 4 ≤ (Finset.univ.filter (fun x : Fin 16 => 10 ≤ x.val ∧ (mate x).val < 10)).card
  noCover : ¬ ∃ S T : Finset (Sym2 (Fin 16)),
    let G := mkGraphRaw mate invol noFix
    S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧ S ∪ T = G.edgeFinset ∧
      (∀ v, Even (S.filter (v ∈ ·)).card) ∧ (∀ v, Even (T.filter (v ∈ ·)).card)

def mkGraph {mate : Fin 16 → Fin 16} (hm : ValidMate mate) : SimpleGraph (Fin 16) :=
  mkGraphRaw mate hm.invol hm.noFix

instance instDecidableRelMkGraph {mate : Fin 16 → Fin 16} (hm : ValidMate mate) :
    DecidableRel (mkGraph hm).Adj :=
  instDecidableRelMkGraphRaw mate hm.invol hm.noFix

lemma mkGraph_degree {mate : Fin 16 → Fin 16} (hm : ValidMate mate)
    [DecidableRel (mkGraph hm).Adj] (v : Fin 16) :
    (mkGraph hm).degree v = 3 := by
  let p : Fin 16 := ⟨prevF v.val, prevF_ltN v.isLt⟩
  let q : Fin 16 := ⟨nextF v.val, nextF_ltN v.isLt⟩
  have hpq : p ≠ q := fun h => prevF_ne_nextF v (congrArg Fin.val h)
  have hpm : p ≠ mate v := by
    intro h; have h1 := hm.noF v; rw [← h, prevF_adjFB v] at h1; cases h1
  have hqm : q ≠ mate v := by
    intro h; have h1 := hm.noF v; rw [← h, nextF_adjFB v] at h1; cases h1
  have hnbrs : (mkGraph hm).neighborFinset v = {p, q, mate v} := by
    ext w
    rw [SimpleGraph.mem_neighborFinset]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    change (adjFB v.val w.val = true ∨ mate v = w) ↔ _
    constructor
    · rintro (hadj | hmw)
      · unfold adjFB at hadj
        simp only [Bool.or_eq_true, beq_iff_eq] at hadj
        rcases hadj with h1 | h2
        · exact Or.inl (Fin.ext h1)
        · exact Or.inr (Or.inl (Fin.ext h2))
      · exact Or.inr (Or.inr hmw.symm)
    · rintro (rfl | rfl | rfl)
      · exact Or.inl (prevF_adjFB v)
      · exact Or.inl (nextF_adjFB v)
      · exact Or.inr rfl
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnbrs,
    Finset.card_insert_of_notMem (by simp [hpq, hpm]),
    Finset.card_pair hqm]

lemma ValidMate.forbidB_false {mate : Fin 16 → Fin 16} (hm : ValidMate mate) (x : Fin 16) :
    forbidB x.val (mate x).val = false := by
  unfold forbidB
  have h1 : (x.val == (mate x).val) = false := beq_false_of_ne (fun h => hm.noFix x (Fin.ext h.symm))
  have h2 : adjFB x.val (mate x).val = false := hm.noF x
  have h3 : adjFB (prevF x.val) (mate x).val = false :=
    hm.noDist2 x ⟨prevF x.val, prevF_ltN x.isLt⟩ (prevF_adjFB x)
  have h4 : adjFB (nextF x.val) (mate x).val = false :=
    hm.noDist2 x ⟨nextF x.val, nextF_ltN x.isLt⟩ (nextF_adjFB x)
  simp [h1, h2, h3, h4]

lemma ValidMate.noIntA {mate : Fin 16 → Fin 16} (hm : ValidMate mate) (x : Fin 16)
    (hx : x.val < 5) : 5 ≤ (mate x).val := by
  by_contra hlt
  have h1 := forbidB_A x (mate x) hx (by omega)
  have h2 := hm.forbidB_false x
  rw [h1] at h2; cases h2

lemma ValidMate.noIntB {mate : Fin 16 → Fin 16} (hm : ValidMate mate) (x : Fin 16)
    (hx1 : 5 ≤ x.val) (hx2 : x.val < 10) : ¬ (5 ≤ (mate x).val ∧ (mate x).val < 10) := by
  rintro ⟨h1, h2⟩
  have hf := forbidB_B x (mate x) hx1 hx2 h1 h2
  have h0 := hm.forbidB_false x
  rw [hf] at h0; cases h0

lemma agrees_m0 {mate : Fin 16 → Fin 16} (hm : ValidMate mate) (h0 : mate 0 = 5) :
    Agrees mate m0 := by
  have h := agrees_setPair_raw hm.invol hm.noFix agrees_mEmpty 0
  simpa [m0, h0] using h

lemma crossAB_contradiction {mate : Fin 16 → Fin 16} (hm : ValidMate mate) (u : Fin 5)
    (hmuB1 : 5 ≤ (mate ⟨u.val, by omega⟩).val)
    (hmuB2 : (mate ⟨u.val, by omega⟩).val < 10)
    (_hmu2B1 : 5 ≤ (mate ⟨nextF u.val, nextF_ltN (by omega)⟩).val)
    (_hmu2B2 : (mate ⟨nextF u.val, nextF_ltN (by omega)⟩).val < 10)
    (hadj : (mate ⟨nextF u.val, nextF_ltN (by omega)⟩).val = prevF (mate ⟨u.val, by omega⟩).val ∨
            (mate ⟨nextF u.val, nextF_ltN (by omega)⟩).val = nextF (mate ⟨u.val, by omega⟩).val) :
    False := by
  let uN : Fin 16 := ⟨u.val, by omega⟩
  let u2 : Fin 16 := ⟨nextF u.val, nextF_ltN (by omega)⟩
  have hmuB1' : 5 ≤ (mate uN).val := hmuB1
  have hmuB2' : (mate uN).val < 10 := hmuB2
  let v : Fin 5 := ⟨(mate uN).val - 5, by omega⟩
  have hv_eq : 5 + v.val = (mate uN).val := by dsimp only [v]; omega
  let dir : Bool := decide ((mate u2).val = prevF (mate uN).val)
  have hdir_eq : (mate u2).val = if dir then prevF (5 + v.val) else nextF (5 + v.val) := by
    rw [hv_eq]
    dsimp only [dir]
    rcases hadj with hp | hn
    · rw [if_pos (decide_eq_true hp)]; exact hp
    · by_cases hp : (mate u2).val = prevF (mate uN).val
      · rw [if_pos (decide_eq_true hp)]; exact hp
      · rw [if_neg (by simp [hp])]; exact hn
  apply hm.noCover
  refine even_cover_of_two_matchings (mkGraphRaw mate hm.invol hm.noFix) (mkGraph_degree hm)
    (crossABM1 u v dir) (crossABM2 u v dir) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x; exact (crossAB_matchings_valid u v dir x).1
  · intro x; exact (crossAB_matchings_valid u v dir x).2.1
  · intro x; exact (crossAB_matchings_valid u v dir x).2.2.1
  · intro x; exact (crossAB_matchings_valid u v dir x).2.2.2.1
  · intro x; exact (crossAB_matchings_valid u v dir x).2.2.2.2.1
  · intro x
    rcases (crossAB_matchings_valid u v dir x).2.2.2.2.2.1 with hf | ⟨hx, hm1⟩ | ⟨hx, hm1⟩
    · exact Or.inl hf
    · refine Or.inr (Fin.ext ?_)
      have hxu : x = uN := Fin.ext hx
      rw [hm1, hxu, hv_eq]
    · refine Or.inr (Fin.ext ?_)
      have hxm : x = mate uN := Fin.ext (by rw [hx, hv_eq])
      rw [hm1, hxm, hm.invol uN]
  · intro x
    rcases (crossAB_matchings_valid u v dir x).2.2.2.2.2.2 with hf | ⟨hx, hm2⟩ | ⟨hx, hm2⟩
    · exact Or.inl hf
    · refine Or.inr (Fin.ext ?_)
      have hxu : x = u2 := Fin.ext hx
      rw [hm2, hxu, ← hdir_eq]
    · refine Or.inr (Fin.ext ?_)
      have hxm : x = mate u2 := Fin.ext (by rw [hx, ← hdir_eq])
      rw [hm2, hxm, hm.invol u2]

lemma not_createsCrossAB {mate : Fin 16 → Fin 16} (hm : ValidMate mate) {m : Vec18}
    (hag : Agrees mate m) (u : Fin 16) : createsCrossAB m u.val (mate u).val = false := by
  by_contra h
  have htrue : createsCrossAB m u.val (mate u).val = true := Bool.eq_true_of_not_eq_false h
  have hhelper : ∀ (x : Fin 16), x.val < 5 → 5 ≤ (mate x).val → (mate x).val < 10 →
      ((let a0 := getAt m (prevF x.val)
        let b0 := getAt m (nextF x.val)
        (5 ≤ a0 ∧ a0 < 10 ∧ (a0 = prevF (mate x).val ∨ a0 = nextF (mate x).val)) ∨
        (5 ≤ b0 ∧ b0 < 10 ∧ (b0 = prevF (mate x).val ∨ b0 = nextF (mate x).val)))) → False := by
    intro x hx5 hmx1 hmx2 hcond
    rcases hcond with ⟨hB1, hB2, hadja⟩ | ⟨hB1, hB2, hadjb⟩
    · let px : Fin 5 := ⟨prevF x.val, by simp only [prevF, Nat.blt_eq, beq_iff_eq]; split_ifs <;> omega⟩
      have hnpx : nextF px.val = x.val := nextF_prevF x
      have hpa : getAt m px.val = (mate ⟨px.val, by omega⟩).val := by
        rcases hag.1 ⟨px.val, by omega⟩ with hN | heq
        · dsimp only [px] at hN; omega
        · exact heq
      have heqx : (⟨nextF px.val, nextF_ltN (by omega)⟩ : Fin 16) = x := Fin.ext hnpx
      have hsym : (mate x).val = prevF (mate ⟨px.val, by omega⟩).val ∨
                  (mate x).val = nextF (mate ⟨px.val, by omega⟩).val := by
        have hfb : adjFB (mate x).val (mate ⟨px.val, by omega⟩).val = true := by
          unfold adjFB
          simp only [Bool.or_eq_true, beq_iff_eq]
          rw [← hpa]
          exact hadja
        rw [adjFB_symm] at hfb
        unfold adjFB at hfb
        simpa [Bool.or_eq_true, beq_iff_eq] using hfb
      exact crossAB_contradiction hm px (by rw [← hpa]; exact hB1) (by rw [← hpa]; exact hB2)
        (by rw [heqx]; exact hmx1) (by rw [heqx]; exact hmx2) (by rw [heqx]; exact hsym)
    · let ux : Fin 5 := ⟨x.val, hx5⟩
      let nx : Fin 16 := ⟨nextF x.val, nextF_ltN x.isLt⟩
      have hnb : getAt m nx.val = (mate nx).val := by
        rcases hag.1 nx with hN | heq
        · dsimp only [nx] at hN; omega
        · exact heq
      exact crossAB_contradiction hm ux hmx1 hmx2 (by rw [← hnb]; exact hB1)
        (by rw [← hnb]; exact hB2) (by rw [← hnb]; exact hadjb)
  unfold createsCrossAB at htrue
  split_ifs at htrue with h1 h2
  · simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h1
    simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, beq_iff_eq] at htrue
    exact hhelper u h1.1.1 h1.1.2 h1.2 (by
      rcases htrue with ⟨⟨h1', h2'⟩, ha0⟩ | ⟨⟨h1', h2'⟩, hb0⟩
      · exact Or.inl ⟨h1', h2', ha0⟩
      · exact Or.inr ⟨h1', h2', hb0⟩)
  · simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h2
    simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, beq_iff_eq] at htrue
    have hmu := hhelper (mate u) h2.1.1 (by rw [hm.invol u]; exact h2.1.2) (by rw [hm.invol u]; exact h2.2)
    rw [hm.invol u] at hmu
    exact hmu (by
      rcases htrue with ⟨⟨h1', h2'⟩, ha0⟩ | ⟨⟨h1', h2'⟩, hb0⟩
      · exact Or.inl ⟨h1', h2', ha0⟩
      · exact Or.inr ⟨h1', h2', hb0⟩)

lemma not_checkMatchPair {mate : Fin 16 → Fin 16} (hm : ValidMate mate) {m : Vec18}
    (hag : Agrees mate m) (p1 p2 : Nat) : checkMatchPair m p1 p2 = false := by
  by_contra h
  have htrue : checkMatchPair m p1 p2 = true := Bool.eq_true_of_not_eq_false h
  unfold checkMatchPair at htrue
  have hall : ∀ x : Fin 16, checkMatchAt m p1 p2 x.val = true := by
    simp only [Bool.and_eq_true] at htrue
    rcases htrue with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩
    intro x
    fin_cases x <;> assumption
  have hspec : ∀ x : Fin 16,
      evalChoice m p1 x.val < 16 ∧ evalChoice m p2 x.val < 16 ∧
      evalChoice m p1 x.val ≠ x.val ∧ evalChoice m p2 x.val ≠ x.val ∧
      evalChoice m p1 x.val ≠ evalChoice m p2 x.val ∧
      evalChoice m p1 (evalChoice m p1 x.val) = x.val ∧
      evalChoice m p2 (evalChoice m p2 x.val) = x.val := by
    intro x
    have hx := hall x
    unfold checkMatchAt at hx
    simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true', beq_eq_false_iff_ne,
      beq_iff_eq] at hx
    rcases hx with ⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩
    exact ⟨a1, a2, a3, a4, a5, a6, a7⟩
  let M₁ : Fin 16 → Fin 16 := fun x => ⟨evalChoice m p1 x.val, (hspec x).1⟩
  let M₂ : Fin 16 → Fin 16 := fun x => ⟨evalChoice m p2 x.val, (hspec x).2.1⟩
  have hadj : ∀ (p : Nat) (x : Fin 16) (hy : evalChoice m p x.val < 16),
      (mkGraph hm).Adj x ⟨evalChoice m p x.val, hy⟩ := by
    intro p x hy
    rcases evalChoice_entry m p x.val with hpr | hnx | hmt
    · left
      change adjFB x.val (evalChoice m p x.val) = true
      rw [hpr]; exact prevF_adjFB x
    · left
      change adjFB x.val (evalChoice m p x.val) = true
      rw [hnx]; exact nextF_adjFB x
    · right
      rcases hag.1 x with hN | heq
      · omega
      · exact Fin.ext (by rw [← heq, ← hmt])
  apply hm.noCover
  refine even_cover_of_two_matchings (mkGraphRaw mate hm.invol hm.noFix) (mkGraph_degree hm) M₁ M₂ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x; exact Fin.ext (hspec x).2.2.2.2.2.1
  · intro x; exact Fin.ext (hspec x).2.2.2.2.2.2
  · intro x h; exact (hspec x).2.2.1 (congrArg Fin.val h)
  · intro x h; exact (hspec x).2.2.2.1 (congrArg Fin.val h)
  · intro x h; exact (hspec x).2.2.2.2.1 (congrArg Fin.val h)
  · intro x; exact hadj p1 x (hspec x).1
  · intro x; exact hadj p2 x (hspec x).2.1

lemma crossCCount_le_possible {mate : Fin 16 → Fin 16} {m : Vec18} (hag : Agrees mate m) :
    (Finset.univ.filter (fun x : Fin 16 => 10 ≤ x.val ∧ (mate x).val < 10)).card ≤
      countCrossCPossible m := by
  let f : Fin 6 → Nat := fun u =>
    let mu := getAt m (10 + u.val)
    if mu == 16 || Nat.blt mu 10 then 1 else 0
  have hsum : countCrossCPossible m = ∑ u : Fin 6, f u := by
    unfold countCrossCPossible
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, f, add_zero]
    norm_num
    omega
  rw [hsum]
  let g : Fin 6 → Nat := fun u =>
    if (mate ⟨10 + u.val, by omega⟩).val < 10 then 1 else 0
  have hcard : (Finset.univ.filter (fun x : Fin 16 => 10 ≤ x.val ∧ (mate x).val < 10)).card =
      ∑ u : Fin 6, g u := by
    have h1 : ∑ u : Fin 6, g u =
        (Finset.univ.filter (fun u : Fin 6 => (mate ⟨10 + u.val, by omega⟩).val < 10)).card := by
      simp [g]
    rw [h1]
    refine Finset.card_bij (fun x hx => (⟨x.val - 10, by have := (Finset.mem_filter.mp hx).2.1; omega⟩ : Fin 6)) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      have heq : (⟨10 + (x.val - 10), by omega⟩ : Fin 16) = x := Fin.ext (by dsimp only; omega)
      rw [heq]; exact hx.2
    · intro x₁ hx₁ x₂ hx₂ h
      have h1' := (Finset.mem_filter.mp hx₁).2.1
      have h2' := (Finset.mem_filter.mp hx₂).2.1
      have hv := congrArg (fun z : Fin 6 => z.val) h
      dsimp only at hv
      exact Fin.ext (by omega)
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      refine ⟨⟨10 + u.val, by omega⟩, ?_, Fin.ext (by dsimp only; omega)⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨by omega, hu⟩
  rw [hcard]
  refine Finset.sum_le_sum fun u _ => ?_
  dsimp only [g, f]
  split_ifs with h1 h2
  · exact le_rfl
  · exfalso
    have h2' : ¬ (getAt m (10 + u.val) = 16 ∨ getAt m (10 + u.val) < 10) := by
      simpa [Bool.or_eq_true, beq_iff_eq, Nat.blt_eq] using h2
    rcases hag.1 ⟨10 + u.val, by omega⟩ with hN | heq
    · exact h2' (Or.inl hN)
    · exact h2' (Or.inr (by rw [heq]; exact h1))
  · exact Nat.zero_le _
  · exact le_rfl

lemma checkCert_sound {mate : Fin 16 → Fin 16} (hm : ValidMate mate) :
    ∀ (t : Cert) (m : Vec18), Agrees mate m → checkCert m t = true → False
  | C, m, hag, hchk => by
    unfold checkCert at hchk
    simp only [Nat.blt_eq] at hchk
    have := crossCCount_le_possible hag
    have := hm.crossC4
    omega
  | M p1 p2, m, hag, hchk => by
    unfold checkCert at hchk
    rw [not_checkMatchPair hm hag p1 p2] at hchk
    cases hchk
  | B u cs, m, hag, hchk => by
    unfold checkCert at hchk
    simp only [Bool.and_eq_true, Nat.blt_eq, beq_iff_eq] at hchk
    rcases hchk with ⟨⟨huN, hmuN⟩, hch⟩
    let uFin : Fin 16 := ⟨u, huN⟩
    let vFin : Fin 16 := mate uFin
    have hv_cand : isCand m u vFin.val = true := by
      unfold isCand
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq]
      refine ⟨⟨hm.forbidB_false uFin, ?_⟩, not_createsCrossAB hm hag uFin⟩
      rcases hag.1 vFin with hN | heq
      · exact hN
      · exfalso
        have hsym := hag.2 vFin uFin (by rw [heq, hm.invol uFin])
        dsimp only [uFin] at hsym
        have := vFin.isLt
        omega
    have hv_mem : vFin.val ∈ validCands m u := by
      unfold validCands
      rw [List.mem_filter]
      refine ⟨?_, hv_cand⟩
      have hN := vFin.isLt
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega
    have hrec : ∀ (vs : List Nat) (ts : List Cert),
        (∀ c ∈ ts, ∀ m', Agrees mate m' → checkCert m' c = true → False) →
        checkCert.checkChildren m u vs ts = true →
        vFin.val ∈ vs → False := by
      intro vs
      induction vs with
      | nil => intro _ _ _ hmem; cases hmem
      | cons w ws ih =>
        intro ts hts hcc hmem
        cases ts with
        | nil => simp [checkCert.checkChildren] at hcc
        | cons c cs' =>
          simp only [checkCert.checkChildren, Bool.and_eq_true] at hcc
          rcases List.mem_cons.mp hmem with rfl | hmem'
          · exact hts c (List.mem_cons_self ..) (setPair m u vFin.val)
              (agrees_setPair_raw hm.invol hm.noFix hag uFin) hcc.1
          · exact ih cs' (fun c' hc' => hts c' (List.mem_cons_of_mem c hc')) hcc.2 hmem'
    exact hrec (validCands m u) cs (fun c _ => checkCert_sound hm c) hch hv_mem

def rotA (r : Fin 5) (x : Fin 16) : Fin 16 :=
  if h : x.val < 5 then ⟨(x.val + r.val) % 5, by omega⟩ else x

def rotB (s : Fin 5) (x : Fin 16) : Fin 16 :=
  if h1 : x.val < 5 then x
  else if h2 : x.val < 10 then ⟨5 + ((x.val - 5) + s.val) % 5, by omega⟩
  else x

def rotC (t : Fin 6) (x : Fin 16) : Fin 16 :=
  if h : x.val < 10 then x else ⟨10 + ((x.val - 10) + t.val) % 6, by omega⟩

lemma rotA_props : ∀ r : Fin 5,
    (∀ x y : Fin 16, rotA r x = rotA r y → x = y) ∧
    (∀ x y : Fin 16, adjFB (rotA r x).val (rotA r y).val = adjFB x.val y.val) ∧
    (∀ x : Fin 16, (rotA r x).val < 10 ↔ x.val < 10) := by decide

lemma rotB_props : ∀ s : Fin 5,
    (∀ x y : Fin 16, rotB s x = rotB s y → x = y) ∧
    (∀ x y : Fin 16, adjFB (rotB s x).val (rotB s y).val = adjFB x.val y.val) ∧
    (∀ x : Fin 16, (rotB s x).val < 10 ↔ x.val < 10) := by decide

lemma rotC_props : ∀ t : Fin 6,
    (∀ x y : Fin 16, rotC t x = rotC t y → x = y) ∧
    (∀ x y : Fin 16, adjFB (rotC t x).val (rotC t y).val = adjFB x.val y.val) ∧
    (∀ x : Fin 16, (rotC t x).val < 10 ↔ x.val < 10) := by decide

lemma validMate_conj {mate : Fin 16 → Fin 16} (hm : ValidMate mate)
    (σ : Fin 16 ≃ Fin 16)
    (hF : ∀ x y : Fin 16, adjFB (σ x).val (σ y).val = adjFB x.val y.val)
    (h10 : ∀ x : Fin 16, (σ x).val < 10 ↔ x.val < 10) :
    ValidMate (fun x => σ (mate (σ.symm x))) := by
  have hFsymm : ∀ x y : Fin 16, adjFB (σ.symm x).val (σ.symm y).val = adjFB x.val y.val := by
    intro x y; simpa using (hF (σ.symm x) (σ.symm y)).symm
  have h10symm : ∀ x : Fin 16, (σ.symm x).val < 10 ↔ x.val < 10 := by
    intro x; simpa using (h10 (σ.symm x)).symm
  have hinv' : Function.Involutive (fun x => σ (mate (σ.symm x))) := fun x => by
    dsimp only; rw [Equiv.symm_apply_apply, hm.invol, Equiv.apply_symm_apply]
  have hnf' : ∀ x, σ (mate (σ.symm x)) ≠ x := fun x h => by
    have := congrArg σ.symm h; simp only [Equiv.symm_apply_apply] at this
    exact hm.noFix (σ.symm x) this
  refine ⟨hinv', hnf', ?_, ?_, ?_, ?_⟩
  · intro x
    have := hF (σ.symm x) (mate (σ.symm x))
    rw [Equiv.apply_symm_apply] at this; rw [this, hm.noF]
  · intro x y hxy
    have h1 : adjFB (σ.symm x).val (σ.symm y).val = true := by rwa [hFsymm]
    have h2 := hm.noDist2 (σ.symm x) (σ.symm y) h1
    have h3 := hF (σ.symm y) (mate (σ.symm x))
    rw [Equiv.apply_symm_apply] at h3; rw [h3, h2]
  · have hcard : (Finset.univ.filter (fun x : Fin 16 => 10 ≤ x.val ∧ (σ (mate (σ.symm x))).val < 10)).card =
        (Finset.univ.filter (fun x : Fin 16 => 10 ≤ x.val ∧ (mate x).val < 10)).card := by
      refine Finset.card_bij (fun x _ => σ.symm x) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        refine ⟨?_, (h10 (mate (σ.symm x))).mp hx.2⟩
        by_contra hlt; have := (h10symm x).mp (by omega); omega
      · intro x₁ _ x₂ _ h; exact σ.symm.injective h
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        refine ⟨σ y, ?_, σ.symm_apply_apply y⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
        refine ⟨?_, (h10 (mate y)).mpr hy.2⟩
        by_contra hlt; have := (h10 y).mp (by omega); omega
    rw [hcard]; exact hm.crossC4
  · classical
    rintro ⟨S, T, hS, hT, hST, hSe, hTe⟩
    apply hm.noCover
    let fSym : Sym2 (Fin 16) → Sym2 (Fin 16) := Sym2.map σ.symm
    have hadj_iff : ∀ u v : Fin 16,
        (adjFB u.val v.val = true ∨ mate u = v) ↔
        (adjFB (σ u).val (σ v).val = true ∨ σ (mate (σ.symm (σ u))) = σ v) := by
      intro u v; rw [hF u v, Equiv.symm_apply_apply]
      constructor
      · rintro (h | h); exact Or.inl h; exact Or.inr (congrArg σ h)
      · rintro (h | h); exact Or.inl h; exact Or.inr (σ.injective h)
    have hmem_edge : ∀ e : Sym2 (Fin 16),
        fSym e ∈ (mkGraphRaw mate hm.invol hm.noFix).edgeFinset ↔
          e ∈ (mkGraphRaw (fun x => σ (mate (σ.symm x))) hinv' hnf').edgeFinset := by
      intro e
      induction e using Sym2.ind with
      | _ u v =>
        simp only [fSym, Sym2.map_mk, SimpleGraph.mem_edgeFinset]
        change (adjFB (σ.symm u).val (σ.symm v).val = true ∨ mate (σ.symm u) = σ.symm v) ↔
          (adjFB u.val v.val = true ∨ σ (mate (σ.symm u)) = v)
        have := hadj_iff (σ.symm u) (σ.symm v); simpa using this
    have hcard_filt : ∀ (U : Finset (Sym2 (Fin 16))) (v : Fin 16),
        ((U.image fSym).filter (v ∈ ·)).card = (U.filter (σ v ∈ ·)).card := by
      intro U v
      refine Finset.card_bij (fun e _ => Sym2.map σ e) ?_ ?_ ?_
      · intro e he
        simp only [Finset.mem_filter, Finset.mem_image] at he ⊢
        rcases he with ⟨⟨e', he', rfl⟩, hv⟩
        have hcomp : Sym2.map σ (fSym e') = e' := by
          induction e' using Sym2.ind with | _ u w => simp [fSym]
        rw [hcomp]; refine ⟨he', ?_⟩
        induction e' using Sym2.ind with
        | _ u w =>
          simp only [fSym, Sym2.map_mk, Sym2.mem_iff] at hv ⊢
          rcases hv with rfl | rfl
          · exact Or.inl (by simp)
          · exact Or.inr (by simp)
      · intro e₁ _ e₂ _ h; exact Sym2.map.injective σ.injective h
      · intro e he
        simp only [Finset.mem_filter] at he
        refine ⟨fSym e, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_image]
          refine ⟨⟨e, he.1, rfl⟩, ?_⟩
          induction e using Sym2.ind with
          | _ u w =>
            simp only [fSym, Sym2.map_mk, Sym2.mem_iff] at he ⊢
            rcases he.2 with h | h
            · exact Or.inl (by rw [← h]; simp)
            · exact Or.inr (by rw [← h]; simp)
        · induction e using Sym2.ind with | _ u w => simp [fSym]
    refine ⟨S.image fSym, T.image fSym, ?_, ?_, ?_, ?_, ?_⟩
    · intro e he; rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩; exact (hmem_edge e').mpr (hS he')
    · intro e he; rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩; exact (hmem_edge e').mpr (hT he')
    · ext e; simp only [Finset.mem_union, Finset.mem_image]
      constructor
      · rintro (⟨e', he', rfl⟩ | ⟨e', he', rfl⟩)
        · exact (hmem_edge e').mpr (hS he')
        · exact (hmem_edge e').mpr (hT he')
      · intro he
        let e' := Sym2.map σ e
        have hfe' : fSym e' = e := by induction e using Sym2.ind with | _ u w => simp [e', fSym]
        have he'G : e' ∈ S ∪ T := by rw [hST]; rw [← hfe'] at he; exact (hmem_edge e').mp he
        rcases Finset.mem_union.mp he'G with h1 | h2
        · exact Or.inl ⟨e', h1, hfe'⟩
        · exact Or.inr ⟨e', h2, hfe'⟩
    · intro v; rw [hcard_filt S v]; exact hSe (σ v)
    · intro v; rw [hcard_filt T v]; exact hTe (σ v)

lemma validMate_exists_transition {mate : Fin 16 → Fin 16} (hm : ValidMate mate) :
    ∃ x0 : Fin 5, (5 ≤ (mate ⟨x0.val, by omega⟩).val ∧ (mate ⟨x0.val, by omega⟩).val < 10) ∧
      10 ≤ (mate ⟨(x0.val + 1) % 5, by omega⟩).val := by
  let AB := Finset.univ.filter (fun x : Fin 16 => x.val < 5 ∧ 5 ≤ (mate x).val ∧ (mate x).val < 10)
  let AC := Finset.univ.filter (fun x : Fin 16 => x.val < 5 ∧ 10 ≤ (mate x).val)
  let BA := Finset.univ.filter (fun x : Fin 16 => 5 ≤ x.val ∧ x.val < 10 ∧ (mate x).val < 5)
  let BC := Finset.univ.filter (fun x : Fin 16 => 5 ≤ x.val ∧ x.val < 10 ∧ 10 ≤ (mate x).val)
  let CA := Finset.univ.filter (fun x : Fin 16 => 10 ≤ x.val ∧ (mate x).val < 5)
  let CB := Finset.univ.filter (fun x : Fin 16 => 10 ≤ x.val ∧ 5 ≤ (mate x).val ∧ (mate x).val < 10)
  let Aset := Finset.univ.filter (fun x : Fin 16 => x.val < 5)
  let Bset := Finset.univ.filter (fun x : Fin 16 => 5 ≤ x.val ∧ x.val < 10)
  let Cset := Finset.univ.filter (fun x : Fin 16 => 10 ≤ x.val)
  let crossC := Finset.univ.filter (fun x : Fin 16 => 10 ≤ x.val ∧ (mate x).val < 10)
  have hAcard : Aset.card = 5 := by decide
  have hBcard : Bset.card = 5 := by decide
  have hCcard : Cset.card = 6 := by decide
  have hA_sum : AB.card + AC.card = 5 := by
    have hd : Disjoint AB AC := Finset.disjoint_left.mpr fun x h1 h2 => by
      simp only [AB, AC, Finset.mem_filter] at h1 h2; omega
    have hu : AB ∪ AC = Aset := by
      ext x; simp only [AB, AC, Aset, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hx; have := hm.noIntA x hx; omega
    rw [← Finset.card_union_of_disjoint hd, hu, hAcard]
  have hB_sum : BA.card + BC.card = 5 := by
    have hd : Disjoint BA BC := Finset.disjoint_left.mpr fun x h1 h2 => by
      simp only [BA, BC, Finset.mem_filter] at h1 h2; omega
    have hu : BA ∪ BC = Bset := by
      ext x; simp only [BA, BC, Bset, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨h1, h2, _⟩ | ⟨h1, h2, _⟩) <;> exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; have := hm.noIntB x h1 h2; omega
    rw [← Finset.card_union_of_disjoint hd, hu, hBcard]
  have hC_sum : CA.card + CB.card = crossC.card := by
    have hd : Disjoint CA CB := Finset.disjoint_left.mpr fun x h1 h2 => by
      simp only [CA, CB, Finset.mem_filter] at h1 h2; omega
    have hu : CA ∪ CB = crossC := by
      ext x; simp only [CA, CB, crossC, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    rw [← Finset.card_union_of_disjoint hd, hu]
  have hC_le : crossC.card ≤ 6 := by
    rw [← hCcard]
    refine Finset.card_le_card fun x hx => ?_
    simp only [crossC, Cset, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hx.1
  have hAB_BA : AB.card = BA.card := by
    refine Finset.card_bij (fun x _ => mate x) ?_ (fun _ _ _ _ h => hm.invol.injective h) ?_
    · intro x hx
      simp only [AB, BA, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact ⟨hx.2.1, hx.2.2, by rw [hm.invol x]; exact hx.1⟩
    · intro y hy
      simp only [BA, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine ⟨mate y, ?_, hm.invol y⟩
      simp only [AB, Finset.mem_filter, Finset.mem_univ, true_and, hm.invol y]
      exact ⟨hy.2.2, hy.1, hy.2.1⟩
  have hAC_CA : AC.card = CA.card := by
    refine Finset.card_bij (fun x _ => mate x) ?_ (fun _ _ _ _ h => hm.invol.injective h) ?_
    · intro x hx
      simp only [AC, CA, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact ⟨hx.2, by rw [hm.invol x]; exact hx.1⟩
    · intro y hy
      simp only [CA, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine ⟨mate y, ?_, hm.invol y⟩
      simp only [AC, Finset.mem_filter, Finset.mem_univ, true_and, hm.invol y]
      exact ⟨hy.2, hy.1⟩
  have hBC_CB : BC.card = CB.card := by
    refine Finset.card_bij (fun x _ => mate x) ?_ (fun _ _ _ _ h => hm.invol.injective h) ?_
    · intro x hx
      simp only [BC, CB, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact ⟨hx.2.2, by rw [hm.invol x]; exact hx.1, by rw [hm.invol x]; exact hx.2.1⟩
    · intro y hy
      simp only [CB, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine ⟨mate y, ?_, hm.invol y⟩
      simp only [BC, Finset.mem_filter, Finset.mem_univ, true_and, hm.invol y]
      exact ⟨hy.2.1, hy.2.2, hy.1⟩
  have hC4 : 4 ≤ crossC.card := hm.crossC4
  have hAB_pos : 0 < AB.card := by omega
  have hAC_pos : 0 < AC.card := by omega
  obtain ⟨u, hu⟩ := Finset.card_pos.mp hAB_pos
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hAC_pos
  simp only [AB, Finset.mem_filter, Finset.mem_univ, true_and] at hu
  simp only [AC, Finset.mem_filter, Finset.mem_univ, true_and] at hw
  by_contra hno
  push Not at hno
  have hstep : ∀ (x : Fin 5), (mate ⟨x.val, by omega⟩).val < 10 →
      (mate ⟨(x.val + 1) % 5, by omega⟩).val < 10 := by
    intro x hx
    exact hno x ⟨hm.noIntA ⟨x.val, by omega⟩ x.isLt, hx⟩
  have hwalk : ∀ k : Nat, (mate ⟨(u.val + k) % 5, by omega⟩).val < 10 := by
    intro k
    induction k with
    | zero =>
      have heq : (⟨(u.val + 0) % 5, by omega⟩ : Fin 16) = u := Fin.ext (by dsimp only; omega)
      rw [heq]; exact hu.2.2
    | succ k ih =>
      let xk : Fin 5 := ⟨(u.val + k) % 5, Nat.mod_lt _ (by omega)⟩
      have h1 := hstep xk ih
      have heq : (⟨(xk.val + 1) % 5, by omega⟩ : Fin 16) = ⟨(u.val + (k + 1)) % 5, by omega⟩ := by
        apply Fin.ext; dsimp only [xk]; omega
      rwa [heq] at h1
  have hw_lt : (mate w).val < 10 := by
    have h1 := hwalk ((w.val + 5 - u.val) % 5)
    have heq : (⟨(u.val + (w.val + 5 - u.val) % 5) % 5, by omega⟩ : Fin 16) = w := by
      apply Fin.ext; dsimp only; omega
    rwa [heq] at h1
  omega

lemma validMate_false {mate : Fin 16 → Fin 16} (hm : ValidMate mate) : False := by
  obtain ⟨x0, ⟨hmx0_5, hmx0_10⟩, hmx1_10⟩ := validMate_exists_transition hm
  let x0_N : Fin 16 := ⟨x0.val, by omega⟩
  let x1_N : Fin 16 := ⟨(x0.val + 1) % 5, by omega⟩
  have hmx0_5' : 5 ≤ (mate x0_N).val := hmx0_5
  have hmx0_10' : (mate x0_N).val < 10 := hmx0_10
  have hmx1_10' : 10 ≤ (mate x1_N).val := hmx1_10
  let r : Fin 5 := ⟨(5 - x0.val) % 5, Nat.mod_lt _ (by omega)⟩
  let s : Fin 5 := ⟨(5 - ((mate x0_N).val - 5)) % 5, Nat.mod_lt _ (by omega)⟩
  let σA : Fin 16 ≃ Fin 16 := Equiv.ofBijective (rotA r) (Finite.injective_iff_bijective.mp (rotA_props r).1)
  let σB : Fin 16 ≃ Fin 16 := Equiv.ofBijective (rotB s) (Finite.injective_iff_bijective.mp (rotB_props s).1)
  let mA := fun x => σA (mate (σA.symm x))
  have hmA : ValidMate mA := validMate_conj hm σA (rotA_props r).2.1 (rotA_props r).2.2
  let m1 := fun x => σB (mA (σB.symm x))
  have hm1 : ValidMate m1 := validMate_conj hmA σB (rotB_props s).2.1 (rotB_props s).2.2
  have hm1_0 : m1 0 = 5 := by
    have hσA_x0 : σA x0_N = 0 := by
      apply Fin.ext; change (rotA r x0_N).val = 0
      unfold rotA; rw [dif_pos (show x0_N.val < 5 from x0.isLt)]; dsimp only [r, x0_N]; omega
    have hσB_0 : σB 0 = 0 := by
      apply Fin.ext; change (rotB s 0).val = 0; unfold rotB; simp
    have hσA_mx0 : σA (mate x0_N) = mate x0_N := by
      apply Fin.ext; change (rotA r (mate x0_N)).val = (mate x0_N).val
      unfold rotA; rw [dif_neg (by omega)]
    have hσB_mx0 : σB (mate x0_N) = 5 := by
      apply Fin.ext; change (rotB s (mate x0_N)).val = 5
      unfold rotB; rw [dif_neg (by omega), dif_pos hmx0_10']; dsimp only [s]; omega
    have h1 : σB.symm 0 = 0 := σB.symm_apply_eq.mpr hσB_0.symm
    have h2 : σA.symm 0 = x0_N := σA.symm_apply_eq.mpr hσA_x0.symm
    dsimp only [m1, mA]; rw [h1, h2, hσA_mx0, hσB_mx0]
  have hm1_1_ge : 10 ≤ (m1 1).val := by
    have hσA_x1 : σA x1_N = 1 := by
      apply Fin.ext; change (rotA r x1_N).val = 1
      unfold rotA; rw [dif_pos (by dsimp only [x1_N]; omega)]; dsimp only [r, x1_N]; omega
    have hσB_1 : σB 1 = 1 := by
      apply Fin.ext; change (rotB s 1).val = 1; unfold rotB; simp
    have hσA_mx1 : σA (mate x1_N) = mate x1_N := by
      apply Fin.ext; change (rotA r (mate x1_N)).val = (mate x1_N).val
      unfold rotA; rw [dif_neg (by omega)]
    have hσB_mx1 : σB (mate x1_N) = mate x1_N := by
      apply Fin.ext; change (rotB s (mate x1_N)).val = (mate x1_N).val
      unfold rotB; rw [dif_neg (by omega), dif_neg (by omega)]
    have h1 : σB.symm 1 = 1 := σB.symm_apply_eq.mpr hσB_1.symm
    have h2 : σA.symm 1 = x1_N := σA.symm_apply_eq.mpr hσA_x1.symm
    dsimp only [m1, mA]; rw [h1, h2, hσA_mx1, hσB_mx1]; exact hmx1_10'
  let t : Fin 6 := ⟨(6 - ((m1 1).val - 10)) % 6, Nat.mod_lt _ (by omega)⟩
  let σC : Fin 16 ≃ Fin 16 := Equiv.ofBijective (rotC t) (Finite.injective_iff_bijective.mp (rotC_props t).1)
  let m2 := fun x => σC (m1 (σC.symm x))
  have hm2 : ValidMate m2 := validMate_conj hm1 σC (rotC_props t).2.1 (rotC_props t).2.2
  have hm2_0 : m2 0 = 5 := by
    have h0 : σC 0 = 0 := by apply Fin.ext; change (rotC t 0).val = 0; unfold rotC; simp
    have h5 : σC 5 = 5 := by apply Fin.ext; change (rotC t 5).val = 5; unfold rotC; simp
    have h0s : σC.symm 0 = 0 := σC.symm_apply_eq.mpr h0.symm
    dsimp only [m2]; rw [h0s, hm1_0, h5]
  have hm2_1 : m2 1 = 10 := by
    have h1 : σC 1 = 1 := by apply Fin.ext; change (rotC t 1).val = 1; unfold rotC; simp
    have h1s : σC.symm 1 = 1 := σC.symm_apply_eq.mpr h1.symm
    have hm1_10 : σC (m1 1) = 10 := by
      apply Fin.ext; change (rotC t (m1 1)).val = 10
      unfold rotC; rw [dif_neg (by omega)]; dsimp only [t]
      have := (m1 1).isLt; omega
    dsimp only [m2]; rw [h1s, hm1_10]
  have hag1 := agrees_setPair_raw hm2.invol hm2.noFix (agrees_m0 hm2 hm2_0) 1
  rw [hm2_1] at hag1
  exact checkCert_sound hm2 cert1 (setPair m0 1 10) hag1 cert_valid_1

theorem refute {V : Type} [Fintype V] [DecidableEq V]
    (G F : SimpleGraph V) [DecidableRel G.Adj]
    (mate : V → V) {a1 a2 a3 : V} (c1 : F.Walk a1 a1) (c2 : F.Walk a2 a2) (c3 : F.Walk a3 a3)
    (hc1 : c1.IsCycle) (hc2 : c2.IsCycle) (hc3 : c3.IsCycle)
    (hl1 : c1.length = 5) (hl2 : c2.length = 5) (hl3 : c3.length = 6)
    (hdisj12 : Disjoint c1.toSubgraph.verts c2.toSubgraph.verts)
    (hdisj13 : Disjoint c1.toSubgraph.verts c3.toSubgraph.verts)
    (hdisj23 : Disjoint c2.toSubgraph.verts c3.toSubgraph.verts)
    (hcover : ∀ v : V, v ∈ c1.toSubgraph.verts ∨ v ∈ c2.toSubgraph.verts ∨ v ∈ c3.toSubgraph.verts)
    (hF : ∀ v, (F.neighborSet v).ncard = 2)
    (hm : Function.Involutive mate) (hn : ∀ v, mate v ≠ v)
    (hsep : ∀ v, ¬ F.Adj v (mate v)) (ha : ∀ u v, G.Adj u v ↔ F.Adj u v ∨ mate u = v)
    (htri : G.CliqueFree 3)
    (hcut : ∀ L : Set V,
      (∃ a, ∃ p : G.Walk a a, p.IsCycle ∧ p.toSubgraph.verts ⊆ L) →
      (∃ a, ∃ p : G.Walk a a, p.IsCycle ∧ p.toSubgraph.verts ⊆ Lᶜ) →
      4 ≤ ({f : Sym2 V | ∃ a b, f = s(a, b) ∧ a ∈ L ∧ b ∉ L ∧ G.Adj a b} : Set (Sym2 V)).ncard)
    (hNp : ¬ ∃ S T : Finset (Sym2 V), S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧
      S ∪ T = G.edgeFinset ∧ (∀ v, Even (S.filter (v ∈ ·)).card) ∧ (∀ v, Even (T.filter (v ∈ ·)).card)) :
    False := by
  classical
  let eFun : Fin 16 → V := fun x =>
    if x.val < 5 then c1.getVert x.val
    else if x.val < 10 then c2.getVert (x.val - 5)
    else c3.getVert (x.val - 10)
  have heFun_mem1 : ∀ x : Fin 16, x.val < 5 → eFun x ∈ c1.toSubgraph.verts := by
    intro x hx; dsimp only [eFun]; rw [if_pos hx]
    exact (mem_cycle_verts_iff hc1 _).mpr ⟨x.val, by omega, rfl⟩
  have heFun_mem2 : ∀ x : Fin 16, 5 ≤ x.val → x.val < 10 → eFun x ∈ c2.toSubgraph.verts := by
    intro x hx1 hx2; dsimp only [eFun]; rw [if_neg (by omega), if_pos hx2]
    exact (mem_cycle_verts_iff hc2 _).mpr ⟨x.val - 5, by omega, rfl⟩
  have heFun_mem3 : ∀ x : Fin 16, 10 ≤ x.val → eFun x ∈ c3.toSubgraph.verts := by
    intro x hx; dsimp only [eFun]; rw [if_neg (by omega), if_neg (by omega)]
    exact (mem_cycle_verts_iff hc3 _).mpr ⟨x.val - 10, by omega, rfl⟩
  have heInj : Function.Injective eFun := by
    intro x y hxy
    by_cases hx5 : x.val < 5
    · by_cases hy5 : y.val < 5
      · dsimp only [eFun] at hxy; rw [if_pos hx5, if_pos hy5] at hxy
        exact Fin.ext (cycle_getVert_inj hc1 (by omega) (by omega) hxy)
      · by_cases hy10 : y.val < 10
        · exfalso; have h1 := heFun_mem1 x hx5; have h2 := heFun_mem2 y (by omega) hy10
          rw [hxy] at h1; exact Set.disjoint_left.mp hdisj12 h1 h2
        · exfalso; have h1 := heFun_mem1 x hx5; have h2 := heFun_mem3 y (by omega)
          rw [hxy] at h1; exact Set.disjoint_left.mp hdisj13 h1 h2
    · by_cases hx10 : x.val < 10
      · by_cases hy5 : y.val < 5
        · exfalso; have h1 := heFun_mem1 y hy5; have h2 := heFun_mem2 x (by omega) hx10
          rw [← hxy] at h1; exact Set.disjoint_left.mp hdisj12 h1 h2
        · by_cases hy10 : y.val < 10
          · dsimp only [eFun] at hxy
            rw [if_neg hx5, if_pos hx10, if_neg hy5, if_pos hy10] at hxy
            have hsub := cycle_getVert_inj hc2 (by omega) (by omega) hxy
            exact Fin.ext (by omega)
          · exfalso; have h1 := heFun_mem2 x (by omega) hx10; have h2 := heFun_mem3 y (by omega)
            rw [hxy] at h1; exact Set.disjoint_left.mp hdisj23 h1 h2
      · by_cases hy5 : y.val < 5
        · exfalso; have h1 := heFun_mem1 y hy5; have h2 := heFun_mem3 x (by omega)
          rw [← hxy] at h1; exact Set.disjoint_left.mp hdisj13 h1 h2
        · by_cases hy10 : y.val < 10
          · exfalso; have h1 := heFun_mem2 y (by omega) hy10; have h2 := heFun_mem3 x (by omega)
            rw [← hxy] at h1; exact Set.disjoint_left.mp hdisj23 h1 h2
          · dsimp only [eFun] at hxy
            rw [if_neg hx5, if_neg hx10, if_neg hy5, if_neg hy10] at hxy
            have hsub := cycle_getVert_inj hc3 (by omega) (by omega) hxy
            exact Fin.ext (by omega)
  have heSurj : Function.Surjective eFun := by
    intro v
    rcases hcover v with hv1 | hv2 | hv3
    · obtain ⟨i, hi, rfl⟩ := (mem_cycle_verts_iff hc1 v).mp hv1
      refine ⟨⟨i, by omega⟩, ?_⟩; dsimp only [eFun]; rw [if_pos (by omega)]
    · obtain ⟨j, hj, rfl⟩ := (mem_cycle_verts_iff hc2 v).mp hv2
      refine ⟨⟨5 + j, by omega⟩, ?_⟩; dsimp only [eFun]; rw [if_neg (by omega), if_pos (by omega)]; simp
    · obtain ⟨k, hk, rfl⟩ := (mem_cycle_verts_iff hc3 v).mp hv3
      refine ⟨⟨10 + k, by omega⟩, ?_⟩; dsimp only [eFun]; rw [if_neg (by omega), if_neg (by omega)]; simp
  let e : Fin 16 ≃ V := Equiv.ofBijective eFun ⟨heInj, heSurj⟩
  have hF_fwd : ∀ x : Fin 16, F.Adj (e x) (e ⟨nextF x.val, nextF_ltN x.isLt⟩) := by
    intro x
    change F.Adj (eFun x) (eFun ⟨nextF x.val, nextF_ltN x.isLt⟩)
    by_cases hx5 : x.val < 5
    · have hnx : nextF x.val < 5 := by simp only [nextF, Nat.blt_eq, beq_iff_eq]; split_ifs <;> omega
      dsimp only [eFun]; rw [if_pos hx5, if_pos hnx]
      have hmod : nextF x.val = (x.val + 1) % c1.length := by
        rw [hl1]; simp only [nextF, Nat.blt_eq, beq_iff_eq]; split_ifs <;> omega
      rw [hmod]; exact cycle_adj_succ (by omega)
    · by_cases hx10 : x.val < 10
      · have hnx5 : ¬ (nextF x.val < 5) := by simp only [nextF, Nat.blt_eq, beq_iff_eq]; split_ifs <;> omega
        have hnx10 : nextF x.val < 10 := by simp only [nextF, Nat.blt_eq, beq_iff_eq]; split_ifs <;> omega
        dsimp only [eFun]; rw [if_neg hx5, if_pos hx10, if_neg hnx5, if_pos hnx10]
        have hmod : nextF x.val - 5 = ((x.val - 5) + 1) % c2.length := by
          rw [hl2]; simp only [nextF, Nat.blt_eq, beq_iff_eq]; split_ifs <;> omega
        rw [hmod]; exact cycle_adj_succ (by omega)
      · have hnx5 : ¬ (nextF x.val < 5) := by simp only [nextF, Nat.blt_eq, beq_iff_eq]; split_ifs <;> omega
        have hnx10 : ¬ (nextF x.val < 10) := by simp only [nextF, Nat.blt_eq, beq_iff_eq]; split_ifs <;> omega
        dsimp only [eFun]; rw [if_neg hx5, if_neg hx10, if_neg hnx5, if_neg hnx10]
        have hmod : nextF x.val - 10 = ((x.val - 10) + 1) % c3.length := by
          rw [hl3]; simp only [nextF, Nat.blt_eq, beq_iff_eq]; split_ifs <;> omega
        rw [hmod]; exact cycle_adj_succ (by omega)
  have hF_bwd : ∀ x : Fin 16, F.Adj (e x) (e ⟨prevF x.val, prevF_ltN x.isLt⟩) := by
    intro x
    have hpn : nextF (prevF x.val) = x.val := nextF_prevF x
    have h := hF_fwd ⟨prevF x.val, prevF_ltN x.isLt⟩
    have heq : (⟨nextF (prevF x.val), nextF_ltN (prevF_ltN x.isLt)⟩ : Fin 16) = x := Fin.ext hpn
    rw [heq] at h; exact h.symm
  have hF_iff : ∀ x y : Fin 16, F.Adj (e x) (e y) ↔ adjFB x.val y.val = true := by
    intro x y
    let p : Fin 16 := ⟨prevF x.val, prevF_ltN x.isLt⟩
    let q : Fin 16 := ⟨nextF x.val, nextF_ltN x.isLt⟩
    have hpq : e p ≠ e q := fun h => prevF_ne_nextF x (congrArg Fin.val (e.injective h))
    have hpair_sub : ({e p, e q} : Set V) ⊆ F.neighborSet (e x) := by
      intro w hw
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl
      · exact hF_bwd x
      · exact hF_fwd x
    have hpair_ncard : ({e p, e q} : Set V).ncard = 2 := Set.ncard_pair hpq
    have hnbr_eq : ({e p, e q} : Set V) = F.neighborSet (e x) :=
      Set.eq_of_subset_of_ncard_le hpair_sub (by rw [hpair_ncard, hF (e x)]) (Set.toFinite _)
    constructor
    · intro hadj
      have hmem : e y ∈ ({e p, e q} : Set V) := hnbr_eq.symm ▸ hadj
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      rcases hmem with h1 | h2
      · have hy : y = p := e.injective h1; rw [hy]; exact prevF_adjFB x
      · have hy : y = q := e.injective h2; rw [hy]; exact nextF_adjFB x
    · intro hadj
      unfold adjFB at hadj
      simp only [Bool.or_eq_true, beq_iff_eq] at hadj
      rcases hadj with h1 | h2
      · have hy : y = p := Fin.ext h1; rw [hy]; exact hF_bwd x
      · have hy : y = q := Fin.ext h2; rw [hy]; exact hF_fwd x
  let m : Fin 16 → Fin 16 := fun x => e.symm (mate (e x))
  have hm_invol : Function.Involutive m := fun x => by
    dsimp only [m]; rw [Equiv.apply_symm_apply, hm, Equiv.symm_apply_apply]
  have hm_noFix : ∀ x, m x ≠ x := fun x h => by
    have := congrArg e h; simp only [m, Equiv.apply_symm_apply] at this; exact hn (e x) this
  have hm_noF : ∀ x, adjFB x.val (m x).val = false := by
    intro x; by_contra h
    have ht : adjFB x.val (m x).val = true := Bool.eq_true_of_not_eq_false h
    have hf := (hF_iff x (m x)).mpr ht
    simp only [m, Equiv.apply_symm_apply] at hf; exact hsep (e x) hf
  have hm_noDist2 : ∀ x y : Fin 16, adjFB x.val y.val = true → adjFB y.val (m x).val = false := by
    intro x y hxy; by_contra h
    have hyz : adjFB y.val (m x).val = true := Bool.eq_true_of_not_eq_false h
    have hGxy : G.Adj (e x) (e y) := (ha _ _).mpr (Or.inl ((hF_iff x y).mpr hxy))
    have hGyz : G.Adj (e y) (e (m x)) := (ha _ _).mpr (Or.inl ((hF_iff y (m x)).mpr hyz))
    have hGxz : G.Adj (e x) (e (m x)) := (ha _ _).mpr (Or.inr (by simp [m]))
    have hne_xy : e x ≠ e y := hGxy.ne
    have hne_yz : e y ≠ e (m x) := hGyz.ne
    have hne_xz : e x ≠ e (m x) := hGxz.ne
    apply htri ({e x, e y, e (m x)} : Finset V)
    refine ⟨?_, ?_⟩
    · intro u hu v hv huv
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
      · exact absurd rfl huv
      · exact hGxy
      · exact hGxz
      · exact hGxy.symm
      · exact absurd rfl huv
      · exact hGyz
      · exact hGxz.symm
      · exact hGyz.symm
      · exact absurd rfl huv
    · rw [Finset.card_insert_of_notMem (by simp [hne_xy, hne_xz]), Finset.card_pair hne_yz]
  have hFtoG : F ≤ G := fun u v h => (ha u v).mpr (Or.inl h)
  have hm_crossC4 : 4 ≤ (Finset.univ.filter (fun x : Fin 16 => 10 ≤ x.val ∧ (m x).val < 10)).card := by
    let L : Set V := c3.toSubgraph.verts
    have hPL : ∃ u0, ∃ p : G.Walk u0 u0, p.IsCycle ∧ p.toSubgraph.verts ⊆ L := by
      refine ⟨a3, c3.mapLe hFtoG, hc3.mapLe hFtoG, ?_⟩
      intro v hv
      rw [SimpleGraph.Walk.mem_verts_toSubgraph, SimpleGraph.Walk.mapLe,
        SimpleGraph.Walk.support_map] at hv
      rcases List.mem_map.mp hv with ⟨w, hw, rfl⟩
      exact (SimpleGraph.Walk.mem_verts_toSubgraph c3).mpr hw
    have hPLc : ∃ u0, ∃ p : G.Walk u0 u0, p.IsCycle ∧ p.toSubgraph.verts ⊆ Lᶜ := by
      refine ⟨a1, c1.mapLe hFtoG, hc1.mapLe hFtoG, ?_⟩
      intro v hv
      rw [SimpleGraph.Walk.mem_verts_toSubgraph, SimpleGraph.Walk.mapLe,
        SimpleGraph.Walk.support_map] at hv
      rcases List.mem_map.mp hv with ⟨w, hw, rfl⟩
      exact Set.disjoint_left.mp hdisj13 ((SimpleGraph.Walk.mem_verts_toSubgraph c1).mpr hw)
    have hcut4 := hcut L hPL hPLc
    let crossC : Finset (Fin 16) := Finset.univ.filter (fun x : Fin 16 => 10 ≤ x.val ∧ (m x).val < 10)
    have hcut_eq : ({e0 : Sym2 V | ∃ u v, e0 = s(u, v) ∧ u ∈ L ∧ v ∉ L ∧ G.Adj u v} : Set (Sym2 V)) =
        ((crossC.image (fun x => s(e x, e (m x))) : Finset (Sym2 V)) : Set (Sym2 V)) := by
      ext e0
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_image, crossC,
        Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨u, v, rfl, haL, hbL, hab⟩
        let x := e.symm u; let y := e.symm v
        have hxC : 10 ≤ x.val := by
          by_contra h
          by_cases h5 : x.val < 5
          · have h1 := heFun_mem1 x h5; have heq : eFun x = u := e.apply_symm_apply u
            rw [heq] at h1; exact Set.disjoint_left.mp hdisj13 h1 haL
          · have h2 := heFun_mem2 x (by omega) (by omega); have heq : eFun x = u := e.apply_symm_apply u
            rw [heq] at h2; exact Set.disjoint_left.mp hdisj23 h2 haL
        have hyC : y.val < 10 := by
          by_contra h
          have h3 := heFun_mem3 y (by omega); have heq : eFun y = v := e.apply_symm_apply v
          rw [heq] at h3; exact hbL h3
        have hnotF : ¬ F.Adj u v := by
          intro hf
          have hfb : adjFB x.val y.val = true := by
            have := (hF_iff x y).mp; simp only [x, y, Equiv.apply_symm_apply] at this; exact this hf
          have hno : ∀ u0 v0 : Fin 16, 10 ≤ u0.val → v0.val < 10 → adjFB u0.val v0.val = false := by decide
          rw [hno x y hxC hyC] at hfb; cases hfb
        have hmate : mate u = v := by
          rcases (ha u v).mp hab with hf | hmt
          · exact absurd hf hnotF
          · exact hmt
        have hmx : m x = y := by dsimp only [m, x, y]; rw [Equiv.apply_symm_apply, hmate]
        refine ⟨x, ⟨hxC, by rw [hmx]; exact hyC⟩, ?_⟩
        simp [x, y, hmx]
      · rintro ⟨x, ⟨hxC, hmxC⟩, rfl⟩
        refine ⟨e x, e (m x), rfl, heFun_mem3 x hxC, ?_, (ha _ _).mpr (Or.inr (by simp [m]))⟩
        intro hmem
        by_cases h5 : (m x).val < 5
        · exact Set.disjoint_left.mp hdisj13 (heFun_mem1 (m x) h5) hmem
        · exact Set.disjoint_left.mp hdisj23 (heFun_mem2 (m x) (by omega) hmxC) hmem
    rw [hcut_eq, Set.ncard_coe_finset] at hcut4
    exact le_trans hcut4 Finset.card_image_le
  have hm_noCover : ¬ ∃ S T : Finset (Sym2 (Fin 16)),
      let GN := mkGraphRaw m hm_invol hm_noFix
      S ⊆ GN.edgeFinset ∧ T ⊆ GN.edgeFinset ∧ S ∪ T = GN.edgeFinset ∧
        (∀ v, Even (S.filter (v ∈ ·)).card) ∧ (∀ v, Even (T.filter (v ∈ ·)).card) := by
    rintro ⟨S, T, hS, hT, hST, hSe, hTe⟩
    apply hNp
    let fSym : Sym2 (Fin 16) → Sym2 V := Sym2.map e
    have hmem_edge : ∀ e0 : Sym2 (Fin 16),
        fSym e0 ∈ G.edgeFinset ↔ e0 ∈ (mkGraphRaw m hm_invol hm_noFix).edgeFinset := by
      intro e0
      induction e0 using Sym2.ind with
      | _ u v =>
        simp only [fSym, Sym2.map_mk, SimpleGraph.mem_edgeFinset]
        change G.Adj (e u) (e v) ↔ (adjFB u.val v.val = true ∨ m u = v)
        rw [ha (e u) (e v), hF_iff u v]
        constructor
        · rintro (h | h); exact Or.inl h; exact Or.inr (by dsimp only [m]; rw [h, Equiv.symm_apply_apply])
        · rintro (h | h); exact Or.inl h; exact Or.inr (by have := congrArg e h; simpa [m] using this)
    have hcard_filt : ∀ (U : Finset (Sym2 (Fin 16))) (v : V),
        ((U.image fSym).filter (v ∈ ·)).card = (U.filter (e.symm v ∈ ·)).card := by
      intro U v
      refine Finset.card_bij (fun e0 _ => Sym2.map e.symm e0) ?_ ?_ ?_
      · intro e0 he0
        simp only [Finset.mem_filter, Finset.mem_image] at he0 ⊢
        rcases he0 with ⟨⟨e', he', rfl⟩, hv⟩
        have hcomp : Sym2.map e.symm (fSym e') = e' := by
          induction e' using Sym2.ind with | _ u w => simp [fSym]
        rw [hcomp]; refine ⟨he', ?_⟩
        induction e' using Sym2.ind with
        | _ u w =>
          simp only [fSym, Sym2.map_mk, Sym2.mem_iff] at hv ⊢
          rcases hv with rfl | rfl
          · exact Or.inl (by simp)
          · exact Or.inr (by simp)
      · intro e₁ _ e₂ _ h; exact Sym2.map.injective e.symm.injective h
      · intro e0 he0
        simp only [Finset.mem_filter] at he0
        refine ⟨fSym e0, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_image]
          refine ⟨⟨e0, he0.1, rfl⟩, ?_⟩
          induction e0 using Sym2.ind with
          | _ u w =>
            simp only [fSym, Sym2.map_mk, Sym2.mem_iff] at he0 ⊢
            rcases he0.2 with h | h
            · exact Or.inl (by rw [← h]; simp)
            · exact Or.inr (by rw [← h]; simp)
        · induction e0 using Sym2.ind with | _ u w => simp [fSym]
    refine ⟨S.image fSym, T.image fSym, ?_, ?_, ?_, ?_, ?_⟩
    · intro e0 he0; rcases Finset.mem_image.mp he0 with ⟨e', he', rfl⟩; exact (hmem_edge e').mpr (hS he')
    · intro e0 he0; rcases Finset.mem_image.mp he0 with ⟨e', he', rfl⟩; exact (hmem_edge e').mpr (hT he')
    · ext e0; simp only [Finset.mem_union, Finset.mem_image]
      constructor
      · rintro (⟨e', he', rfl⟩ | ⟨e', he', rfl⟩)
        · exact (hmem_edge e').mpr (hS he')
        · exact (hmem_edge e').mpr (hT he')
      · intro he0
        let e' := Sym2.map e.symm e0
        have hfe' : fSym e' = e0 := by induction e0 using Sym2.ind with | _ u w => simp [e', fSym]
        have he'G : e' ∈ S ∪ T := by rw [hST]; rw [← hfe'] at he0; exact (hmem_edge e').mp he0
        rcases Finset.mem_union.mp he'G with h1 | h2
        · exact Or.inl ⟨e', h1, hfe'⟩
        · exact Or.inr ⟨e', h2, hfe'⟩
    · intro v; rw [hcard_filt S v]; exact hSe (e.symm v)
    · intro v; rw [hcard_filt T v]; exact hTe (e.symm v)
  exact validMate_false ⟨hm_invol, hm_noFix, hm_noF, hm_noDist2, hm_crossC4, hm_noCover⟩

end Snark16_556

namespace Order16Finish

open Finset SimpleGraph H1Dispatch

theorem reduce_shapes_16 (r : List ℕ) (hs : r.sum = 16) (hr : r ∈ H1Dispatch.shapeTable) :
    r = [5, 11] ∨ r = [7, 9] ∨ r = [4, 5, 7] ∨ r = [5, 5, 6] := by
  simp only [H1Dispatch.shapeTable, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst r <;> simp at hs ⊢

theorem main_proof :
    OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H4 := by
  classical
  intro n hn G _ _ hc htri
  subst hn
  by_contra h
  push Not at h
  rcases h with ⟨hNoTait, hCutAll⟩
  have hcut : ∀ L : Set (Fin 16),
      (∃ a, ∃ p : G.Walk a a, p.IsCycle ∧ p.toSubgraph.verts ⊆ L) →
      (∃ a, ∃ p : G.Walk a a, p.IsCycle ∧ p.toSubgraph.verts ⊆ Lᶜ) →
      4 ≤ ({f : Sym2 (Fin 16) | ∃ a b, f = s(a, b) ∧ a ∈ L ∧ b ∉ L ∧ G.Adj a b} : Set (Sym2 (Fin 16))).ncard := by
    intro L hL hLc
    have hlt := hCutAll L hL hLc
    omega
  have hNp : NoTwoEven G := by
    intro htwo
    obtain ⟨c, hc'⟩ := SmallFinish.twoRows_tait G hc htwo
    obtain ⟨v, hv⟩ := hNoTait c
    exact hv (hc' v)
  have hb : ∀ e ∈ G.edgeSet, ¬ G.IsBridge e := BridgelessFromCut.bridgeless_of_hcut G hc hcut
  have hE30 : G.edgeFinset.card < 30 := by
    have hsum := G.sum_degrees_eq_twice_card_edges
    simp only [hc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
    omega
  obtain ⟨J, hJ, hJ2⟩ := core_instantiate_small_factor G hb hc H1ShapeProofBank.H2.main
  obtain ⟨F, mate, rs, hFG, hF, hm, hn, hsep, ha, hd, hu, hshape⟩ :=
    actual_factor_dispatch_no_two_even G hc hE30 htri hNp J hJ hJ2
  have hmem_fold : ∀ (ls : List (Finset (Fin 16))) (v : Fin 16),
      v ∈ ls.foldr (· ∪ ·) ∅ ↔ ∃ s ∈ ls, v ∈ s := by
    intro ls v
    induction ls with
    | nil => simp
    | cons x xs ih =>
      simp only [List.foldr_cons, Finset.mem_union, ih, List.mem_cons, exists_eq_or_imp]
  have hsum : (rs.map FactorRing.len).sum = 16 := by
    have hbij : (Finset.univ : Finset (Fin 16)).card = (rs.map (fun r => (r.verts.toFinset).card)).sum := by
      have hdisj_f : rs.Pairwise (fun a b => Disjoint a.verts.toFinset b.verts.toFinset) := by
        refine hd.imp fun {a b} hab => ?_
        exact Finset.disjoint_left.mpr fun x h1 h2 =>
          Set.disjoint_left.mp hab (Set.mem_toFinset.mp h1) (Set.mem_toFinset.mp h2)
      have hunion : (rs.map (fun r => r.verts.toFinset)).foldr (· ∪ ·) ∅ = Finset.univ := by
        ext v
        simp only [Finset.mem_univ, iff_true]
        rw [hmem_fold]
        obtain ⟨r, hr, hvr⟩ := hu v
        exact ⟨r.verts.toFinset, List.mem_map.mpr ⟨r, hr, rfl⟩, Set.mem_toFinset.mpr hvr⟩
      have hfold : ∀ (ls : List (FactorRing F)),
          ls.Pairwise (fun a b => Disjoint a.verts.toFinset b.verts.toFinset) →
          ((ls.map (fun r : FactorRing F => r.verts.toFinset)).foldr (· ∪ ·) ∅).card =
            (ls.map (fun r : FactorRing F => r.verts.toFinset.card)).sum := by
        intro ls
        induction ls with
        | nil => intro _; rfl
        | cons x xs ih =>
          intro hpw
          rcases List.pairwise_cons.mp hpw with ⟨hx, hxs⟩
          simp only [List.map_cons, List.sum_cons]
          have hdisj_u : Disjoint x.verts.toFinset ((xs.map (fun r => r.verts.toFinset)).foldr (· ∪ ·) ∅) := by
            refine Finset.disjoint_left.mpr fun v hv1 hv2 => ?_
            rw [hmem_fold] at hv2
            rcases hv2 with ⟨s, hs, hvs⟩
            rcases List.mem_map.mp hs with ⟨y, hy, rfl⟩
            exact Finset.disjoint_left.mp (hx y hy) hv1 hvs
          change (x.verts.toFinset ∪ (xs.map (fun r => r.verts.toFinset)).foldr (· ∪ ·) ∅).card = _
          rw [Finset.card_union_of_disjoint hdisj_u, ih hxs]
      rw [← hunion, hfold rs hdisj_f]
    have hcard_len : ∀ r : FactorRing F, r.verts.toFinset.card = r.len := by
      intro r
      have himg : r.verts.toFinset = Finset.univ.image (fun i : Fin r.len => r.walk.getVert i.val) := by
        ext v
        simp only [Set.mem_toFinset, Finset.mem_image, Finset.mem_univ, true_and]
        rw [Snark16Common.mem_cycle_verts_iff r.cyclic]
        constructor
        · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, hi⟩, rfl⟩
        · rintro ⟨i, rfl⟩; exact ⟨i.val, i.isLt, rfl⟩
      rw [himg, Finset.card_image_of_injective]
      · simp
      · intro i j hij
        exact Fin.ext (Snark16Common.cycle_getVert_inj r.cyclic i.isLt j.isLt hij)
    have hmap : rs.map (fun r => r.verts.toFinset.card) = rs.map FactorRing.len :=
      List.map_congr_left fun r _ => hcard_len r
    rw [← hmap, ← hbij]
    simp
  have h4cases := reduce_shapes_16 (rs.map FactorRing.len) hsum hshape
  rcases h4cases with h511 | h79 | h457 | h556
  · cases rs with
    | nil => simp at h511
    | cons p1 rest1 =>
      cases rest1 with
      | nil => simp at h511
      | cons p2 rest2 =>
        cases rest2 with
        | cons _ _ => simp at h511
        | nil =>
          simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h511
          have hdisj : Disjoint p1.verts p2.verts := by
            simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hd
            exact hd.1
          have hcov : ∀ v : Fin 16, v ∈ p1.verts ∨ v ∈ p2.verts := by
            intro v; obtain ⟨r, hr, hvr⟩ := hu v
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl; exact Or.inl hvr; exact Or.inr hvr
          exact Snark16_5_11.refute G F mate p1.walk p2.walk p1.cyclic p2.cyclic h511.1 h511.2
            hdisj hcov hF hm hn hsep ha htri hcut hNp
  · cases rs with
    | nil => simp at h79
    | cons p1 rest1 =>
      cases rest1 with
      | nil => simp at h79
      | cons p2 rest2 =>
        cases rest2 with
        | cons _ _ => simp at h79
        | nil =>
          simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h79
          have hdisj : Disjoint p1.verts p2.verts := by
            simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hd
            exact hd.1
          have hcov : ∀ v : Fin 16, v ∈ p1.verts ∨ v ∈ p2.verts := by
            intro v; obtain ⟨r, hr, hvr⟩ := hu v
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl; exact Or.inl hvr; exact Or.inr hvr
          exact Snark16_7_9.refute G F mate p1.walk p2.walk p1.cyclic p2.cyclic h79.1 h79.2
            hdisj hcov hF hm hn hsep ha htri hcut hNp
  · cases rs with
    | nil => simp at h457
    | cons p1 rest1 =>
      cases rest1 with
      | nil => simp at h457
      | cons p2 rest2 =>
        cases rest2 with
        | nil => simp at h457
        | cons p3 rest3 =>
          cases rest3 with
          | cons _ _ => simp at h457
          | nil =>
            simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h457
            have hdisj12 : Disjoint p1.verts p2.verts := by
              simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
                forall_eq_or_imp, forall_eq] at hd
              exact hd.1.1
            have hdisj13 : Disjoint p1.verts p3.verts := by
              simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
                forall_eq_or_imp, forall_eq] at hd
              exact hd.1.2
            have hdisj23 : Disjoint p2.verts p3.verts := by
              simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
                forall_eq_or_imp, forall_eq] at hd
              exact hd.2.1
            have hcov : ∀ v : Fin 16, v ∈ p1.verts ∨ v ∈ p2.verts ∨ v ∈ p3.verts := by
              intro v; obtain ⟨r, hr, hvr⟩ := hu v
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl | rfl
              · exact Or.inl hvr
              · exact Or.inr (Or.inl hvr)
              · exact Or.inr (Or.inr hvr)
            exact Snark16_457.refute G F mate p1.walk p2.walk p3.walk p1.cyclic p2.cyclic p3.cyclic
              h457.1 h457.2.1 h457.2.2 hdisj12 hdisj13 hdisj23 hcov hF hm hn hsep ha htri hcut hNp
  · cases rs with
    | nil => simp at h556
    | cons p1 rest1 =>
      cases rest1 with
      | nil => simp at h556
      | cons p2 rest2 =>
        cases rest2 with
        | nil => simp at h556
        | cons p3 rest3 =>
          cases rest3 with
          | cons _ _ => simp at h556
          | nil =>
            simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h556
            have hdisj12 : Disjoint p1.verts p2.verts := by
              simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
                forall_eq_or_imp, forall_eq] at hd
              exact hd.1.1
            have hdisj13 : Disjoint p1.verts p3.verts := by
              simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
                forall_eq_or_imp, forall_eq] at hd
              exact hd.1.2
            have hdisj23 : Disjoint p2.verts p3.verts := by
              simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
                forall_eq_or_imp, forall_eq] at hd
              exact hd.2.1
            have hcov : ∀ v : Fin 16, v ∈ p1.verts ∨ v ∈ p2.verts ∨ v ∈ p3.verts := by
              intro v; obtain ⟨r, hr, hvr⟩ := hu v
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl | rfl
              · exact Or.inl hvr
              · exact Or.inr (Or.inl hvr)
              · exact Or.inr (Or.inr hvr)
            exact Snark16_556.refute G F mate p1.walk p2.walk p3.walk p1.cyclic p2.cyclic p3.cyclic
              h556.1 h556.2.1 h556.2.2 hdisj12 hdisj13 hdisj23 hcov hF hm hn hsep ha htri hcut hNp

end Order16Finish

theorem OMA.solution :
    OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H4 :=
  Order16Finish.main_proof
