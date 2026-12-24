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
# Connected triangle-free cubic graphs of order 14

Every connected triangle-free cubic graph on 14 vertices either admits a Tait
3-edge-coloring or contains a cycle-separating edge cut of size at most 3.
If no small cycle-separating cut exists, the graph is bridgeless, hence admits a
2-factor by Tutte's theorem; any non-even-cycle 2-factor has shape `[5, 9]`,
`[7, 7]`, or `[4, 5, 5]`, each refuted by kernel-checked Tait-2-cover and 3-cut
branch-and-bound certificates.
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

namespace Snark14Common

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
  let r : V3 Nat := ⟨14, 14, 14⟩
  let h : V3 (V3 Nat) := ⟨r, r, r⟩
  (h, h)

def pow3 : Nat → Nat
  | 0 => 1594323
  | 1 => 531441
  | 2 => 177147
  | 3 => 59049
  | 4 => 19683
  | 5 => 6561
  | 6 => 2187
  | 7 => 729
  | 8 => 243
  | 9 => 81
  | 10 => 27
  | 11 => 9
  | 12 => 3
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
  | _ => 8192

def bitB (mask x : Nat) : Bool := (mask / pow2 x) % 2 == 1

def allAssigned (m : Vec18) : Bool :=
  Nat.blt (getAt m 0) 14 && Nat.blt (getAt m 1) 14 && Nat.blt (getAt m 2) 14 &&
  Nat.blt (getAt m 3) 14 && Nat.blt (getAt m 4) 14 && Nat.blt (getAt m 5) 14 &&
  Nat.blt (getAt m 6) 14 && Nat.blt (getAt m 7) 14 && Nat.blt (getAt m 8) 14 &&
  Nat.blt (getAt m 9) 14 && Nat.blt (getAt m 10) 14 && Nat.blt (getAt m 11) 14 &&
  Nat.blt (getAt m 12) 14 && Nat.blt (getAt m 13) 14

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

lemma getAt_mEmpty (x : Fin 14) : getAt mEmpty x.val = 14 := by
  fin_cases x <;> rfl

def Agrees (mate : Fin 14 → Fin 14) (m : Vec18) : Prop :=
  (∀ x : Fin 14, getAt m x.val = 14 ∨ getAt m x.val = (mate x).val) ∧
  (∀ x y : Fin 14, getAt m x.val = y.val → getAt m y.val = x.val)

lemma agrees_setPair_raw {mate : Fin 14 → Fin 14} (hinvol : Function.Involutive mate)
    (hnoFix : ∀ x, mate x ≠ x) {m : Vec18} (hag : Agrees mate m) (u : Fin 14) :
    Agrees mate (setPair m u.val (mate u).val) := by
  have hget : ∀ x : Fin 14, getAt (setPair m u.val (mate u).val) x.val =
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

lemma agrees_mEmpty {mate : Fin 14 → Fin 14} : Agrees mate mEmpty := by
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

end Snark14Common

namespace Snark14_59

open Finset SimpleGraph Snark14Common

def m0 : Vec18 := setPair mEmpty 0 5

def prevF (x : Nat) : Nat :=
  if Nat.blt x 5 then (if x == 0 then 4 else x - 1)
  else (if x == 5 then 13 else x - 1)

def nextF (x : Nat) : Nat :=
  if Nat.blt x 5 then (if x == 4 then 0 else x + 1)
  else (if x == 13 then 5 else x + 1)

def adjFB (x y : Nat) : Bool :=
  y == prevF x || y == nextF x

def forbidB (x y : Nat) : Bool :=
  x == y || adjFB x y || adjFB (prevF x) y || adjFB (nextF x) y

def createsCross4 (m : Vec18) (u v : Nat) : Bool :=
  if Nat.blt u 5 && Nat.ble 5 v then
    let a0 := getAt m (prevF u)
    let b0 := getAt m (nextF u)
    (Nat.ble 5 a0 && Nat.blt a0 14 && (a0 == prevF v || a0 == nextF v)) ||
    (Nat.ble 5 b0 && Nat.blt b0 14 && (b0 == prevF v || b0 == nextF v))
  else if Nat.blt v 5 && Nat.ble 5 u then
    let a0 := getAt m (prevF v)
    let b0 := getAt m (nextF v)
    (Nat.ble 5 a0 && Nat.blt a0 14 && (a0 == prevF u || a0 == nextF u)) ||
    (Nat.ble 5 b0 && Nat.blt b0 14 && (b0 == prevF u || b0 == nextF u))
  else false

def countCrossPossible (m : Vec18) : Nat :=
  let c (u : Nat) : Nat :=
    let mu := getAt m u
    if mu == 14 || Nat.ble 5 mu then 1 else 0
  c 0 + c 1 + c 2 + c 3 + c 4

def evalChoice (m : Vec18) (p x : Nat) : Nat :=
  let t := (p / pow3 x) % 3
  if t == 0 then prevF x else if t == 1 then nextF x else getAt m x

def checkMatchAt (m : Vec18) (p1 p2 x : Nat) : Bool :=
  let y1 := evalChoice m p1 x
  let y2 := evalChoice m p2 x
  Nat.blt y1 14 && Nat.blt y2 14 &&
    !(y1 == x) && !(y2 == x) && !(y1 == y2) &&
    evalChoice m p1 y1 == x && evalChoice m p2 y2 == x

def checkMatchPair (m : Vec18) (p1 p2 : Nat) : Bool :=
  checkMatchAt m p1 p2 0 && checkMatchAt m p1 p2 1 && checkMatchAt m p1 p2 2 &&
  checkMatchAt m p1 p2 3 && checkMatchAt m p1 p2 4 && checkMatchAt m p1 p2 5 &&
  checkMatchAt m p1 p2 6 && checkMatchAt m p1 p2 7 && checkMatchAt m p1 p2 8 &&
  checkMatchAt m p1 p2 9 && checkMatchAt m p1 p2 10 && checkMatchAt m p1 p2 11 &&
  checkMatchAt m p1 p2 12 && checkMatchAt m p1 p2 13

def adjM (m : Vec18) (x y : Nat) : Bool :=
  adjFB x y || getAt m x == y

def checkCutAt (m : Vec18) (mask x : Nat) : Nat :=
  (if bitB mask x != bitB mask (nextF x) then 1 else 0) +
  (if bitB mask x && !(bitB mask (getAt m x)) then 1 else 0)

def checkCutSum (m : Vec18) (mask : Nat) : Nat :=
  checkCutAt m mask 0 + checkCutAt m mask 1 + checkCutAt m mask 2 + checkCutAt m mask 3 +
  checkCutAt m mask 4 + checkCutAt m mask 5 + checkCutAt m mask 6 + checkCutAt m mask 7 +
  checkCutAt m mask 8 + checkCutAt m mask 9 + checkCutAt m mask 10 + checkCutAt m mask 11 +
  checkCutAt m mask 12 + checkCutAt m mask 13

def checkCut4 (m : Vec18) (mask u0 u1 u2 u3 : Nat) : Bool :=
  allAssigned m &&
  bitB mask 0 && bitB mask 1 && bitB mask 2 && bitB mask 3 && bitB mask 4 &&
  Nat.blt u0 14 && Nat.blt u1 14 && Nat.blt u2 14 && Nat.blt u3 14 &&
  !(u0 == u1) && !(u0 == u2) && !(u0 == u3) && !(u1 == u2) && !(u1 == u3) && !(u2 == u3) &&
  !(bitB mask u0) && !(bitB mask u1) && !(bitB mask u2) && !(bitB mask u3) &&
  adjM m u0 u1 && adjM m u1 u2 && adjM m u2 u3 && adjM m u3 u0 &&
  Nat.blt (checkCutSum m mask) 4

def isCand (m : Vec18) (u v : Nat) : Bool :=
  !(forbidB u v) && getAt m v == 14 && !(createsCross4 m u v)

def validCands (m : Vec18) (u : Nat) : List Nat :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13].filter (isCand m u)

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
    Nat.blt u 14 && getAt m u == 14 &&
      checkChildren m u (validCands m u) cs
where
  checkChildren (m : Vec18) (u : Nat) : List Nat → List Cert → Bool
    | [], [] => true
    | v :: vs, c :: cs => checkCert (setPair m u v) c && checkChildren m u vs cs
    | _, _ => false

def cert7 : Cert :=
(B 2 [
  (B 10 [
    (B 11 [(M 1813330 3797463), (B 13 [(M 2015148 3893168)])]),
    (M 1268004 2012995),
    (B 3 [
      (B 11 [(M 1818228 3794753), (M 3794753 1268319)]),
      (B 4 [(M 2015183 3893448)]),
      (M 2015183 671686)])]),
  (B 11 [
    (B 3 [(M 3895878 2010160), (B 13 [(M 2015183 3893448)]), (B 8 [(M 1563284 1813615)])]),
    (B 3 [(M 4684143 671986), (B 4 [(M 2010160 4487583), (M 2111425 3794718)]), (M 3797463 1563284)]),
    (M 1268319 2010160)]),
  (B 10 [
    (B 3 [(B 8 [(M 3794718 1561381), (M 3794718 1268309)]), (M 1563564 1813330), (M 2015058 3893168)]),
    (M 1265851 2015058),
    (B 3 [
      (B 8 [(B 9 [(CUT4 511 9 10 11 12)]), (M 2010445 1268004)]),
      (M 3794753 1563564),
      (B 4 [(M 676739 1813300)])])]),
  (B 11 [(B 8 [(M 1268004 2108860), (M 1268004 3795023)]), (M 1268004 2012875), (M 1268004 2010445)]),
  (B 10 [
    (B 4 [(B 11 [(M 1563284 3797463)]), (B 8 [(M 1563284 1813615)])]),
    (B 3 [(B 9 [(B 8 [(CUT4 8447 8 9 10 11)])]), (M 1563554 3794718)]),
    (B 3 [(M 3794718 1563554), (M 4684133 676704), (M 4684133 676614)])])])

def cert8 : Cert :=
(B 2 [
  (B 11 [
    (B 4 [(B 10 [(B 9 [(CUT4 511 9 10 11 12)])]), (M 4484028 2012860)]),
    (B 3 [(B 12 [(M 4483938 2013775)]), (B 9 [(M 4483938 676709)])]),
    (B 4 [(M 4484028 2012860), (M 1813330 4684413), (M 1813300 4684413)])]),
  (B 11 [
    (B 3 [(M 2010160 3895878), (M 2114418 1262476), (B 7 [(M 2114423 1262476)])]),
    (B 3 [
      (B 13 [(M 3794718 1563689)]),
      (B 4 [(M 1819128 674431), (M 3794718 2111425)]),
      (B 4 [(M 2114408 3797463), (M 3794718 2113598)])]),
    (M 1268319 2010160)]),
  (B 3 [
    (B 4 [(M 1262476 3895968), (B 7 [(M 675331 2015058), (M 3896813 2015058)]), (M 3794718 2111290)]),
    (B 13 [(B 4 [(M 2114418 1262476), (M 1563564 1813300)]), (M 3794753 1563564)]),
    (B 4 [(B 12 [(M 4680768 1816945)]), (B 6 [(M 3794718 2111425)])]),
    (B 4 [(B 10 [(M 3896813 2015058)]), (M 676604 4484028), (M 2015058 3893168)])]),
  (B 11 [
    (B 3 [(M 3794718 2111290), (B 6 [(M 1818228 1561471), (M 675361 1818228)]), (M 1818228 1557826)]),
    (B 3 [(M 2012875 677514), (M 3797463 1557826), (B 4 [(M 2010130 4487583)])]),
    (M 1268319 2010130)]),
  (B 9 [(M 4680758 676704), (M 1818318 4680758), (M 1262476 3797553), (M 1262476 2015153)])])

def cert9 : Cert :=
(B 2 [
  (B 10 [(M 3794718 1560286), (M 1813330 4683288), (M 1267194 2013805), (M 1267194 3794753)]),
  (B 6 [
    (M 1267194 2013805),
    (B 3 [(B 13 [(M 3795023 1267194)]), (M 2015958 674431), (B 10 [(M 3797463 1813330)])]),
    (B 3 [(B 4 [(B 11 [])]), (M 2015958 674431), (M 2013775 676604)])]),
  (B 6 [
    (B 4 [(M 4484028 674416), (B 7 [(M 1267194 2112235), (M 1267194 3896813)]), (M 3794718 2111290)]),
    (M 1265041 3794718),
    (B 3 [(M 2015058 675331), (B 4 [(B 7 [(CUT4 3871 5 13 12 6)])]), (B 8 [(M 3893438 1267194)])])]),
  (B 6 [
    (B 4 [(M 4484028 674416), (B 7 [(M 1267194 2112235), (M 1267194 3896813)]), (M 3794718 2111290)]),
    (M 1265041 3794718),
    (B 3 [(M 2012875 677514), (M 3797463 1557826), (M 3794718 1560301)])]),
  (B 6 [
    (B 10 [
      (B 7 [(M 2015048 3896823), (M 2015048 675331)]),
      (B 11 [(M 1818228 675361), (B 4 [(CUT4 12415 7 8 9 10)])])]),
    (M 1265041 3794718),
    (B 3 [
      (B 8 [(M 2015048 1262581)]),
      (B 4 [(M 1813330 3797463), (M 1813300 3797463)]),
      (M 3794718 1562474)]),
    (B 8 [(M 4683293 671986), (M 1813600 4683293), (M 1265011 3795033)])])])

set_option maxHeartbeats 4000000 in
theorem cert_valid_7 : checkCert (setPair m0 1 7) cert7 = true := by decide

set_option maxHeartbeats 4000000 in
theorem cert_valid_8 : checkCert (setPair m0 1 8) cert8 = true := by decide

set_option maxHeartbeats 4000000 in
theorem cert_valid_9 : checkCert (setPair m0 1 9) cert9 = true := by decide

lemma prevF_ltN {x : Nat} (hx : x < 14) : prevF x < 14 := by
  simp only [prevF, Nat.blt_eq, beq_iff_eq]; split_ifs <;> omega

lemma nextF_ltN {x : Nat} (hx : x < 14) : nextF x < 14 := by
  simp only [nextF, Nat.blt_eq, beq_iff_eq]; split_ifs <;> omega

def cross4M1 (u : Fin 5) (v : Fin 9) (dir : Bool) (x : Fin 14) : Fin 14 :=
  if hx : x.val < 5 then
    let pos := (x.val + 5 - ((u.val + 1) % 5)) % 5
    if pos = 4 then ⟨5 + v.val, by omega⟩
    else if pos % 2 = 0 then ⟨nextF x.val, nextF_ltN x.isLt⟩
    else ⟨prevF x.val, prevF_ltN x.isLt⟩
  else
    let b0 := x.val - 5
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

def cross4M2 (u : Fin 5) (v : Fin 9) (dir : Bool) (x : Fin 14) : Fin 14 :=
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
    ∀ (u : Fin 5) (v : Fin 9) (dir : Bool) (x : Fin 14),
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

lemma adjFB_symm : ∀ x y : Fin 14, adjFB x.val y.val = adjFB y.val x.val := by decide
lemma adjFB_irrefl : ∀ x : Fin 14, adjFB x.val x.val = false := by decide
lemma prevF_adjFB : ∀ x : Fin 14, adjFB x.val (prevF x.val) = true := by decide
lemma nextF_adjFB : ∀ x : Fin 14, adjFB x.val (nextF x.val) = true := by decide
lemma nextF_prevF : ∀ x : Fin 14, nextF (prevF x.val) = x.val := by decide
lemma prevF_ne_nextF : ∀ x : Fin 14, prevF x.val ≠ nextF x.val := by decide

lemma evalChoice_entry (m : Vec18) (p x : Nat) :
    evalChoice m p x = prevF x ∨ evalChoice m p x = nextF x ∨ evalChoice m p x = getAt m x := by
  unfold evalChoice
  dsimp only
  by_cases h0 : (p / pow3 x % 3 == 0) = true
  · simp [h0]
  · by_cases h1 : (p / pow3 x % 3 == 1) = true
    · simp [h0, h1]
    · simp [h0, h1]

def mkGraphRaw (mate : Fin 14 → Fin 14) (hinvol : Function.Involutive mate)
    (hnoFix : ∀ x, mate x ≠ x) : SimpleGraph (Fin 14) where
  Adj u v := adjFB u.val v.val = true ∨ mate u = v
  symm := ⟨fun u v h => by
    rcases h with h | h
    · exact Or.inl (by rwa [adjFB_symm])
    · exact Or.inr (by rw [← h, hinvol u])⟩
  loopless := ⟨fun u h => by
    rcases h with h | h
    · rw [adjFB_irrefl] at h; exact Bool.false_ne_true h
    · exact hnoFix u h⟩

instance instDecidableRelMkGraphRaw (mate : Fin 14 → Fin 14) (hinvol : Function.Involutive mate)
    (hnoFix : ∀ x, mate x ≠ x) : DecidableRel (mkGraphRaw mate hinvol hnoFix).Adj :=
  fun u v => inferInstanceAs (Decidable (adjFB u.val v.val = true ∨ mate u = v))

structure ValidMate (mate : Fin 14 → Fin 14) : Prop where
  invol : Function.Involutive mate
  noFix : ∀ x, mate x ≠ x
  noF : ∀ x, adjFB x.val (mate x).val = false
  noDist2 : ∀ x y : Fin 14, adjFB x.val y.val = true → adjFB y.val (mate x).val = false
  cross5 : 5 ≤ (Finset.univ.filter (fun x : Fin 14 => x.val < 5 ∧ 5 ≤ (mate x).val)).card
  noCutA : ∀ (P : Fin 14 → Bool) (u0 u1 u2 u3 : Fin 14),
    (∀ x : Fin 14, x.val < 5 → P x = true) →
    u0 ≠ u1 → u0 ≠ u2 → u0 ≠ u3 → u1 ≠ u2 → u1 ≠ u3 → u2 ≠ u3 →
    P u0 = false → P u1 = false → P u2 = false → P u3 = false →
    (mkGraphRaw mate invol noFix).Adj u0 u1 →
    (mkGraphRaw mate invol noFix).Adj u1 u2 →
    (mkGraphRaw mate invol noFix).Adj u2 u3 →
    (mkGraphRaw mate invol noFix).Adj u3 u0 →
    4 ≤ ({e0 : Sym2 (Fin 14) | ∃ u v : Fin 14,
      e0 = s(u, v) ∧ P u = true ∧ P v = false ∧ (mkGraphRaw mate invol noFix).Adj u v} :
      Set (Sym2 (Fin 14))).ncard
  noCover : ¬ ∃ S T : Finset (Sym2 (Fin 14)),
    let G := mkGraphRaw mate invol noFix
    S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧ S ∪ T = G.edgeFinset ∧
      (∀ v, Even (S.filter (v ∈ ·)).card) ∧ (∀ v, Even (T.filter (v ∈ ·)).card)

def mkGraph {mate : Fin 14 → Fin 14} (hm : ValidMate mate) : SimpleGraph (Fin 14) :=
  mkGraphRaw mate hm.invol hm.noFix

instance instDecidableRelMkGraph {mate : Fin 14 → Fin 14} (hm : ValidMate mate) :
    DecidableRel (mkGraph hm).Adj :=
  instDecidableRelMkGraphRaw mate hm.invol hm.noFix

lemma mkGraph_degree {mate : Fin 14 → Fin 14} (hm : ValidMate mate)
    [DecidableRel (mkGraph hm).Adj] (v : Fin 14) :
    (mkGraph hm).degree v = 3 := by
  let p : Fin 14 := ⟨prevF v.val, prevF_ltN v.isLt⟩
  let q : Fin 14 := ⟨nextF v.val, nextF_ltN v.isLt⟩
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

lemma ValidMate.forbidB_false {mate : Fin 14 → Fin 14} (hm : ValidMate mate) (x : Fin 14) :
    forbidB x.val (mate x).val = false := by
  unfold forbidB
  have h1 : (x.val == (mate x).val) = false := beq_false_of_ne (fun h => hm.noFix x (Fin.ext h.symm))
  have h2 : adjFB x.val (mate x).val = false := hm.noF x
  have h3 : adjFB (prevF x.val) (mate x).val = false :=
    hm.noDist2 x ⟨prevF x.val, prevF_ltN x.isLt⟩ (prevF_adjFB x)
  have h4 : adjFB (nextF x.val) (mate x).val = false :=
    hm.noDist2 x ⟨nextF x.val, nextF_ltN x.isLt⟩ (nextF_adjFB x)
  simp [h1, h2, h3, h4]

lemma agrees_m0 {mate : Fin 14 → Fin 14} (hm : ValidMate mate) (h0 : mate 0 = 5) :
    Agrees mate m0 := by
  have h := agrees_setPair_raw hm.invol hm.noFix agrees_mEmpty 0
  simpa [m0, h0] using h

lemma cross4_contradiction {mate : Fin 14 → Fin 14} (hm : ValidMate mate) (u : Fin 5)
    (hmuA : 5 ≤ (mate ⟨u.val, by omega⟩).val)
    (_hmu2A : 5 ≤ (mate ⟨nextF u.val, nextF_ltN (by omega)⟩).val)
    (hadj : (mate ⟨nextF u.val, nextF_ltN (by omega)⟩).val = prevF (mate ⟨u.val, by omega⟩).val ∨
            (mate ⟨nextF u.val, nextF_ltN (by omega)⟩).val = nextF (mate ⟨u.val, by omega⟩).val) :
    False := by
  let uN : Fin 14 := ⟨u.val, by omega⟩
  have hmuA' : 5 ≤ (mate uN).val := hmuA
  let u2 : Fin 14 := ⟨nextF u.val, nextF_ltN (by omega)⟩
  let v : Fin 9 := ⟨(mate uN).val - 5, by omega⟩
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

lemma not_createsCross4 {mate : Fin 14 → Fin 14} (hm : ValidMate mate) {m : Vec18}
    (hag : Agrees mate m) (u : Fin 14) : createsCross4 m u.val (mate u).val = false := by
  by_contra h
  have htrue : createsCross4 m u.val (mate u).val = true := Bool.eq_true_of_not_eq_false h
  have hhelper : ∀ (x : Fin 14), x.val < 5 → 5 ≤ (mate x).val →
      ((let a0 := getAt m (prevF x.val)
        let b0 := getAt m (nextF x.val)
        (5 ≤ a0 ∧ a0 < 14 ∧ (a0 = prevF (mate x).val ∨ a0 = nextF (mate x).val)) ∨
        (5 ≤ b0 ∧ b0 < 14 ∧ (b0 = prevF (mate x).val ∨ b0 = nextF (mate x).val)))) → False := by
    intro x hxA hmxA hcond
    rcases hcond with ⟨hAa, hNa, hadja⟩ | ⟨hAb, hNb, hadjb⟩
    · let px : Fin 5 := ⟨prevF x.val, by simp only [prevF, Nat.blt_eq, beq_iff_eq]; split_ifs <;> omega⟩
      have hnpx : nextF px.val = x.val := nextF_prevF x
      have hpa : getAt m px.val = (mate ⟨px.val, by omega⟩).val := by
        rcases hag.1 ⟨px.val, by omega⟩ with hN | heq
        · dsimp only [px] at hN; omega
        · exact heq
      have heqx : (⟨nextF px.val, nextF_ltN (by omega)⟩ : Fin 14) = x := Fin.ext hnpx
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
      let nx : Fin 14 := ⟨nextF x.val, nextF_ltN x.isLt⟩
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

lemma not_checkMatchPair {mate : Fin 14 → Fin 14} (hm : ValidMate mate) {m : Vec18}
    (hag : Agrees mate m) (p1 p2 : Nat) : checkMatchPair m p1 p2 = false := by
  by_contra h
  have htrue : checkMatchPair m p1 p2 = true := Bool.eq_true_of_not_eq_false h
  unfold checkMatchPair at htrue
  have hall : ∀ x : Fin 14, checkMatchAt m p1 p2 x.val = true := by
    simp only [Bool.and_eq_true] at htrue
    rcases htrue with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩
    intro x
    fin_cases x <;> assumption
  have hspec : ∀ x : Fin 14,
      evalChoice m p1 x.val < 14 ∧ evalChoice m p2 x.val < 14 ∧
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
  let M₁ : Fin 14 → Fin 14 := fun x => ⟨evalChoice m p1 x.val, (hspec x).1⟩
  let M₂ : Fin 14 → Fin 14 := fun x => ⟨evalChoice m p2 x.val, (hspec x).2.1⟩
  have hadj : ∀ (p : Nat) (x : Fin 14) (hy : evalChoice m p x.val < 14),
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

lemma crossCount_le_possible {mate : Fin 14 → Fin 14} {m : Vec18} (hag : Agrees mate m) :
    (Finset.univ.filter (fun x : Fin 14 => x.val < 5 ∧ 5 ≤ (mate x).val)).card ≤
      countCrossPossible m := by
  let f : Fin 5 → Nat := fun u =>
    let mu := getAt m u.val
    if mu == 14 || Nat.ble 5 mu then 1 else 0
  have hsum : countCrossPossible m = ∑ u : Fin 5, f u := by
    unfold countCrossPossible
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, f, add_zero]
    norm_num
    omega
  rw [hsum]
  let g : Fin 5 → Nat := fun u =>
    if 5 ≤ (mate ⟨u.val, by omega⟩).val then 1 else 0
  have hcard : (Finset.univ.filter (fun x : Fin 14 => x.val < 5 ∧ 5 ≤ (mate x).val)).card =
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
    have h2' : ¬ (getAt m u.val = 14 ∨ 5 ≤ getAt m u.val) := by
      simpa [Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h2
    rcases hag.1 ⟨u.val, by omega⟩ with hN | heq
    · exact h2' (Or.inl hN)
    · exact h2' (Or.inr (by rw [heq]; exact h1))
  · exact Nat.zero_le _
  · exact le_rfl

lemma not_checkCut4 {mate : Fin 14 → Fin 14} (hm : ValidMate mate) {m : Vec18}
    (hag : Agrees mate m) (mask u0 u1 u2 u3 : Nat) : checkCut4 m mask u0 u1 u2 u3 = false := by
  by_contra h
  have htrue : checkCut4 m mask u0 u1 u2 u3 = true := Bool.eq_true_of_not_eq_false h
  unfold checkCut4 at htrue
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq, beq_eq_false_iff_ne] at htrue
  rcases htrue with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hallB, hb0⟩, hb1⟩, hb2⟩, hb3⟩, hb4⟩, hu0⟩, hu1⟩, hu2⟩, hu3⟩, h01⟩, h02⟩, h03⟩, h12⟩, h13⟩, h23⟩, hPu0⟩, hPu1⟩, hPu2⟩, hPu3⟩, ha01⟩, ha12⟩, ha23⟩, ha30⟩, hlt4⟩
  have hall : ∀ x : Fin 14, getAt m x.val = (mate x).val := by
    have hlt : ∀ x : Fin 14, getAt m x.val < 14 := by
      unfold allAssigned at hallB
      simp only [Bool.and_eq_true, Nat.blt_eq] at hallB
      rcases hallB with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩
      intro x; fin_cases x <;> assumption
    intro x
    rcases hag.1 x with hN | heq
    · have := hlt x; omega
    · exact heq
  let P : Fin 14 → Bool := fun x => bitB mask x.val
  have hPA : ∀ x : Fin 14, x.val < 5 → P x = true := by
    intro x hx
    have hcases : x.val = 0 ∨ x.val = 1 ∨ x.val = 2 ∨ x.val = 3 ∨ x.val = 4 := by omega
    rcases hcases with h | h | h | h | h <;> simp [P, h, hb0, hb1, hb2, hb3, hb4]
  let f0 : Fin 14 := ⟨u0, hu0⟩
  let f1 : Fin 14 := ⟨u1, hu1⟩
  let f2 : Fin 14 := ⟨u2, hu2⟩
  let f3 : Fin 14 := ⟨u3, hu3⟩
  have hadj_of_adjM : ∀ (x y : Fin 14), adjM m x.val y.val = true →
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
  let Fcross : Finset (Fin 14) :=
    Finset.univ.filter (fun x : Fin 14 => (P x != P ⟨nextF x.val, nextF_ltN x.isLt⟩) = true)
  let Mcross : Finset (Fin 14) :=
    Finset.univ.filter (fun x : Fin 14 => (P x && !(P (mate x))) = true)
  let coverSet : Finset (Sym2 (Fin 14)) :=
    Fcross.image (fun x => s(x, (⟨nextF x.val, nextF_ltN x.isLt⟩ : Fin 14))) ∪
    Mcross.image (fun x => s(x, mate x))
  have hsub : ({e0 : Sym2 (Fin 14) | ∃ u v : Fin 14,
      e0 = s(u, v) ∧ P u = true ∧ P v = false ∧ (mkGraphRaw mate hm.invol hm.noFix).Adj u v} :
      Set (Sym2 (Fin 14))) ⊆ (coverSet : Set (Sym2 (Fin 14))) := by
    intro e0 he0
    rcases he0 with ⟨u, v, rfl, hPu, hPv, hadj⟩
    simp only [Finset.mem_coe, coverSet, Finset.mem_union, Finset.mem_image, Fcross, Mcross,
      Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hadj with hfb | hmt
    · left
      unfold adjFB at hfb
      simp only [Bool.or_eq_true, beq_iff_eq] at hfb
      rcases hfb with hpr | hnx
      · have hnv : (⟨nextF v.val, nextF_ltN v.isLt⟩ : Fin 14) = u := Fin.ext (by
          dsimp only; rw [hpr]; exact nextF_prevF u)
        refine ⟨v, ?_, by rw [hnv, Sym2.eq_swap]⟩
        rw [hnv, hPv, hPu]; rfl
      · have hnu : (⟨nextF u.val, nextF_ltN u.isLt⟩ : Fin 14) = v := Fin.ext hnx.symm
        refine ⟨u, ?_, by rw [hnu]⟩
        rw [hnu, hPu, hPv]; rfl
    · right
      refine ⟨u, ?_, by rw [hmt]⟩
      rw [hmt, hPu, hPv]; rfl
  have hncard_le : ({e0 : Sym2 (Fin 14) | ∃ u v : Fin 14,
      e0 = s(u, v) ∧ P u = true ∧ P v = false ∧ (mkGraphRaw mate hm.invol hm.noFix).Adj u v} :
      Set (Sym2 (Fin 14))).ncard ≤ Fcross.card + Mcross.card := by
    have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_coe_finset] at h1
    have h2 : coverSet.card ≤
        (Fcross.image (fun x => s(x, (⟨nextF x.val, nextF_ltN x.isLt⟩ : Fin 14)))).card +
        (Mcross.image (fun x => s(x, mate x))).card :=
      Finset.card_union_le _ _
    have h3 := Finset.card_image_le (s := Fcross) (f := fun x => s(x, (⟨nextF x.val, nextF_ltN x.isLt⟩ : Fin 14)))
    have h4 := Finset.card_image_le (s := Mcross) (f := fun x => s(x, mate x))
    omega
  have hsum_eq : Fcross.card + Mcross.card = checkCutSum m mask := by
    have hFc : Fcross.card = ∑ x : Fin 14,
        (if (P x != P ⟨nextF x.val, nextF_ltN x.isLt⟩) = true then 1 else 0) :=
      Finset.card_filter _ _
    have hMc : Mcross.card = ∑ x : Fin 14,
        (if (P x && !(P (mate x))) = true then 1 else 0) :=
      Finset.card_filter _ _
    rw [hFc, hMc, ← Finset.sum_add_distrib]
    have hcongr : (∑ x : Fin 14,
        ((if (P x != P ⟨nextF x.val, nextF_ltN x.isLt⟩) = true then 1 else 0) +
         (if (P x && !(P (mate x))) = true then 1 else 0))) =
        ∑ x : Fin 14, checkCutAt m mask x.val := by
      refine Finset.sum_congr rfl fun x _ => ?_
      unfold checkCutAt
      dsimp only [P]
      rw [hall x]
    rw [hcongr]
    unfold checkCutSum
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, add_zero]
    change checkCutAt m mask 0 + (checkCutAt m mask 1 + (checkCutAt m mask 2 + (checkCutAt m mask 3 +
      (checkCutAt m mask 4 + (checkCutAt m mask 5 + (checkCutAt m mask 6 + (checkCutAt m mask 7 +
      (checkCutAt m mask 8 + (checkCutAt m mask 9 + (checkCutAt m mask 10 + (checkCutAt m mask 11 +
      (checkCutAt m mask 12 + checkCutAt m mask 13)))))))))))) = _
    omega
  omega

lemma checkCert_sound {mate : Fin 14 → Fin 14} (hm : ValidMate mate) :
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
    let uFin : Fin 14 := ⟨u, huN⟩
    let vFin : Fin 14 := mate uFin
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

def rotA (r : Fin 5) (x : Fin 14) : Fin 14 :=
  if h : x.val < 5 then ⟨(x.val + r.val) % 5, by omega⟩ else x

def rotB (s : Fin 9) (x : Fin 14) : Fin 14 :=
  if h : x.val < 5 then x else ⟨5 + ((x.val - 5) + s.val) % 9, by omega⟩

def flipB (x : Fin 14) : Fin 14 :=
  if h : x.val < 5 then x else ⟨5 + (9 - (x.val - 5)) % 9, by omega⟩

lemma rotA_props : ∀ r : Fin 5,
    (∀ x y : Fin 14, rotA r x = rotA r y → x = y) ∧
    (∀ x y : Fin 14, adjFB (rotA r x).val (rotA r y).val = adjFB x.val y.val) ∧
    (∀ x : Fin 14, (rotA r x).val < 5 ↔ x.val < 5) := by decide

lemma rotB_props : ∀ s : Fin 9,
    (∀ x y : Fin 14, rotB s x = rotB s y → x = y) ∧
    (∀ x y : Fin 14, adjFB (rotB s x).val (rotB s y).val = adjFB x.val y.val) ∧
    (∀ x : Fin 14, (rotB s x).val < 5 ↔ x.val < 5) := by decide

lemma flipB_props :
    (∀ x y : Fin 14, flipB x = flipB y → x = y) ∧
    (∀ x y : Fin 14, adjFB (flipB x).val (flipB y).val = adjFB x.val y.val) ∧
    (∀ x : Fin 14, (flipB x).val < 5 ↔ x.val < 5) := by decide

lemma validMate_conj {mate : Fin 14 → Fin 14} (hm : ValidMate mate)
    (σ : Fin 14 ≃ Fin 14)
    (hF : ∀ x y : Fin 14, adjFB (σ x).val (σ y).val = adjFB x.val y.val)
    (hA : ∀ x : Fin 14, (σ x).val < 5 ↔ x.val < 5) :
    ValidMate (fun x => σ (mate (σ.symm x))) := by
  have hFsymm : ∀ x y : Fin 14, adjFB (σ.symm x).val (σ.symm y).val = adjFB x.val y.val := by
    intro x y; simpa using (hF (σ.symm x) (σ.symm y)).symm
  have hAsymm : ∀ x : Fin 14, (σ.symm x).val < 5 ↔ x.val < 5 := by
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
  · have hcard : (Finset.univ.filter (fun x : Fin 14 => x.val < 5 ∧ 5 ≤ (σ (mate (σ.symm x))).val)).card =
        (Finset.univ.filter (fun x : Fin 14 => x.val < 5 ∧ 5 ≤ (mate x).val)).card := by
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
    let Q : Fin 14 → Bool := fun x => P (σ x)
    have hQA : ∀ x : Fin 14, x.val < 5 → Q x = true := fun x hx => hPA (σ x) ((hA x).mpr hx)
    have hadj_pull : ∀ a b : Fin 14,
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
    let fSym : Sym2 (Fin 14) → Sym2 (Fin 14) := Sym2.map σ
    have himg : fSym '' ({e0 : Sym2 (Fin 14) | ∃ u v : Fin 14,
        e0 = s(u, v) ∧ Q u = true ∧ Q v = false ∧ (mkGraphRaw mate hm.invol hm.noFix).Adj u v} :
        Set (Sym2 (Fin 14))) =
        ({e0 : Sym2 (Fin 14) | ∃ u v : Fin 14,
        e0 = s(u, v) ∧ P u = true ∧ P v = false ∧
        (mkGraphRaw (fun x => σ (mate (σ.symm x))) hinv' hnf').Adj u v} :
        Set (Sym2 (Fin 14))) := by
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
    let fSym : Sym2 (Fin 14) → Sym2 (Fin 14) := Sym2.map σ.symm
    have hadj_iff : ∀ u v : Fin 14,
        (adjFB u.val v.val = true ∨ mate u = v) ↔
        (adjFB (σ u).val (σ v).val = true ∨ σ (mate (σ.symm (σ u))) = σ v) := by
      intro u v; rw [hF u v, Equiv.symm_apply_apply]
      constructor
      · rintro (h | h); exact Or.inl h; exact Or.inr (congrArg σ h)
      · rintro (h | h); exact Or.inl h; exact Or.inr (σ.injective h)
    have hmem_edge : ∀ e : Sym2 (Fin 14),
        fSym e ∈ (mkGraphRaw mate hm.invol hm.noFix).edgeFinset ↔
          e ∈ (mkGraphRaw (fun x => σ (mate (σ.symm x))) hinv' hnf').edgeFinset := by
      intro e
      induction e using Sym2.ind with
      | _ u v =>
        simp only [fSym, Sym2.map_mk, SimpleGraph.mem_edgeFinset]
        change (adjFB (σ.symm u).val (σ.symm v).val = true ∨ mate (σ.symm u) = σ.symm v) ↔
          (adjFB u.val v.val = true ∨ σ (mate (σ.symm u)) = v)
        have := hadj_iff (σ.symm u) (σ.symm v); simpa using this
    have hcard_filt : ∀ (U : Finset (Sym2 (Fin 14))) (v : Fin 14),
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

lemma validMate_false {mate : Fin 14 → Fin 14} (hm : ValidMate mate) : False := by
  let P : Fin 5 → Bool := fun x => decide (5 ≤ (mate ⟨x.val, by omega⟩).val)
  have hP5 : 5 ≤ (Finset.univ.filter (fun x : Fin 5 => P x = true)).card := by
    have hcard : (Finset.univ.filter (fun x : Fin 5 => P x = true)).card =
        (Finset.univ.filter (fun x : Fin 14 => x.val < 5 ∧ 5 ≤ (mate x).val)).card := by
      refine Finset.card_bij (fun x _ => (⟨x.val, by omega⟩ : Fin 14)) ?_ ?_ ?_
      · intro x hx
        simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hx ⊢
        exact ⟨x.isLt, hx⟩
      · intro x₁ _ x₂ _ h; exact Fin.ext (congrArg (fun z : Fin 14 => z.val) h)
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        refine ⟨⟨y.val, hy.1⟩, ?_, rfl⟩
        simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
        exact hy.2
    rw [hcard]; exact hm.cross5
  obtain ⟨x0, hx0_1, hx0_2⟩ := exists_adj_of_card_ge5 P hP5
  simp only [P, decide_eq_true_eq] at hx0_1 hx0_2
  let x0_N : Fin 14 := ⟨x0.val, by omega⟩
  let x1_N : Fin 14 := ⟨(x0.val + 1) % 5, by omega⟩
  have hx0_ge : 5 ≤ (mate x0_N).val := hx0_1
  have hx1_ge : 5 ≤ (mate x1_N).val := hx0_2
  let r : Fin 5 := ⟨(5 - x0.val) % 5, Nat.mod_lt _ (by omega)⟩
  let s : Fin 9 := ⟨(9 - ((mate x0_N).val - 5)) % 9, Nat.mod_lt _ (by omega)⟩
  let σA : Fin 14 ≃ Fin 14 := Equiv.ofBijective (rotA r) (Finite.injective_iff_bijective.mp (rotA_props r).1)
  let σB : Fin 14 ≃ Fin 14 := Equiv.ofBijective (rotB s) (Finite.injective_iff_bijective.mp (rotB_props s).1)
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
  let σfB : Fin 14 ≃ Fin 14 := Equiv.ofBijective flipB (Finite.injective_iff_bijective.mp flipB_props.1)
  let m2 := fun x => σfB (m1 (σfB.symm x))
  have hm2 : ValidMate m2 := validMate_conj hm1 σfB flipB_props.2.1 flipB_props.2.2
  have hfalse_of_norm : ∀ (mn : Fin 14 → Fin 14) (hmn : ValidMate mn),
      mn 0 = 5 → 5 ≤ (mn 1).val → (mn 1).val ≤ 9 → False := by
    intro mn hmn hmn0 hge hle
    have hneA : (mn 1).val ≠ 5 := by
      intro hA0
      have h1A : mn 1 = 5 := Fin.ext hA0
      have h01 : (0 : Fin 14) = 1 := hmn.invol.injective (by rw [hmn0, h1A])
      exact (by decide : (0 : Fin 14) ≠ 1) h01
    have hneA1 : (mn 1).val ≠ 6 := by
      intro hA1
      have h0' : (⟨(0 : Fin 5).val, by omega⟩ : Fin 14) = 0 := rfl
      have h1' : (⟨nextF (0 : Fin 5).val, nextF_ltN (by omega)⟩ : Fin 14) = 1 := rfl
      exact cross4_contradiction hmn 0
        (by rw [h0', hmn0]; decide)
        (by rw [h1']; omega)
        (Or.inr (by rw [h0', h1', hmn0, hA1]; decide))
    have hag1 := agrees_setPair_raw hmn.invol hmn.noFix (agrees_m0 hmn hmn0) 1
    have hcases : (mn 1).val = 7 ∨ (mn 1).val = 8 ∨ (mn 1).val = 9 := by omega
    rcases hcases with hv7 | hv8 | hv9
    · rw [hv7] at hag1
      exact checkCert_sound hmn cert7 (setPair m0 1 7) hag1 cert_valid_7
    · rw [hv8] at hag1
      exact checkCert_sound hmn cert8 (setPair m0 1 8) hag1 cert_valid_8
    · rw [hv9] at hag1
      exact checkCert_sound hmn cert9 (setPair m0 1 9) hag1 cert_valid_9
  by_cases hle : (m1 1).val ≤ 9
  · exact hfalse_of_norm m1 hm1 hm1_0 hm1_1_ge hle
  · have hm2_0 : m2 0 = 5 := by
      have h0 : σfB 0 = 0 := by decide
      have hA0 : σfB 5 = 5 := by decide
      have h0s : σfB.symm 0 = 0 := σfB.symm_apply_eq.mpr h0.symm
      dsimp only [m2]; rw [h0s, hm1_0, hA0]
    have hm2_range : 5 ≤ (m2 1).val ∧ (m2 1).val ≤ 9 := by
      have h1 : σfB 1 = 1 := by decide
      have h1s : σfB.symm 1 = 1 := σfB.symm_apply_eq.mpr h1.symm
      dsimp only [m2]; rw [h1s]
      change 5 ≤ (flipB (m1 1)).val ∧ (flipB (m1 1)).val ≤ 9
      unfold flipB; rw [dif_neg (by omega)]
      dsimp only
      have hN := (m1 1).isLt
      omega
    exact hfalse_of_norm m2 hm2 hm2_0 hm2_range.1 hm2_range.2

theorem refute {V : Type} [Fintype V] [DecidableEq V]
    (G F : SimpleGraph V) [DecidableRel G.Adj]
    (mate : V → V) {a1 a2 : V} (c1 : F.Walk a1 a1) (c2 : F.Walk a2 a2)
    (hc1 : c1.IsCycle) (hc2 : c2.IsCycle) (hl1 : c1.length = 5) (hl2 : c2.length = 9)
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
  let eFun : Fin 14 → V := fun x =>
    if x.val < 5 then c1.getVert x.val else c2.getVert (x.val - 5)
  have heFun_mem1 : ∀ x : Fin 14, x.val < 5 → eFun x ∈ c1.toSubgraph.verts := by
    intro x hx
    dsimp only [eFun]; rw [if_pos hx]
    exact (mem_cycle_verts_iff hc1 _).mpr ⟨x.val, by omega, rfl⟩
  have heFun_mem2 : ∀ x : Fin 14, ¬ (x.val < 5) → eFun x ∈ c2.toSubgraph.verts := by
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
  let e : Fin 14 ≃ V := Equiv.ofBijective eFun ⟨heInj, heSurj⟩
  have hF_fwd : ∀ x : Fin 14, F.Adj (e x) (e ⟨nextF x.val, nextF_ltN x.isLt⟩) := by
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
  have hF_bwd : ∀ x : Fin 14, F.Adj (e x) (e ⟨prevF x.val, prevF_ltN x.isLt⟩) := by
    intro x
    have hpn : nextF (prevF x.val) = x.val := nextF_prevF x
    have h := hF_fwd ⟨prevF x.val, prevF_ltN x.isLt⟩
    have heq : (⟨nextF (prevF x.val), nextF_ltN (prevF_ltN x.isLt)⟩ : Fin 14) = x := Fin.ext hpn
    rw [heq] at h; exact h.symm
  have hF_iff : ∀ x y : Fin 14, F.Adj (e x) (e y) ↔ adjFB x.val y.val = true := by
    intro x y
    let p : Fin 14 := ⟨prevF x.val, prevF_ltN x.isLt⟩
    let q : Fin 14 := ⟨nextF x.val, nextF_ltN x.isLt⟩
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
  let m : Fin 14 → Fin 14 := fun x => e.symm (mate (e x))
  have hm_invol : Function.Involutive m := fun x => by
    dsimp only [m]; rw [Equiv.apply_symm_apply, hm, Equiv.symm_apply_apply]
  have hm_noFix : ∀ x, m x ≠ x := fun x h => by
    have := congrArg e h; simp only [m, Equiv.apply_symm_apply] at this; exact hn (e x) this
  have hm_noF : ∀ x, adjFB x.val (m x).val = false := by
    intro x; by_contra h
    have ht : adjFB x.val (m x).val = true := Bool.eq_true_of_not_eq_false h
    have hf := (hF_iff x (m x)).mpr ht
    simp only [m, Equiv.apply_symm_apply] at hf; exact hsep (e x) hf
  have hm_noDist2 : ∀ x y : Fin 14, adjFB x.val y.val = true → adjFB y.val (m x).val = false := by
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
  have hm_cross5 : 5 ≤ (Finset.univ.filter (fun x : Fin 14 => x.val < 5 ∧ 5 ≤ (m x).val)).card := by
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
    let crossSet : Finset (Fin 14) := Finset.univ.filter (fun x : Fin 14 => x.val < 5 ∧ 5 ≤ (m x).val)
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
          have hno : ∀ u0 v0 : Fin 14, u0.val < 5 → 5 ≤ v0.val → adjFB u0.val v0.val = false := by decide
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
    let AA := Finset.univ.filter (fun x : Fin 14 => x.val < 5)
    let intA := Finset.univ.filter (fun x : Fin 14 => x.val < 5 ∧ (m x).val < 5)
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
  have hm_noCutA : ∀ (P : Fin 14 → Bool) (u0 u1 u2 u3 : Fin 14),
      (∀ x : Fin 14, x.val < 5 → P x = true) →
      u0 ≠ u1 → u0 ≠ u2 → u0 ≠ u3 → u1 ≠ u2 → u1 ≠ u3 → u2 ≠ u3 →
      P u0 = false → P u1 = false → P u2 = false → P u3 = false →
      (mkGraphRaw m hm_invol hm_noFix).Adj u0 u1 →
      (mkGraphRaw m hm_invol hm_noFix).Adj u1 u2 →
      (mkGraphRaw m hm_invol hm_noFix).Adj u2 u3 →
      (mkGraphRaw m hm_invol hm_noFix).Adj u3 u0 →
      4 ≤ ({e0 : Sym2 (Fin 14) | ∃ u v : Fin 14,
        e0 = s(u, v) ∧ P u = true ∧ P v = false ∧ (mkGraphRaw m hm_invol hm_noFix).Adj u v} :
        Set (Sym2 (Fin 14))).ncard := by
    intro P u0 u1 u2 u3 hPA h01 h02 h03 h12 h13 h23 hPu0 hPu1 hPu2 hPu3 ha01 ha12 ha23 ha30
    let L : Set V := {w : V | P (e.symm w) = true}
    have hadj_G : ∀ x y : Fin 14, (mkGraphRaw m hm_invol hm_noFix).Adj x y → G.Adj (e x) (e y) := by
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
    let fSym : Sym2 (Fin 14) → Sym2 V := Sym2.map e
    have himg : fSym '' ({e0 : Sym2 (Fin 14) | ∃ u v : Fin 14,
        e0 = s(u, v) ∧ P u = true ∧ P v = false ∧ (mkGraphRaw m hm_invol hm_noFix).Adj u v} :
        Set (Sym2 (Fin 14))) =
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
  have hm_noCover : ¬ ∃ S T : Finset (Sym2 (Fin 14)),
      let GN := mkGraphRaw m hm_invol hm_noFix
      S ⊆ GN.edgeFinset ∧ T ⊆ GN.edgeFinset ∧ S ∪ T = GN.edgeFinset ∧
        (∀ v, Even (S.filter (v ∈ ·)).card) ∧ (∀ v, Even (T.filter (v ∈ ·)).card) := by
    rintro ⟨S, T, hS, hT, hST, hSe, hTe⟩
    apply hNp
    let fSym : Sym2 (Fin 14) → Sym2 V := Sym2.map e
    have hmem_edge : ∀ e0 : Sym2 (Fin 14),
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
    have hcard_filt : ∀ (U : Finset (Sym2 (Fin 14))) (v : V),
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

end Snark14_59

namespace Snark14_77

open Finset SimpleGraph Snark14Common

def m0 : Vec18 := setPair mEmpty 0 7

def prevF (x : Nat) : Nat :=
  if Nat.blt x 7 then (if x == 0 then 6 else x - 1)
  else (if x == 7 then 13 else x - 1)

def nextF (x : Nat) : Nat :=
  if Nat.blt x 7 then (if x == 6 then 0 else x + 1)
  else (if x == 13 then 7 else x + 1)

def adjFB (x y : Nat) : Bool :=
  y == prevF x || y == nextF x

def forbidB (x y : Nat) : Bool :=
  x == y || adjFB x y || adjFB (prevF x) y || adjFB (nextF x) y

def createsCross4 (m : Vec18) (u v : Nat) : Bool :=
  if Nat.blt u 7 && Nat.ble 7 v then
    let a0 := getAt m (prevF u)
    let b0 := getAt m (nextF u)
    (Nat.ble 7 a0 && Nat.blt a0 14 && (a0 == prevF v || a0 == nextF v)) ||
    (Nat.ble 7 b0 && Nat.blt b0 14 && (b0 == prevF v || b0 == nextF v))
  else if Nat.blt v 7 && Nat.ble 7 u then
    let a0 := getAt m (prevF v)
    let b0 := getAt m (nextF v)
    (Nat.ble 7 a0 && Nat.blt a0 14 && (a0 == prevF u || a0 == nextF u)) ||
    (Nat.ble 7 b0 && Nat.blt b0 14 && (b0 == prevF u || b0 == nextF u))
  else false

def countCrossPossible (m : Vec18) : Nat :=
  let c (u : Nat) : Nat :=
    let mu := getAt m u
    if mu == 14 || Nat.ble 7 mu then 1 else 0
  c 0 + c 1 + c 2 + c 3 + c 4 + c 5 + c 6

def evalChoice (m : Vec18) (p x : Nat) : Nat :=
  let t := (p / pow3 x) % 3
  if t == 0 then prevF x else if t == 1 then nextF x else getAt m x

def checkMatchAt (m : Vec18) (p1 p2 x : Nat) : Bool :=
  let y1 := evalChoice m p1 x
  let y2 := evalChoice m p2 x
  Nat.blt y1 14 && Nat.blt y2 14 &&
    !(y1 == x) && !(y2 == x) && !(y1 == y2) &&
    evalChoice m p1 y1 == x && evalChoice m p2 y2 == x

def checkMatchPair (m : Vec18) (p1 p2 : Nat) : Bool :=
  checkMatchAt m p1 p2 0 && checkMatchAt m p1 p2 1 && checkMatchAt m p1 p2 2 &&
  checkMatchAt m p1 p2 3 && checkMatchAt m p1 p2 4 && checkMatchAt m p1 p2 5 &&
  checkMatchAt m p1 p2 6 && checkMatchAt m p1 p2 7 && checkMatchAt m p1 p2 8 &&
  checkMatchAt m p1 p2 9 && checkMatchAt m p1 p2 10 && checkMatchAt m p1 p2 11 &&
  checkMatchAt m p1 p2 12 && checkMatchAt m p1 p2 13

def adjM (m : Vec18) (x y : Nat) : Bool :=
  adjFB x y || getAt m x == y

def checkCutAt (m : Vec18) (mask x : Nat) : Nat :=
  (if bitB mask x != bitB mask (nextF x) then 1 else 0) +
  (if bitB mask x && !(bitB mask (getAt m x)) then 1 else 0)

def checkCutSum (m : Vec18) (mask : Nat) : Nat :=
  checkCutAt m mask 0 + checkCutAt m mask 1 + checkCutAt m mask 2 + checkCutAt m mask 3 +
  checkCutAt m mask 4 + checkCutAt m mask 5 + checkCutAt m mask 6 + checkCutAt m mask 7 +
  checkCutAt m mask 8 + checkCutAt m mask 9 + checkCutAt m mask 10 + checkCutAt m mask 11 +
  checkCutAt m mask 12 + checkCutAt m mask 13

def checkCut4 (m : Vec18) (mask u0 u1 u2 u3 : Nat) : Bool :=
  allAssigned m &&
  bitB mask 0 && bitB mask 1 && bitB mask 2 && bitB mask 3 && bitB mask 4 && bitB mask 5 && bitB mask 6 &&
  Nat.blt u0 14 && Nat.blt u1 14 && Nat.blt u2 14 && Nat.blt u3 14 &&
  !(u0 == u1) && !(u0 == u2) && !(u0 == u3) && !(u1 == u2) && !(u1 == u3) && !(u2 == u3) &&
  !(bitB mask u0) && !(bitB mask u1) && !(bitB mask u2) && !(bitB mask u3) &&
  adjM m u0 u1 && adjM m u1 u2 && adjM m u2 u3 && adjM m u3 u0 &&
  Nat.blt (checkCutSum m mask) 4

def isCand (m : Vec18) (u v : Nat) : Bool :=
  !(forbidB u v) && getAt m v == 14 && !(createsCross4 m u v)

def validCands (m : Vec18) (u : Nat) : List Nat :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13].filter (isCand m u)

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
    Nat.blt u 14 && getAt m u == 14 &&
      checkChildren m u (validCands m u) cs
where
  checkChildren (m : Vec18) (u : Nat) : List Nat → List Cert → Bool
    | [], [] => true
    | v :: vs, c :: cs => checkCert (setPair m u v) c && checkChildren m u vs cs
    | _, _ => false

def cert9 : Cert :=
(B 2 [
  (B 13 [
    (B 10 [(M 1817704 1492455), (M 2025469 1262820)]),
    (B 10 [(M 3885878 1262820), (M 1795834 1492455)]),
    (M 1262820 3787463)]),
  (B 10 [
    (B 11 [(M 606630 2091079), (M 3787743 2091079)]),
    (B 11 [(B 3 [(M 2091049 3787743), (M 2091593 3787428)])]),
    (M 1262820 2025469),
    (M 1262820 3787463)]),
  (B 3 [
    (B 8 [(M 3863973 1817974), (B 12 [(M 2124169 3787428)]), (M 2015058 1262581)]),
    (B 6 [(B 4 [(M 1262820 2113234), (M 1262820 3886148)]), (M 3787428 2091364)]),
    (B 4 [(M 672230 4476738), (M 1262820 3885878)])]),
  (B 3 [
    (B 8 [(M 3863973 1817974), (B 11 [(M 2124169 3787428)]), (M 2014819 1262820)]),
    (B 6 [(B 5 [(M 3798398 1262820)]), (M 3787428 2091364)]),
    (B 6 [(B 4 [(M 3864018 1817974), (M 1796358 3885878)])])]),
  (B 3 [
    (M 2015048 3863973),
    (B 4 [(B 5 [(M 1817704 1492460)]), (B 5 []), (B 5 [(M 1817674 1492490)])]),
    (M 3787428 1558100),
    (B 4 [(B 5 [(M 3787428 1295416), (M 1817974 1492460)])])])])

def cert10 : Cert :=
(B 2 [
  (B 13 [
    (B 4 [(B 11 [(M 1491841 1796358)]), (M 1818318 1491841), (M 1818228 1491841)]),
    (B 8 [
      (B 11 [(M 1262206 2025993)]),
      (M 1262206 3787743),
      (B 9 [(M 1818218 672091), (M 1796448 1491841)])]),
    (M 1262855 3787428)]),
  (B 11 [
    (B 4 [(M 1262206 3886158), (B 8 [(M 2091364 3787428)]), (M 672240 4476368)]),
    (B 12 [
      (B 3 [(M 672330 1817989), (M 2091593 3787428)]),
      (B 3 [(M 2091349 3787428), (M 2091593 3787428)])]),
    (M 1262206 2025993),
    (M 1262206 3787743)]),
  (B 3 [
    (M 2014804 3863973),
    (B 4 [(B 6 [(M 2091364 3787428)]), (M 672240 4476368)]),
    (B 4 [(B 6 [(M 4454508 2014804)])]),
    (B 4 [(B 5 [(M 2014804 1295670), (M 2014804 705140)]), (M 672230 4476378)])]),
  (B 3 [
    (B 8 [(M 3863973 1817974), (B 9 [(M 3787428 1262855)]), (M 3787743 1262206)]),
    (B 4 [(M 671986 4476378), (B 5 [(M 2014504 1295660), (M 1818218 1491856)])]),
    (B 6 [(B 4 [(M 1262206 2113568)])])]),
  (B 3 [
    (M 2015048 3863973),
    (B 4 [(M 671986 4476378), (B 5 [(M 2015048 704896)])]),
    (M 3787428 1558100),
    (M 4673198 672240)])])

set_option maxHeartbeats 4000000 in
theorem cert_valid_9 : checkCert (setPair m0 1 9) cert9 = true := by decide

set_option maxHeartbeats 4000000 in
theorem cert_valid_10 : checkCert (setPair m0 1 10) cert10 = true := by decide

lemma prevF_ltN {x : Nat} (hx : x < 14) : prevF x < 14 := by
  simp only [prevF, Nat.blt_eq, beq_iff_eq]; split_ifs <;> omega

lemma nextF_ltN {x : Nat} (hx : x < 14) : nextF x < 14 := by
  simp only [nextF, Nat.blt_eq, beq_iff_eq]; split_ifs <;> omega

def cross4M1 (u : Fin 7) (v : Fin 7) (dir : Bool) (x : Fin 14) : Fin 14 :=
  if hx : x.val < 7 then
    let pos := (x.val + 7 - ((u.val + 1) % 7)) % 7
    if pos = 6 then ⟨7 + v.val, by omega⟩
    else if pos % 2 = 0 then ⟨nextF x.val, nextF_ltN x.isLt⟩
    else ⟨prevF x.val, prevF_ltN x.isLt⟩
  else
    let b0 := x.val - 7
    let pos := if dir then (b0 + 7 - v.val) % 7 else (v.val + 7 - b0) % 7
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

def cross4M2 (u : Fin 7) (v : Fin 7) (dir : Bool) (x : Fin 14) : Fin 14 :=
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
    let pos := if dir then (b0 + 7 - v.val) % 7 else (v.val + 7 - b0) % 7
    if pos = 6 then ⟨nextF u.val, nextF_ltN (by omega)⟩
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
    ∀ (u : Fin 7) (v : Fin 7) (dir : Bool) (x : Fin 14),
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

lemma adjFB_symm : ∀ x y : Fin 14, adjFB x.val y.val = adjFB y.val x.val := by decide
lemma adjFB_irrefl : ∀ x : Fin 14, adjFB x.val x.val = false := by decide
lemma prevF_adjFB : ∀ x : Fin 14, adjFB x.val (prevF x.val) = true := by decide
lemma nextF_adjFB : ∀ x : Fin 14, adjFB x.val (nextF x.val) = true := by decide
lemma nextF_prevF : ∀ x : Fin 14, nextF (prevF x.val) = x.val := by decide
lemma prevF_ne_nextF : ∀ x : Fin 14, prevF x.val ≠ nextF x.val := by decide

lemma evalChoice_entry (m : Vec18) (p x : Nat) :
    evalChoice m p x = prevF x ∨ evalChoice m p x = nextF x ∨ evalChoice m p x = getAt m x := by
  unfold evalChoice
  dsimp only
  by_cases h0 : (p / pow3 x % 3 == 0) = true
  · simp [h0]
  · by_cases h1 : (p / pow3 x % 3 == 1) = true
    · simp [h0, h1]
    · simp [h0, h1]

def mkGraphRaw (mate : Fin 14 → Fin 14) (hinvol : Function.Involutive mate)
    (hnoFix : ∀ x, mate x ≠ x) : SimpleGraph (Fin 14) where
  Adj u v := adjFB u.val v.val = true ∨ mate u = v
  symm := ⟨fun u v h => by
    rcases h with h | h
    · exact Or.inl (by rwa [adjFB_symm])
    · exact Or.inr (by rw [← h, hinvol u])⟩
  loopless := ⟨fun u h => by
    rcases h with h | h
    · rw [adjFB_irrefl] at h; exact Bool.false_ne_true h
    · exact hnoFix u h⟩

instance instDecidableRelMkGraphRaw (mate : Fin 14 → Fin 14) (hinvol : Function.Involutive mate)
    (hnoFix : ∀ x, mate x ≠ x) : DecidableRel (mkGraphRaw mate hinvol hnoFix).Adj :=
  fun u v => inferInstanceAs (Decidable (adjFB u.val v.val = true ∨ mate u = v))

structure ValidMate (mate : Fin 14 → Fin 14) : Prop where
  invol : Function.Involutive mate
  noFix : ∀ x, mate x ≠ x
  noF : ∀ x, adjFB x.val (mate x).val = false
  noDist2 : ∀ x y : Fin 14, adjFB x.val y.val = true → adjFB y.val (mate x).val = false
  cross5 : 5 ≤ (Finset.univ.filter (fun x : Fin 14 => x.val < 7 ∧ 7 ≤ (mate x).val)).card
  noCutA : ∀ (P : Fin 14 → Bool) (u0 u1 u2 u3 : Fin 14),
    (∀ x : Fin 14, x.val < 7 → P x = true) →
    u0 ≠ u1 → u0 ≠ u2 → u0 ≠ u3 → u1 ≠ u2 → u1 ≠ u3 → u2 ≠ u3 →
    P u0 = false → P u1 = false → P u2 = false → P u3 = false →
    (mkGraphRaw mate invol noFix).Adj u0 u1 →
    (mkGraphRaw mate invol noFix).Adj u1 u2 →
    (mkGraphRaw mate invol noFix).Adj u2 u3 →
    (mkGraphRaw mate invol noFix).Adj u3 u0 →
    4 ≤ ({e0 : Sym2 (Fin 14) | ∃ u v : Fin 14,
      e0 = s(u, v) ∧ P u = true ∧ P v = false ∧ (mkGraphRaw mate invol noFix).Adj u v} :
      Set (Sym2 (Fin 14))).ncard
  noCover : ¬ ∃ S T : Finset (Sym2 (Fin 14)),
    let G := mkGraphRaw mate invol noFix
    S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧ S ∪ T = G.edgeFinset ∧
      (∀ v, Even (S.filter (v ∈ ·)).card) ∧ (∀ v, Even (T.filter (v ∈ ·)).card)

def mkGraph {mate : Fin 14 → Fin 14} (hm : ValidMate mate) : SimpleGraph (Fin 14) :=
  mkGraphRaw mate hm.invol hm.noFix

instance instDecidableRelMkGraph {mate : Fin 14 → Fin 14} (hm : ValidMate mate) :
    DecidableRel (mkGraph hm).Adj :=
  instDecidableRelMkGraphRaw mate hm.invol hm.noFix

lemma mkGraph_degree {mate : Fin 14 → Fin 14} (hm : ValidMate mate)
    [DecidableRel (mkGraph hm).Adj] (v : Fin 14) :
    (mkGraph hm).degree v = 3 := by
  let p : Fin 14 := ⟨prevF v.val, prevF_ltN v.isLt⟩
  let q : Fin 14 := ⟨nextF v.val, nextF_ltN v.isLt⟩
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

lemma ValidMate.forbidB_false {mate : Fin 14 → Fin 14} (hm : ValidMate mate) (x : Fin 14) :
    forbidB x.val (mate x).val = false := by
  unfold forbidB
  have h1 : (x.val == (mate x).val) = false := beq_false_of_ne (fun h => hm.noFix x (Fin.ext h.symm))
  have h2 : adjFB x.val (mate x).val = false := hm.noF x
  have h3 : adjFB (prevF x.val) (mate x).val = false :=
    hm.noDist2 x ⟨prevF x.val, prevF_ltN x.isLt⟩ (prevF_adjFB x)
  have h4 : adjFB (nextF x.val) (mate x).val = false :=
    hm.noDist2 x ⟨nextF x.val, nextF_ltN x.isLt⟩ (nextF_adjFB x)
  simp [h1, h2, h3, h4]

lemma agrees_m0 {mate : Fin 14 → Fin 14} (hm : ValidMate mate) (h0 : mate 0 = 7) :
    Agrees mate m0 := by
  have h := agrees_setPair_raw hm.invol hm.noFix agrees_mEmpty 0
  simpa [m0, h0] using h

lemma cross4_contradiction {mate : Fin 14 → Fin 14} (hm : ValidMate mate) (u : Fin 7)
    (hmuA : 7 ≤ (mate ⟨u.val, by omega⟩).val)
    (_hmu2A : 7 ≤ (mate ⟨nextF u.val, nextF_ltN (by omega)⟩).val)
    (hadj : (mate ⟨nextF u.val, nextF_ltN (by omega)⟩).val = prevF (mate ⟨u.val, by omega⟩).val ∨
            (mate ⟨nextF u.val, nextF_ltN (by omega)⟩).val = nextF (mate ⟨u.val, by omega⟩).val) :
    False := by
  let uN : Fin 14 := ⟨u.val, by omega⟩
  have hmuA' : 7 ≤ (mate uN).val := hmuA
  let u2 : Fin 14 := ⟨nextF u.val, nextF_ltN (by omega)⟩
  let v : Fin 7 := ⟨(mate uN).val - 7, by omega⟩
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

lemma not_createsCross4 {mate : Fin 14 → Fin 14} (hm : ValidMate mate) {m : Vec18}
    (hag : Agrees mate m) (u : Fin 14) : createsCross4 m u.val (mate u).val = false := by
  by_contra h
  have htrue : createsCross4 m u.val (mate u).val = true := Bool.eq_true_of_not_eq_false h
  have hhelper : ∀ (x : Fin 14), x.val < 7 → 7 ≤ (mate x).val →
      ((let a0 := getAt m (prevF x.val)
        let b0 := getAt m (nextF x.val)
        (7 ≤ a0 ∧ a0 < 14 ∧ (a0 = prevF (mate x).val ∨ a0 = nextF (mate x).val)) ∨
        (7 ≤ b0 ∧ b0 < 14 ∧ (b0 = prevF (mate x).val ∨ b0 = nextF (mate x).val)))) → False := by
    intro x hxA hmxA hcond
    rcases hcond with ⟨hAa, hNa, hadja⟩ | ⟨hAb, hNb, hadjb⟩
    · let px : Fin 7 := ⟨prevF x.val, by simp only [prevF, Nat.blt_eq, beq_iff_eq]; split_ifs <;> omega⟩
      have hnpx : nextF px.val = x.val := nextF_prevF x
      have hpa : getAt m px.val = (mate ⟨px.val, by omega⟩).val := by
        rcases hag.1 ⟨px.val, by omega⟩ with hN | heq
        · dsimp only [px] at hN; omega
        · exact heq
      have heqx : (⟨nextF px.val, nextF_ltN (by omega)⟩ : Fin 14) = x := Fin.ext hnpx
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
      let nx : Fin 14 := ⟨nextF x.val, nextF_ltN x.isLt⟩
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

lemma not_checkMatchPair {mate : Fin 14 → Fin 14} (hm : ValidMate mate) {m : Vec18}
    (hag : Agrees mate m) (p1 p2 : Nat) : checkMatchPair m p1 p2 = false := by
  by_contra h
  have htrue : checkMatchPair m p1 p2 = true := Bool.eq_true_of_not_eq_false h
  unfold checkMatchPair at htrue
  have hall : ∀ x : Fin 14, checkMatchAt m p1 p2 x.val = true := by
    simp only [Bool.and_eq_true] at htrue
    rcases htrue with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩
    intro x
    fin_cases x <;> assumption
  have hspec : ∀ x : Fin 14,
      evalChoice m p1 x.val < 14 ∧ evalChoice m p2 x.val < 14 ∧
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
  let M₁ : Fin 14 → Fin 14 := fun x => ⟨evalChoice m p1 x.val, (hspec x).1⟩
  let M₂ : Fin 14 → Fin 14 := fun x => ⟨evalChoice m p2 x.val, (hspec x).2.1⟩
  have hadj : ∀ (p : Nat) (x : Fin 14) (hy : evalChoice m p x.val < 14),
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

lemma crossCount_le_possible {mate : Fin 14 → Fin 14} {m : Vec18} (hag : Agrees mate m) :
    (Finset.univ.filter (fun x : Fin 14 => x.val < 7 ∧ 7 ≤ (mate x).val)).card ≤
      countCrossPossible m := by
  let f : Fin 7 → Nat := fun u =>
    let mu := getAt m u.val
    if mu == 14 || Nat.ble 7 mu then 1 else 0
  have hsum : countCrossPossible m = ∑ u : Fin 7, f u := by
    unfold countCrossPossible
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, f, add_zero]
    norm_num
    omega
  rw [hsum]
  let g : Fin 7 → Nat := fun u =>
    if 7 ≤ (mate ⟨u.val, by omega⟩).val then 1 else 0
  have hcard : (Finset.univ.filter (fun x : Fin 14 => x.val < 7 ∧ 7 ≤ (mate x).val)).card =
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
    have h2' : ¬ (getAt m u.val = 14 ∨ 7 ≤ getAt m u.val) := by
      simpa [Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h2
    rcases hag.1 ⟨u.val, by omega⟩ with hN | heq
    · exact h2' (Or.inl hN)
    · exact h2' (Or.inr (by rw [heq]; exact h1))
  · exact Nat.zero_le _
  · exact le_rfl

lemma not_checkCut4 {mate : Fin 14 → Fin 14} (hm : ValidMate mate) {m : Vec18}
    (hag : Agrees mate m) (mask u0 u1 u2 u3 : Nat) : checkCut4 m mask u0 u1 u2 u3 = false := by
  by_contra h
  have htrue : checkCut4 m mask u0 u1 u2 u3 = true := Bool.eq_true_of_not_eq_false h
  unfold checkCut4 at htrue
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq, beq_eq_false_iff_ne] at htrue
  rcases htrue with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hallB, hb0⟩, hb1⟩, hb2⟩, hb3⟩, hb4⟩, hb5⟩, hb6⟩, hu0⟩, hu1⟩, hu2⟩, hu3⟩, h01⟩, h02⟩, h03⟩, h12⟩, h13⟩, h23⟩, hPu0⟩, hPu1⟩, hPu2⟩, hPu3⟩, ha01⟩, ha12⟩, ha23⟩, ha30⟩, hlt4⟩
  have hall : ∀ x : Fin 14, getAt m x.val = (mate x).val := by
    have hlt : ∀ x : Fin 14, getAt m x.val < 14 := by
      unfold allAssigned at hallB
      simp only [Bool.and_eq_true, Nat.blt_eq] at hallB
      rcases hallB with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩
      intro x; fin_cases x <;> assumption
    intro x
    rcases hag.1 x with hN | heq
    · have := hlt x; omega
    · exact heq
  let P : Fin 14 → Bool := fun x => bitB mask x.val
  have hPA : ∀ x : Fin 14, x.val < 7 → P x = true := by
    intro x hx
    have hcases : x.val = 0 ∨ x.val = 1 ∨ x.val = 2 ∨ x.val = 3 ∨ x.val = 4 ∨ x.val = 5 ∨ x.val = 6 := by omega
    rcases hcases with h | h | h | h | h | h | h <;> simp [P, h, hb0, hb1, hb2, hb3, hb4, hb5, hb6]
  let f0 : Fin 14 := ⟨u0, hu0⟩
  let f1 : Fin 14 := ⟨u1, hu1⟩
  let f2 : Fin 14 := ⟨u2, hu2⟩
  let f3 : Fin 14 := ⟨u3, hu3⟩
  have hadj_of_adjM : ∀ (x y : Fin 14), adjM m x.val y.val = true →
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
  let Fcross : Finset (Fin 14) :=
    Finset.univ.filter (fun x : Fin 14 => (P x != P ⟨nextF x.val, nextF_ltN x.isLt⟩) = true)
  let Mcross : Finset (Fin 14) :=
    Finset.univ.filter (fun x : Fin 14 => (P x && !(P (mate x))) = true)
  let coverSet : Finset (Sym2 (Fin 14)) :=
    Fcross.image (fun x => s(x, (⟨nextF x.val, nextF_ltN x.isLt⟩ : Fin 14))) ∪
    Mcross.image (fun x => s(x, mate x))
  have hsub : ({e0 : Sym2 (Fin 14) | ∃ u v : Fin 14,
      e0 = s(u, v) ∧ P u = true ∧ P v = false ∧ (mkGraphRaw mate hm.invol hm.noFix).Adj u v} :
      Set (Sym2 (Fin 14))) ⊆ (coverSet : Set (Sym2 (Fin 14))) := by
    intro e0 he0
    rcases he0 with ⟨u, v, rfl, hPu, hPv, hadj⟩
    simp only [Finset.mem_coe, coverSet, Finset.mem_union, Finset.mem_image, Fcross, Mcross,
      Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hadj with hfb | hmt
    · left
      unfold adjFB at hfb
      simp only [Bool.or_eq_true, beq_iff_eq] at hfb
      rcases hfb with hpr | hnx
      · have hnv : (⟨nextF v.val, nextF_ltN v.isLt⟩ : Fin 14) = u := Fin.ext (by
          dsimp only; rw [hpr]; exact nextF_prevF u)
        refine ⟨v, ?_, by rw [hnv, Sym2.eq_swap]⟩
        rw [hnv, hPv, hPu]; rfl
      · have hnu : (⟨nextF u.val, nextF_ltN u.isLt⟩ : Fin 14) = v := Fin.ext hnx.symm
        refine ⟨u, ?_, by rw [hnu]⟩
        rw [hnu, hPu, hPv]; rfl
    · right
      refine ⟨u, ?_, by rw [hmt]⟩
      rw [hmt, hPu, hPv]; rfl
  have hncard_le : ({e0 : Sym2 (Fin 14) | ∃ u v : Fin 14,
      e0 = s(u, v) ∧ P u = true ∧ P v = false ∧ (mkGraphRaw mate hm.invol hm.noFix).Adj u v} :
      Set (Sym2 (Fin 14))).ncard ≤ Fcross.card + Mcross.card := by
    have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_coe_finset] at h1
    have h2 : coverSet.card ≤
        (Fcross.image (fun x => s(x, (⟨nextF x.val, nextF_ltN x.isLt⟩ : Fin 14)))).card +
        (Mcross.image (fun x => s(x, mate x))).card :=
      Finset.card_union_le _ _
    have h3 := Finset.card_image_le (s := Fcross) (f := fun x => s(x, (⟨nextF x.val, nextF_ltN x.isLt⟩ : Fin 14)))
    have h4 := Finset.card_image_le (s := Mcross) (f := fun x => s(x, mate x))
    omega
  have hsum_eq : Fcross.card + Mcross.card = checkCutSum m mask := by
    have hFc : Fcross.card = ∑ x : Fin 14,
        (if (P x != P ⟨nextF x.val, nextF_ltN x.isLt⟩) = true then 1 else 0) :=
      Finset.card_filter _ _
    have hMc : Mcross.card = ∑ x : Fin 14,
        (if (P x && !(P (mate x))) = true then 1 else 0) :=
      Finset.card_filter _ _
    rw [hFc, hMc, ← Finset.sum_add_distrib]
    have hcongr : (∑ x : Fin 14,
        ((if (P x != P ⟨nextF x.val, nextF_ltN x.isLt⟩) = true then 1 else 0) +
         (if (P x && !(P (mate x))) = true then 1 else 0))) =
        ∑ x : Fin 14, checkCutAt m mask x.val := by
      refine Finset.sum_congr rfl fun x _ => ?_
      unfold checkCutAt
      dsimp only [P]
      rw [hall x]
    rw [hcongr]
    unfold checkCutSum
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, add_zero]
    change checkCutAt m mask 0 + (checkCutAt m mask 1 + (checkCutAt m mask 2 + (checkCutAt m mask 3 +
      (checkCutAt m mask 4 + (checkCutAt m mask 5 + (checkCutAt m mask 6 + (checkCutAt m mask 7 +
      (checkCutAt m mask 8 + (checkCutAt m mask 9 + (checkCutAt m mask 10 + (checkCutAt m mask 11 +
      (checkCutAt m mask 12 + checkCutAt m mask 13)))))))))))) = _
    omega
  omega

lemma checkCert_sound {mate : Fin 14 → Fin 14} (hm : ValidMate mate) :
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
    let uFin : Fin 14 := ⟨u, huN⟩
    let vFin : Fin 14 := mate uFin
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

def rotA (r : Fin 7) (x : Fin 14) : Fin 14 :=
  if h : x.val < 7 then ⟨(x.val + r.val) % 7, by omega⟩ else x

def rotB (s : Fin 7) (x : Fin 14) : Fin 14 :=
  if h : x.val < 7 then x else ⟨7 + ((x.val - 7) + s.val) % 7, by omega⟩

def flipB (x : Fin 14) : Fin 14 :=
  if h : x.val < 7 then x else ⟨7 + (7 - (x.val - 7)) % 7, by omega⟩

lemma rotA_props : ∀ r : Fin 7,
    (∀ x y : Fin 14, rotA r x = rotA r y → x = y) ∧
    (∀ x y : Fin 14, adjFB (rotA r x).val (rotA r y).val = adjFB x.val y.val) ∧
    (∀ x : Fin 14, (rotA r x).val < 7 ↔ x.val < 7) := by decide

lemma rotB_props : ∀ s : Fin 7,
    (∀ x y : Fin 14, rotB s x = rotB s y → x = y) ∧
    (∀ x y : Fin 14, adjFB (rotB s x).val (rotB s y).val = adjFB x.val y.val) ∧
    (∀ x : Fin 14, (rotB s x).val < 7 ↔ x.val < 7) := by decide

lemma flipB_props :
    (∀ x y : Fin 14, flipB x = flipB y → x = y) ∧
    (∀ x y : Fin 14, adjFB (flipB x).val (flipB y).val = adjFB x.val y.val) ∧
    (∀ x : Fin 14, (flipB x).val < 7 ↔ x.val < 7) := by decide

lemma validMate_conj {mate : Fin 14 → Fin 14} (hm : ValidMate mate)
    (σ : Fin 14 ≃ Fin 14)
    (hF : ∀ x y : Fin 14, adjFB (σ x).val (σ y).val = adjFB x.val y.val)
    (hA : ∀ x : Fin 14, (σ x).val < 7 ↔ x.val < 7) :
    ValidMate (fun x => σ (mate (σ.symm x))) := by
  have hFsymm : ∀ x y : Fin 14, adjFB (σ.symm x).val (σ.symm y).val = adjFB x.val y.val := by
    intro x y; simpa using (hF (σ.symm x) (σ.symm y)).symm
  have hAsymm : ∀ x : Fin 14, (σ.symm x).val < 7 ↔ x.val < 7 := by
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
  · have hcard : (Finset.univ.filter (fun x : Fin 14 => x.val < 7 ∧ 7 ≤ (σ (mate (σ.symm x))).val)).card =
        (Finset.univ.filter (fun x : Fin 14 => x.val < 7 ∧ 7 ≤ (mate x).val)).card := by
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
    let Q : Fin 14 → Bool := fun x => P (σ x)
    have hQA : ∀ x : Fin 14, x.val < 7 → Q x = true := fun x hx => hPA (σ x) ((hA x).mpr hx)
    have hadj_pull : ∀ a b : Fin 14,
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
    let fSym : Sym2 (Fin 14) → Sym2 (Fin 14) := Sym2.map σ
    have himg : fSym '' ({e0 : Sym2 (Fin 14) | ∃ u v : Fin 14,
        e0 = s(u, v) ∧ Q u = true ∧ Q v = false ∧ (mkGraphRaw mate hm.invol hm.noFix).Adj u v} :
        Set (Sym2 (Fin 14))) =
        ({e0 : Sym2 (Fin 14) | ∃ u v : Fin 14,
        e0 = s(u, v) ∧ P u = true ∧ P v = false ∧
        (mkGraphRaw (fun x => σ (mate (σ.symm x))) hinv' hnf').Adj u v} :
        Set (Sym2 (Fin 14))) := by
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
    let fSym : Sym2 (Fin 14) → Sym2 (Fin 14) := Sym2.map σ.symm
    have hadj_iff : ∀ u v : Fin 14,
        (adjFB u.val v.val = true ∨ mate u = v) ↔
        (adjFB (σ u).val (σ v).val = true ∨ σ (mate (σ.symm (σ u))) = σ v) := by
      intro u v; rw [hF u v, Equiv.symm_apply_apply]
      constructor
      · rintro (h | h); exact Or.inl h; exact Or.inr (congrArg σ h)
      · rintro (h | h); exact Or.inl h; exact Or.inr (σ.injective h)
    have hmem_edge : ∀ e : Sym2 (Fin 14),
        fSym e ∈ (mkGraphRaw mate hm.invol hm.noFix).edgeFinset ↔
          e ∈ (mkGraphRaw (fun x => σ (mate (σ.symm x))) hinv' hnf').edgeFinset := by
      intro e
      induction e using Sym2.ind with
      | _ u v =>
        simp only [fSym, Sym2.map_mk, SimpleGraph.mem_edgeFinset]
        change (adjFB (σ.symm u).val (σ.symm v).val = true ∨ mate (σ.symm u) = σ.symm v) ↔
          (adjFB u.val v.val = true ∨ σ (mate (σ.symm u)) = v)
        have := hadj_iff (σ.symm u) (σ.symm v); simpa using this
    have hcard_filt : ∀ (U : Finset (Sym2 (Fin 14))) (v : Fin 14),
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

lemma validMate_false {mate : Fin 14 → Fin 14} (hm : ValidMate mate) : False := by
  let P : Fin 7 → Bool := fun x => decide (7 ≤ (mate ⟨x.val, by omega⟩).val)
  have hP5 : 5 ≤ (Finset.univ.filter (fun x : Fin 7 => P x = true)).card := by
    have hcard : (Finset.univ.filter (fun x : Fin 7 => P x = true)).card =
        (Finset.univ.filter (fun x : Fin 14 => x.val < 7 ∧ 7 ≤ (mate x).val)).card := by
      refine Finset.card_bij (fun x _ => (⟨x.val, by omega⟩ : Fin 14)) ?_ ?_ ?_
      · intro x hx
        simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hx ⊢
        exact ⟨x.isLt, hx⟩
      · intro x₁ _ x₂ _ h; exact Fin.ext (congrArg (fun z : Fin 14 => z.val) h)
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        refine ⟨⟨y.val, hy.1⟩, ?_, rfl⟩
        simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
        exact hy.2
    rw [hcard]; exact hm.cross5
  obtain ⟨x0, hx0_1, hx0_2⟩ := exists_adj_of_card_ge5 P hP5
  simp only [P, decide_eq_true_eq] at hx0_1 hx0_2
  let x0_N : Fin 14 := ⟨x0.val, by omega⟩
  let x1_N : Fin 14 := ⟨(x0.val + 1) % 7, by omega⟩
  have hx0_ge : 7 ≤ (mate x0_N).val := hx0_1
  have hx1_ge : 7 ≤ (mate x1_N).val := hx0_2
  let r : Fin 7 := ⟨(7 - x0.val) % 7, Nat.mod_lt _ (by omega)⟩
  let s : Fin 7 := ⟨(7 - ((mate x0_N).val - 7)) % 7, Nat.mod_lt _ (by omega)⟩
  let σA : Fin 14 ≃ Fin 14 := Equiv.ofBijective (rotA r) (Finite.injective_iff_bijective.mp (rotA_props r).1)
  let σB : Fin 14 ≃ Fin 14 := Equiv.ofBijective (rotB s) (Finite.injective_iff_bijective.mp (rotB_props s).1)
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
  let σfB : Fin 14 ≃ Fin 14 := Equiv.ofBijective flipB (Finite.injective_iff_bijective.mp flipB_props.1)
  let m2 := fun x => σfB (m1 (σfB.symm x))
  have hm2 : ValidMate m2 := validMate_conj hm1 σfB flipB_props.2.1 flipB_props.2.2
  have hfalse_of_norm : ∀ (mn : Fin 14 → Fin 14) (hmn : ValidMate mn),
      mn 0 = 7 → 7 ≤ (mn 1).val → (mn 1).val ≤ 10 → False := by
    intro mn hmn hmn0 hge hle
    have hneA : (mn 1).val ≠ 7 := by
      intro hA0
      have h1A : mn 1 = 7 := Fin.ext hA0
      have h01 : (0 : Fin 14) = 1 := hmn.invol.injective (by rw [hmn0, h1A])
      exact (by decide : (0 : Fin 14) ≠ 1) h01
    have hneA1 : (mn 1).val ≠ 8 := by
      intro hA1
      have h0' : (⟨(0 : Fin 7).val, by omega⟩ : Fin 14) = 0 := rfl
      have h1' : (⟨nextF (0 : Fin 7).val, nextF_ltN (by omega)⟩ : Fin 14) = 1 := rfl
      exact cross4_contradiction hmn 0
        (by rw [h0', hmn0]; decide)
        (by rw [h1']; omega)
        (Or.inr (by rw [h0', h1', hmn0, hA1]; decide))
    have hag1 := agrees_setPair_raw hmn.invol hmn.noFix (agrees_m0 hmn hmn0) 1
    have hcases : (mn 1).val = 9 ∨ (mn 1).val = 10 := by omega
    rcases hcases with hv9 | hv10
    · rw [hv9] at hag1
      exact checkCert_sound hmn cert9 (setPair m0 1 9) hag1 cert_valid_9
    · rw [hv10] at hag1
      exact checkCert_sound hmn cert10 (setPair m0 1 10) hag1 cert_valid_10
  by_cases hle : (m1 1).val ≤ 10
  · exact hfalse_of_norm m1 hm1 hm1_0 hm1_1_ge hle
  · have hm2_0 : m2 0 = 7 := by
      have h0 : σfB 0 = 0 := by decide
      have hA0 : σfB 7 = 7 := by decide
      have h0s : σfB.symm 0 = 0 := σfB.symm_apply_eq.mpr h0.symm
      dsimp only [m2]; rw [h0s, hm1_0, hA0]
    have hm2_range : 7 ≤ (m2 1).val ∧ (m2 1).val ≤ 10 := by
      have h1 : σfB 1 = 1 := by decide
      have h1s : σfB.symm 1 = 1 := σfB.symm_apply_eq.mpr h1.symm
      dsimp only [m2]; rw [h1s]
      change 7 ≤ (flipB (m1 1)).val ∧ (flipB (m1 1)).val ≤ 10
      unfold flipB; rw [dif_neg (by omega)]
      dsimp only
      have hN := (m1 1).isLt
      omega
    exact hfalse_of_norm m2 hm2 hm2_0 hm2_range.1 hm2_range.2

theorem refute {V : Type} [Fintype V] [DecidableEq V]
    (G F : SimpleGraph V) [DecidableRel G.Adj]
    (mate : V → V) {a1 a2 : V} (c1 : F.Walk a1 a1) (c2 : F.Walk a2 a2)
    (hc1 : c1.IsCycle) (hc2 : c2.IsCycle) (hl1 : c1.length = 7) (hl2 : c2.length = 7)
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
  let eFun : Fin 14 → V := fun x =>
    if x.val < 7 then c1.getVert x.val else c2.getVert (x.val - 7)
  have heFun_mem1 : ∀ x : Fin 14, x.val < 7 → eFun x ∈ c1.toSubgraph.verts := by
    intro x hx
    dsimp only [eFun]; rw [if_pos hx]
    exact (mem_cycle_verts_iff hc1 _).mpr ⟨x.val, by omega, rfl⟩
  have heFun_mem2 : ∀ x : Fin 14, ¬ (x.val < 7) → eFun x ∈ c2.toSubgraph.verts := by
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
  let e : Fin 14 ≃ V := Equiv.ofBijective eFun ⟨heInj, heSurj⟩
  have hF_fwd : ∀ x : Fin 14, F.Adj (e x) (e ⟨nextF x.val, nextF_ltN x.isLt⟩) := by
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
  have hF_bwd : ∀ x : Fin 14, F.Adj (e x) (e ⟨prevF x.val, prevF_ltN x.isLt⟩) := by
    intro x
    have hpn : nextF (prevF x.val) = x.val := nextF_prevF x
    have h := hF_fwd ⟨prevF x.val, prevF_ltN x.isLt⟩
    have heq : (⟨nextF (prevF x.val), nextF_ltN (prevF_ltN x.isLt)⟩ : Fin 14) = x := Fin.ext hpn
    rw [heq] at h; exact h.symm
  have hF_iff : ∀ x y : Fin 14, F.Adj (e x) (e y) ↔ adjFB x.val y.val = true := by
    intro x y
    let p : Fin 14 := ⟨prevF x.val, prevF_ltN x.isLt⟩
    let q : Fin 14 := ⟨nextF x.val, nextF_ltN x.isLt⟩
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
  let m : Fin 14 → Fin 14 := fun x => e.symm (mate (e x))
  have hm_invol : Function.Involutive m := fun x => by
    dsimp only [m]; rw [Equiv.apply_symm_apply, hm, Equiv.symm_apply_apply]
  have hm_noFix : ∀ x, m x ≠ x := fun x h => by
    have := congrArg e h; simp only [m, Equiv.apply_symm_apply] at this; exact hn (e x) this
  have hm_noF : ∀ x, adjFB x.val (m x).val = false := by
    intro x; by_contra h
    have ht : adjFB x.val (m x).val = true := Bool.eq_true_of_not_eq_false h
    have hf := (hF_iff x (m x)).mpr ht
    simp only [m, Equiv.apply_symm_apply] at hf; exact hsep (e x) hf
  have hm_noDist2 : ∀ x y : Fin 14, adjFB x.val y.val = true → adjFB y.val (m x).val = false := by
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
  have hm_cross5 : 5 ≤ (Finset.univ.filter (fun x : Fin 14 => x.val < 7 ∧ 7 ≤ (m x).val)).card := by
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
    let crossSet : Finset (Fin 14) := Finset.univ.filter (fun x : Fin 14 => x.val < 7 ∧ 7 ≤ (m x).val)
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
          have hno : ∀ u0 v0 : Fin 14, u0.val < 7 → 7 ≤ v0.val → adjFB u0.val v0.val = false := by decide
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
    let AA := Finset.univ.filter (fun x : Fin 14 => x.val < 7)
    let intA := Finset.univ.filter (fun x : Fin 14 => x.val < 7 ∧ (m x).val < 7)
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
  have hm_noCutA : ∀ (P : Fin 14 → Bool) (u0 u1 u2 u3 : Fin 14),
      (∀ x : Fin 14, x.val < 7 → P x = true) →
      u0 ≠ u1 → u0 ≠ u2 → u0 ≠ u3 → u1 ≠ u2 → u1 ≠ u3 → u2 ≠ u3 →
      P u0 = false → P u1 = false → P u2 = false → P u3 = false →
      (mkGraphRaw m hm_invol hm_noFix).Adj u0 u1 →
      (mkGraphRaw m hm_invol hm_noFix).Adj u1 u2 →
      (mkGraphRaw m hm_invol hm_noFix).Adj u2 u3 →
      (mkGraphRaw m hm_invol hm_noFix).Adj u3 u0 →
      4 ≤ ({e0 : Sym2 (Fin 14) | ∃ u v : Fin 14,
        e0 = s(u, v) ∧ P u = true ∧ P v = false ∧ (mkGraphRaw m hm_invol hm_noFix).Adj u v} :
        Set (Sym2 (Fin 14))).ncard := by
    intro P u0 u1 u2 u3 hPA h01 h02 h03 h12 h13 h23 hPu0 hPu1 hPu2 hPu3 ha01 ha12 ha23 ha30
    let L : Set V := {w : V | P (e.symm w) = true}
    have hadj_G : ∀ x y : Fin 14, (mkGraphRaw m hm_invol hm_noFix).Adj x y → G.Adj (e x) (e y) := by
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
    let fSym : Sym2 (Fin 14) → Sym2 V := Sym2.map e
    have himg : fSym '' ({e0 : Sym2 (Fin 14) | ∃ u v : Fin 14,
        e0 = s(u, v) ∧ P u = true ∧ P v = false ∧ (mkGraphRaw m hm_invol hm_noFix).Adj u v} :
        Set (Sym2 (Fin 14))) =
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
  have hm_noCover : ¬ ∃ S T : Finset (Sym2 (Fin 14)),
      let GN := mkGraphRaw m hm_invol hm_noFix
      S ⊆ GN.edgeFinset ∧ T ⊆ GN.edgeFinset ∧ S ∪ T = GN.edgeFinset ∧
        (∀ v, Even (S.filter (v ∈ ·)).card) ∧ (∀ v, Even (T.filter (v ∈ ·)).card) := by
    rintro ⟨S, T, hS, hT, hST, hSe, hTe⟩
    apply hNp
    let fSym : Sym2 (Fin 14) → Sym2 V := Sym2.map e
    have hmem_edge : ∀ e0 : Sym2 (Fin 14),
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
    have hcard_filt : ∀ (U : Finset (Sym2 (Fin 14))) (v : V),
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

end Snark14_77

namespace Snark14_455

open Finset SimpleGraph Snark14Common

def m0 : Vec18 := setPair mEmpty 0 4

def prevF (x : Nat) : Nat :=
  if Nat.blt x 4 then (if x == 0 then 3 else x - 1)
  else if Nat.blt x 9 then (if x == 4 then 8 else x - 1)
  else (if x == 9 then 13 else x - 1)

def nextF (x : Nat) : Nat :=
  if Nat.blt x 4 then (if x == 3 then 0 else x + 1)
  else if Nat.blt x 9 then (if x == 8 then 4 else x + 1)
  else (if x == 13 then 9 else x + 1)

def adjFB (x y : Nat) : Bool :=
  y == prevF x || y == nextF x

def forbidB (x y : Nat) : Bool :=
  x == y || adjFB x y || adjFB (prevF x) y || adjFB (nextF x) y ||
  (Nat.ble 4 x && Nat.blt x 9 && Nat.ble 4 y && Nat.blt y 9)

def createsCrossBC (m : Vec18) (u v : Nat) : Bool :=
  if Nat.ble 4 u && Nat.blt u 9 && Nat.ble 9 v then
    let a0 := getAt m (prevF u)
    let b0 := getAt m (nextF u)
    (Nat.ble 9 a0 && Nat.blt a0 14 && (a0 == prevF v || a0 == nextF v)) ||
    (Nat.ble 9 b0 && Nat.blt b0 14 && (b0 == prevF v || b0 == nextF v))
  else if Nat.ble 4 v && Nat.blt v 9 && Nat.ble 9 u then
    let a0 := getAt m (prevF v)
    let b0 := getAt m (nextF v)
    (Nat.ble 9 a0 && Nat.blt a0 14 && (a0 == prevF u || a0 == nextF u)) ||
    (Nat.ble 9 b0 && Nat.blt b0 14 && (b0 == prevF u || b0 == nextF u))
  else false

def countCrossCPossible (m : Vec18) : Nat :=
  let c (u : Nat) : Nat :=
    let mu := getAt m u
    if mu == 14 || Nat.blt mu 9 then 1 else 0
  c 9 + c 10 + c 11 + c 12 + c 13

def evalChoice (m : Vec18) (p x : Nat) : Nat :=
  let t := (p / pow3 x) % 3
  if t == 0 then prevF x else if t == 1 then nextF x else getAt m x

def checkMatchAt (m : Vec18) (p1 p2 x : Nat) : Bool :=
  let y1 := evalChoice m p1 x
  let y2 := evalChoice m p2 x
  Nat.blt y1 14 && Nat.blt y2 14 &&
    !(y1 == x) && !(y2 == x) && !(y1 == y2) &&
    evalChoice m p1 y1 == x && evalChoice m p2 y2 == x

def checkMatchPair (m : Vec18) (p1 p2 : Nat) : Bool :=
  checkMatchAt m p1 p2 0 && checkMatchAt m p1 p2 1 && checkMatchAt m p1 p2 2 &&
  checkMatchAt m p1 p2 3 && checkMatchAt m p1 p2 4 && checkMatchAt m p1 p2 5 &&
  checkMatchAt m p1 p2 6 && checkMatchAt m p1 p2 7 && checkMatchAt m p1 p2 8 &&
  checkMatchAt m p1 p2 9 && checkMatchAt m p1 p2 10 && checkMatchAt m p1 p2 11 &&
  checkMatchAt m p1 p2 12 && checkMatchAt m p1 p2 13

def isCand (m : Vec18) (u v : Nat) : Bool :=
  !(forbidB u v) && getAt m v == 14 && !(createsCrossBC m u v)

def validCands (m : Vec18) (u : Nat) : List Nat :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13].filter (isCand m u)

inductive Cert where
  | C : Cert
  | M : Nat → Nat → Cert
  | B : Nat → List Cert → Cert

open Cert

def checkCert : Vec18 → Cert → Bool
  | m, C => Nat.blt (countCrossCPossible m) 5
  | m, M p1 p2 => checkMatchPair m p1 p2
  | m, B u cs =>
    Nat.blt u 14 && getAt m u == 14 &&
      checkChildren m u (validCands m u) cs
where
  checkChildren (m : Vec18) (u : Nat) : List Nat → List Cert → Bool
    | [], [] => true
    | v :: vs, c :: cs => checkCert (setPair m u v) c && checkChildren m u vs cs
    | _, _ => false

def cert1 : Cert :=
(B 5 [
  (B 10 [
    (M 4475523 2082331),
    (M 1796320 1491969),
    (B 11 [(B 6 [(M 615310 2082369), (M 1796348 1491969)])]),
    (M 4475523 612910)]),
  (B 10 [
    (M 4475523 2082331),
    (B 11 [(M 2082369 615340), (M 3893448 1796320)]),
    (B 11 [(B 6 [(M 1796290 1484724), (M 1796348 1484724)])]),
    (M 612910 4475523)]),
  (M 606106 4475523),
  (B 6 [
    (B 10 [(M 606144 2091565), (M 1779796 1501203), (M 4475523 612910)]),
    (B 10 [(M 606144 2091565), (M 3895878 1779796), (M 3895878 1793890)]),
    (B 7 [
      (M 1796348 1484679),
      (B 10 [(M 1796348 1492014), (M 3886120 1787124)]),
      (B 2 [(M 1779796 1498773), (M 1779796 1501208)])])]),
  (B 6 [
    (B 10 [(B 7 [(M 2091565 598854), (M 1501203 1779824)]), (M 1779796 1501203), (M 4475523 612910)]),
    (B 10 [
      (B 7 [(M 2091565 598854), (M 3895810 1779824)]),
      (B 11 [(M 2091603 598816)]),
      (M 612910 4475523)]),
    (B 7 [
      (M 1796320 1484679),
      (B 11 [(M 615340 2075079), (M 3886158 1796320)]),
      (B 2 [(M 1779824 1498773), (M 1779824 1501248)])])]),
  (M 606134 4475523)])

def cert2 : Cert :=
(B 5 [
  (B 10 [
    (M 3884905 1491969),
    (M 1796320 1491969),
    (B 11 [(B 6 [(M 615310 2075214), (M 1796348 1491969)])]),
    (B 11 [(M 3884943 1793890), (M 4483900 615378)])]),
  (B 10 [
    (M 4475395 2082459),
    (M 2082459 615340),
    (B 11 [(B 6 [(M 1796290 1484724), (M 1796348 1484724)])]),
    (B 11 [(M 4475433 612910), (M 1793890 3895878)])]),
  (B 6 [
    (M 1787086 1501203),
    (M 2091693 606106),
    (B 7 [
      (B 11 [(M 615310 2082504), (M 4476648 615310)]),
      (B 11 [(M 1796290 1492014), (M 1796290 3886158)])]),
    (B 7 [(M 1796348 1484679), (M 2075169 615368), (B 1 [(M 4476648 606106), (M 1779834 1501208)])])]),
  (B 6 [
    (B 10 [(M 1787124 3884905), (M 1779796 1501203), (M 4486368 612910)]),
    (B 10 [(M 606144 4475395), (M 2091693 598816), (M 1793890 3895878)]),
    (B 7 [(M 1796348 1484679), (M 2075169 615368), (B 1 [(M 1779796 1498773), (M 1779796 1501208)])])]),
  (B 6 [
    (B 10 [
      (B 7 [(M 4486300 2075214), (M 1501203 1779824)]),
      (M 1779796 1501203),
      (B 11 [(M 1793890 3884943)])]),
    (B 10 [
      (B 7 [(M 3895810 1779834), (M 2091693 598844)]),
      (M 2091693 598816),
      (B 11 [(M 612910 4475433)])]),
    (B 7 [(M 1796320 1484679), (M 2075169 615340), (B 1 [(M 1779824 1498773), (M 1779824 1501248)])])]),
  (B 6 [
    (M 1787114 1501203),
    (M 2091693 606134),
    (B 7 [(M 1796320 1484679), (M 2075169 615340), (B 1 [(M 4476580 606134), (M 1779766 1501248)])]),
    (B 7 [
      (B 10 [(M 2091738 606134), (M 1793890 1484679)]),
      (B 10 [(M 1796358 1492004), (M 2092953 606134)])])])])

set_option maxHeartbeats 4000000 in
theorem cert_valid_1 : checkCert (setPair m0 1 9) cert1 = true := by decide

set_option maxHeartbeats 4000000 in
theorem cert_valid_2 : checkCert (setPair m0 2 9) cert2 = true := by decide

lemma prevF_ltN {x : Nat} (hx : x < 14) : prevF x < 14 := by
  simp only [prevF, Nat.blt_eq, beq_iff_eq]; split_ifs <;> omega

lemma nextF_ltN {x : Nat} (hx : x < 14) : nextF x < 14 := by
  simp only [nextF, Nat.blt_eq, beq_iff_eq]; split_ifs <;> omega

def crossBCM1 (u : Fin 5) (v : Fin 5) (dir : Bool) (x : Fin 14) : Fin 14 :=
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
    let pos := if dir then (c0 + 5 - v.val) % 5 else (v.val + 5 - c0) % 5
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

def crossBCM2 (u : Fin 5) (v : Fin 5) (dir : Bool) (x : Fin 14) : Fin 14 :=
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
    let pos := if dir then (c0 + 5 - v.val) % 5 else (v.val + 5 - c0) % 5
    if pos = 4 then ⟨nextF (4 + u.val), nextF_ltN (by omega)⟩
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
    ∀ (u : Fin 5) (v : Fin 5) (dir : Bool) (x : Fin 14),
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

lemma adjFB_symm : ∀ x y : Fin 14, adjFB x.val y.val = adjFB y.val x.val := by decide
lemma adjFB_irrefl : ∀ x : Fin 14, adjFB x.val x.val = false := by decide
lemma prevF_adjFB : ∀ x : Fin 14, adjFB x.val (prevF x.val) = true := by decide
lemma nextF_adjFB : ∀ x : Fin 14, adjFB x.val (nextF x.val) = true := by decide
lemma nextF_prevF : ∀ x : Fin 14, nextF (prevF x.val) = x.val := by decide
lemma prevF_ne_nextF : ∀ x : Fin 14, prevF x.val ≠ nextF x.val := by decide
lemma forbidB_A : ∀ x y : Fin 14, x.val < 4 → y.val < 4 → forbidB x.val y.val = true := by decide

lemma evalChoice_entry (m : Vec18) (p x : Nat) :
    evalChoice m p x = prevF x ∨ evalChoice m p x = nextF x ∨ evalChoice m p x = getAt m x := by
  unfold evalChoice
  dsimp only
  by_cases h0 : (p / pow3 x % 3 == 0) = true
  · simp [h0]
  · by_cases h1 : (p / pow3 x % 3 == 1) = true
    · simp [h0, h1]
    · simp [h0, h1]

def mkGraphRaw (mate : Fin 14 → Fin 14) (hinvol : Function.Involutive mate)
    (hnoFix : ∀ x, mate x ≠ x) : SimpleGraph (Fin 14) where
  Adj u v := adjFB u.val v.val = true ∨ mate u = v
  symm := ⟨fun u v h => by
    rcases h with h | h
    · exact Or.inl (by rwa [adjFB_symm])
    · exact Or.inr (by rw [← h, hinvol u])⟩
  loopless := ⟨fun u h => by
    rcases h with h | h
    · rw [adjFB_irrefl] at h; exact Bool.false_ne_true h
    · exact hnoFix u h⟩

instance instDecidableRelMkGraphRaw (mate : Fin 14 → Fin 14) (hinvol : Function.Involutive mate)
    (hnoFix : ∀ x, mate x ≠ x) : DecidableRel (mkGraphRaw mate hinvol hnoFix).Adj :=
  fun u v => inferInstanceAs (Decidable (adjFB u.val v.val = true ∨ mate u = v))

structure ValidMate (mate : Fin 14 → Fin 14) : Prop where
  invol : Function.Involutive mate
  noFix : ∀ x, mate x ≠ x
  noF : ∀ x, adjFB x.val (mate x).val = false
  noDist2 : ∀ x y : Fin 14, adjFB x.val y.val = true → adjFB y.val (mate x).val = false
  noIntB : ∀ x : Fin 14, 4 ≤ x.val → x.val < 9 → ¬ (4 ≤ (mate x).val ∧ (mate x).val < 9)
  crossC5 : 5 ≤ (Finset.univ.filter (fun x : Fin 14 => 9 ≤ x.val ∧ (mate x).val < 9)).card
  noCover : ¬ ∃ S T : Finset (Sym2 (Fin 14)),
    let G := mkGraphRaw mate invol noFix
    S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧ S ∪ T = G.edgeFinset ∧
      (∀ v, Even (S.filter (v ∈ ·)).card) ∧ (∀ v, Even (T.filter (v ∈ ·)).card)

def mkGraph {mate : Fin 14 → Fin 14} (hm : ValidMate mate) : SimpleGraph (Fin 14) :=
  mkGraphRaw mate hm.invol hm.noFix

instance instDecidableRelMkGraph {mate : Fin 14 → Fin 14} (hm : ValidMate mate) :
    DecidableRel (mkGraph hm).Adj :=
  instDecidableRelMkGraphRaw mate hm.invol hm.noFix

lemma mkGraph_degree {mate : Fin 14 → Fin 14} (hm : ValidMate mate)
    [DecidableRel (mkGraph hm).Adj] (v : Fin 14) :
    (mkGraph hm).degree v = 3 := by
  let p : Fin 14 := ⟨prevF v.val, prevF_ltN v.isLt⟩
  let q : Fin 14 := ⟨nextF v.val, nextF_ltN v.isLt⟩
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

lemma ValidMate.forbidB_false {mate : Fin 14 → Fin 14} (hm : ValidMate mate) (x : Fin 14) :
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

lemma ValidMate.noIntA {mate : Fin 14 → Fin 14} (hm : ValidMate mate) (x : Fin 14)
    (hx : x.val < 4) : 4 ≤ (mate x).val := by
  by_contra hlt
  have h1 := forbidB_A x (mate x) hx (by omega)
  have h2 := hm.forbidB_false x
  rw [h1] at h2; cases h2

lemma agrees_m0 {mate : Fin 14 → Fin 14} (hm : ValidMate mate) (h0 : mate 0 = 4) :
    Agrees mate m0 := by
  have h := agrees_setPair_raw hm.invol hm.noFix agrees_mEmpty 0
  simpa [m0, h0] using h

lemma crossBC_contradiction {mate : Fin 14 → Fin 14} (hm : ValidMate mate) (u : Fin 5)
    (hmuC : 9 ≤ (mate ⟨4 + u.val, by omega⟩).val)
    (_hmu2C : 9 ≤ (mate ⟨nextF (4 + u.val), nextF_ltN (by omega)⟩).val)
    (hadj : (mate ⟨nextF (4 + u.val), nextF_ltN (by omega)⟩).val = prevF (mate ⟨4 + u.val, by omega⟩).val ∨
            (mate ⟨nextF (4 + u.val), nextF_ltN (by omega)⟩).val = nextF (mate ⟨4 + u.val, by omega⟩).val) :
    False := by
  let uN : Fin 14 := ⟨4 + u.val, by omega⟩
  have hmuC' : 9 ≤ (mate uN).val := hmuC
  let u2 : Fin 14 := ⟨nextF (4 + u.val), nextF_ltN (by omega)⟩
  let v : Fin 5 := ⟨(mate uN).val - 9, by omega⟩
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

lemma not_createsCrossBC {mate : Fin 14 → Fin 14} (hm : ValidMate mate) {m : Vec18}
    (hag : Agrees mate m) (u : Fin 14) : createsCrossBC m u.val (mate u).val = false := by
  by_contra h
  have htrue : createsCrossBC m u.val (mate u).val = true := Bool.eq_true_of_not_eq_false h
  have hhelper : ∀ (x : Fin 14), 4 ≤ x.val → x.val < 9 → 9 ≤ (mate x).val →
      ((let a0 := getAt m (prevF x.val)
        let b0 := getAt m (nextF x.val)
        (9 ≤ a0 ∧ a0 < 14 ∧ (a0 = prevF (mate x).val ∨ a0 = nextF (mate x).val)) ∨
        (9 ≤ b0 ∧ b0 < 14 ∧ (b0 = prevF (mate x).val ∨ b0 = nextF (mate x).val)))) → False := by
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
      have heqx : (⟨nextF (4 + px.val), nextF_ltN (by omega)⟩ : Fin 14) = x := Fin.ext hnpx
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
      have hux_eq : (⟨4 + ux.val, by omega⟩ : Fin 14) = x := Fin.ext h4ux
      let nx : Fin 14 := ⟨nextF x.val, nextF_ltN x.isLt⟩
      have hnx_eq : (⟨nextF (4 + ux.val), nextF_ltN (by omega)⟩ : Fin 14) = nx :=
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

lemma not_checkMatchPair {mate : Fin 14 → Fin 14} (hm : ValidMate mate) {m : Vec18}
    (hag : Agrees mate m) (p1 p2 : Nat) : checkMatchPair m p1 p2 = false := by
  by_contra h
  have htrue : checkMatchPair m p1 p2 = true := Bool.eq_true_of_not_eq_false h
  unfold checkMatchPair at htrue
  have hall : ∀ x : Fin 14, checkMatchAt m p1 p2 x.val = true := by
    simp only [Bool.and_eq_true] at htrue
    rcases htrue with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩
    intro x
    fin_cases x <;> assumption
  have hspec : ∀ x : Fin 14,
      evalChoice m p1 x.val < 14 ∧ evalChoice m p2 x.val < 14 ∧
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
  let M₁ : Fin 14 → Fin 14 := fun x => ⟨evalChoice m p1 x.val, (hspec x).1⟩
  let M₂ : Fin 14 → Fin 14 := fun x => ⟨evalChoice m p2 x.val, (hspec x).2.1⟩
  have hadj : ∀ (p : Nat) (x : Fin 14) (hy : evalChoice m p x.val < 14),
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

lemma crossCCount_le_possible {mate : Fin 14 → Fin 14} {m : Vec18} (hag : Agrees mate m) :
    (Finset.univ.filter (fun x : Fin 14 => 9 ≤ x.val ∧ (mate x).val < 9)).card ≤
      countCrossCPossible m := by
  let f : Fin 5 → Nat := fun u =>
    let mu := getAt m (9 + u.val)
    if mu == 14 || Nat.blt mu 9 then 1 else 0
  have hsum : countCrossCPossible m = ∑ u : Fin 5, f u := by
    unfold countCrossCPossible
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, f, add_zero]
    norm_num
    omega
  rw [hsum]
  let g : Fin 5 → Nat := fun u =>
    if (mate ⟨9 + u.val, by omega⟩).val < 9 then 1 else 0
  have hcard : (Finset.univ.filter (fun x : Fin 14 => 9 ≤ x.val ∧ (mate x).val < 9)).card =
      ∑ u : Fin 5, g u := by
    have h1 : ∑ u : Fin 5, g u =
        (Finset.univ.filter (fun u : Fin 5 => (mate ⟨9 + u.val, by omega⟩).val < 9)).card := by
      simp [g]
    rw [h1]
    refine Finset.card_bij (fun x hx => (⟨x.val - 9, by have := (Finset.mem_filter.mp hx).2.1; omega⟩ : Fin 5)) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      have heq : (⟨9 + (x.val - 9), by omega⟩ : Fin 14) = x := Fin.ext (by dsimp only; omega)
      rw [heq]; exact hx.2
    · intro x₁ hx₁ x₂ hx₂ h
      have h1' := (Finset.mem_filter.mp hx₁).2.1
      have h2' := (Finset.mem_filter.mp hx₂).2.1
      have hv := congrArg (fun z : Fin 5 => z.val) h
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
    have h2' : ¬ (getAt m (9 + u.val) = 14 ∨ getAt m (9 + u.val) < 9) := by
      simpa [Bool.or_eq_true, beq_iff_eq, Nat.blt_eq] using h2
    rcases hag.1 ⟨9 + u.val, by omega⟩ with hN | heq
    · exact h2' (Or.inl hN)
    · exact h2' (Or.inr (by rw [heq]; exact h1))
  · exact Nat.zero_le _
  · exact le_rfl

lemma checkCert_sound {mate : Fin 14 → Fin 14} (hm : ValidMate mate) :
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
  | B u cs, m, hag, hchk => by
    unfold checkCert at hchk
    simp only [Bool.and_eq_true, Nat.blt_eq, beq_iff_eq] at hchk
    rcases hchk with ⟨⟨huN, hmuN⟩, hch⟩
    let uFin : Fin 14 := ⟨u, huN⟩
    let vFin : Fin 14 := mate uFin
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

def rotA (r : Fin 4) (x : Fin 14) : Fin 14 :=
  if h : x.val < 4 then ⟨(x.val + r.val) % 4, by omega⟩ else x

def rotB (s : Fin 5) (x : Fin 14) : Fin 14 :=
  if h1 : x.val < 4 then x
  else if h2 : x.val < 9 then ⟨4 + ((x.val - 4) + s.val) % 5, by omega⟩
  else x

def rotC (t : Fin 5) (x : Fin 14) : Fin 14 :=
  if h : x.val < 9 then x else ⟨9 + ((x.val - 9) + t.val) % 5, by omega⟩

lemma rotA_props : ∀ r : Fin 4,
    (∀ x y : Fin 14, rotA r x = rotA r y → x = y) ∧
    (∀ x y : Fin 14, adjFB (rotA r x).val (rotA r y).val = adjFB x.val y.val) ∧
    (∀ x : Fin 14, (rotA r x).val < 4 ↔ x.val < 4) ∧
    (∀ x : Fin 14, (rotA r x).val < 9 ↔ x.val < 9) := by decide

lemma rotB_props : ∀ s : Fin 5,
    (∀ x y : Fin 14, rotB s x = rotB s y → x = y) ∧
    (∀ x y : Fin 14, adjFB (rotB s x).val (rotB s y).val = adjFB x.val y.val) ∧
    (∀ x : Fin 14, (rotB s x).val < 4 ↔ x.val < 4) ∧
    (∀ x : Fin 14, (rotB s x).val < 9 ↔ x.val < 9) := by decide

lemma rotC_props : ∀ t : Fin 5,
    (∀ x y : Fin 14, rotC t x = rotC t y → x = y) ∧
    (∀ x y : Fin 14, adjFB (rotC t x).val (rotC t y).val = adjFB x.val y.val) ∧
    (∀ x : Fin 14, (rotC t x).val < 4 ↔ x.val < 4) ∧
    (∀ x : Fin 14, (rotC t x).val < 9 ↔ x.val < 9) := by decide

lemma validMate_conj {mate : Fin 14 → Fin 14} (hm : ValidMate mate)
    (σ : Fin 14 ≃ Fin 14)
    (hF : ∀ x y : Fin 14, adjFB (σ x).val (σ y).val = adjFB x.val y.val)
    (h4 : ∀ x : Fin 14, (σ x).val < 4 ↔ x.val < 4)
    (h9 : ∀ x : Fin 14, (σ x).val < 9 ↔ x.val < 9) :
    ValidMate (fun x => σ (mate (σ.symm x))) := by
  have hFsymm : ∀ x y : Fin 14, adjFB (σ.symm x).val (σ.symm y).val = adjFB x.val y.val := by
    intro x y; simpa using (hF (σ.symm x) (σ.symm y)).symm
  have h4symm : ∀ x : Fin 14, (σ.symm x).val < 4 ↔ x.val < 4 := by
    intro x; simpa using (h4 (σ.symm x)).symm
  have h9symm : ∀ x : Fin 14, (σ.symm x).val < 9 ↔ x.val < 9 := by
    intro x; simpa using (h9 (σ.symm x)).symm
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
  · intro x hx4 hx9 ⟨hm4, hm9⟩
    have hsx4 : 4 ≤ (σ.symm x).val := by
      by_contra hlt; exact absurd ((h4symm x).mp (by omega)) (by omega)
    have hsx9 : (σ.symm x).val < 9 := (h9symm x).mpr hx9
    have hsm4 : 4 ≤ (mate (σ.symm x)).val := by
      by_contra hlt; have := (h4 (mate (σ.symm x))).mpr (by omega); omega
    have hsm9 : (mate (σ.symm x)).val < 9 := (h9 (mate (σ.symm x))).mp hm9
    exact hm.noIntB (σ.symm x) hsx4 hsx9 ⟨hsm4, hsm9⟩
  · have hcard : (Finset.univ.filter (fun x : Fin 14 => 9 ≤ x.val ∧ (σ (mate (σ.symm x))).val < 9)).card =
        (Finset.univ.filter (fun x : Fin 14 => 9 ≤ x.val ∧ (mate x).val < 9)).card := by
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
  · classical
    rintro ⟨S, T, hS, hT, hST, hSe, hTe⟩
    apply hm.noCover
    let fSym : Sym2 (Fin 14) → Sym2 (Fin 14) := Sym2.map σ.symm
    have hadj_iff : ∀ u v : Fin 14,
        (adjFB u.val v.val = true ∨ mate u = v) ↔
        (adjFB (σ u).val (σ v).val = true ∨ σ (mate (σ.symm (σ u))) = σ v) := by
      intro u v; rw [hF u v, Equiv.symm_apply_apply]
      constructor
      · rintro (h | h); exact Or.inl h; exact Or.inr (congrArg σ h)
      · rintro (h | h); exact Or.inl h; exact Or.inr (σ.injective h)
    have hmem_edge : ∀ e : Sym2 (Fin 14),
        fSym e ∈ (mkGraphRaw mate hm.invol hm.noFix).edgeFinset ↔
          e ∈ (mkGraphRaw (fun x => σ (mate (σ.symm x))) hinv' hnf').edgeFinset := by
      intro e
      induction e using Sym2.ind with
      | _ u v =>
        simp only [fSym, Sym2.map_mk, SimpleGraph.mem_edgeFinset]
        change (adjFB (σ.symm u).val (σ.symm v).val = true ∨ mate (σ.symm u) = σ.symm v) ↔
          (adjFB u.val v.val = true ∨ σ (mate (σ.symm u)) = v)
        have := hadj_iff (σ.symm u) (σ.symm v); simpa using this
    have hcard_filt : ∀ (U : Finset (Sym2 (Fin 14))) (v : Fin 14),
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

lemma validMate_AB_bounds {mate : Fin 14 → Fin 14} (hm : ValidMate mate) :
    let AB := Finset.univ.filter (fun x : Fin 14 => x.val < 4 ∧ 4 ≤ (mate x).val ∧ (mate x).val < 9)
    1 ≤ AB.card ∧ AB.card ≤ 2 := by
  let AB := Finset.univ.filter (fun x : Fin 14 => x.val < 4 ∧ 4 ≤ (mate x).val ∧ (mate x).val < 9)
  let AC := Finset.univ.filter (fun x : Fin 14 => x.val < 4 ∧ 9 ≤ (mate x).val)
  let BA := Finset.univ.filter (fun x : Fin 14 => 4 ≤ x.val ∧ x.val < 9 ∧ (mate x).val < 4)
  let BC := Finset.univ.filter (fun x : Fin 14 => 4 ≤ x.val ∧ x.val < 9 ∧ 9 ≤ (mate x).val)
  let CA := Finset.univ.filter (fun x : Fin 14 => 9 ≤ x.val ∧ (mate x).val < 4)
  let CB := Finset.univ.filter (fun x : Fin 14 => 9 ≤ x.val ∧ 4 ≤ (mate x).val ∧ (mate x).val < 9)
  let Aset := Finset.univ.filter (fun x : Fin 14 => x.val < 4)
  let Bset := Finset.univ.filter (fun x : Fin 14 => 4 ≤ x.val ∧ x.val < 9)
  let Cset := Finset.univ.filter (fun x : Fin 14 => 9 ≤ x.val)
  let crossC := Finset.univ.filter (fun x : Fin 14 => 9 ≤ x.val ∧ (mate x).val < 9)
  have hAcard : Aset.card = 4 := by decide
  have hBcard : Bset.card = 5 := by decide
  have hCcard : Cset.card = 5 := by decide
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
  have hC_le : crossC.card ≤ 5 := by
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

lemma validMate_false {mate : Fin 14 → Fin 14} (hm : ValidMate mate) : False := by
  have hAB1 := (validMate_AB_bounds hm).1
  have hAB_ne : (Finset.univ.filter (fun x : Fin 14 => x.val < 4 ∧ 4 ≤ (mate x).val ∧ (mate x).val < 9)).Nonempty :=
    Finset.card_pos.mp (by omega)
  obtain ⟨x0, hx0⟩ := hAB_ne
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx0
  rcases hx0 with ⟨hx0_4, hmx0_4, hmx0_9⟩
  let r : Fin 4 := ⟨(4 - x0.val) % 4, Nat.mod_lt _ (by omega)⟩
  let s : Fin 5 := ⟨(5 - ((mate x0).val - 4)) % 5, Nat.mod_lt _ (by omega)⟩
  let σA : Fin 14 ≃ Fin 14 := Equiv.ofBijective (rotA r) (Finite.injective_iff_bijective.mp (rotA_props r).1)
  let σB : Fin 14 ≃ Fin 14 := Equiv.ofBijective (rotB s) (Finite.injective_iff_bijective.mp (rotB_props s).1)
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
    have hsub : ({(0 : Fin 14), 1, 2} : Finset (Fin 14)) ⊆
        Finset.univ.filter (fun x : Fin 14 => x.val < 4 ∧ 4 ≤ (m1 x).val ∧ (m1 x).val < 9) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hx with rfl | rfl | rfl
      · rw [hm1_0]; decide
      · exact ⟨by decide, hm1.noIntA 1 (by decide), hlt.1⟩
      · exact ⟨by decide, hm1.noIntA 2 (by decide), hlt.2⟩
    have hcard3 : ({(0 : Fin 14), 1, 2} : Finset (Fin 14)).card = 3 := by decide
    have hle := Finset.card_le_card hsub
    omega
  rcases h1or2 with hm1_1 | hm1_2
  · let t : Fin 5 := ⟨(5 - ((m1 1).val - 9)) % 5, Nat.mod_lt _ (by omega)⟩
    let σC : Fin 14 ≃ Fin 14 := Equiv.ofBijective (rotC t) (Finite.injective_iff_bijective.mp (rotC_props t).1)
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
  · let t : Fin 5 := ⟨(5 - ((m1 2).val - 9)) % 5, Nat.mod_lt _ (by omega)⟩
    let σC : Fin 14 ≃ Fin 14 := Equiv.ofBijective (rotC t) (Finite.injective_iff_bijective.mp (rotC_props t).1)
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
    (hl1 : c1.length = 4) (hl2 : c2.length = 5) (hl3 : c3.length = 5)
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
  let eFun : Fin 14 → V := fun x =>
    if x.val < 4 then c1.getVert x.val
    else if x.val < 9 then c2.getVert (x.val - 4)
    else c3.getVert (x.val - 9)
  have heFun_mem1 : ∀ x : Fin 14, x.val < 4 → eFun x ∈ c1.toSubgraph.verts := by
    intro x hx; dsimp only [eFun]; rw [if_pos hx]
    exact (mem_cycle_verts_iff hc1 _).mpr ⟨x.val, by omega, rfl⟩
  have heFun_mem2 : ∀ x : Fin 14, 4 ≤ x.val → x.val < 9 → eFun x ∈ c2.toSubgraph.verts := by
    intro x hx1 hx2; dsimp only [eFun]; rw [if_neg (by omega), if_pos hx2]
    exact (mem_cycle_verts_iff hc2 _).mpr ⟨x.val - 4, by omega, rfl⟩
  have heFun_mem3 : ∀ x : Fin 14, 9 ≤ x.val → eFun x ∈ c3.toSubgraph.verts := by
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
  let e : Fin 14 ≃ V := Equiv.ofBijective eFun ⟨heInj, heSurj⟩
  have hF_fwd : ∀ x : Fin 14, F.Adj (e x) (e ⟨nextF x.val, nextF_ltN x.isLt⟩) := by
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
  have hF_bwd : ∀ x : Fin 14, F.Adj (e x) (e ⟨prevF x.val, prevF_ltN x.isLt⟩) := by
    intro x
    have hpn : nextF (prevF x.val) = x.val := nextF_prevF x
    have h := hF_fwd ⟨prevF x.val, prevF_ltN x.isLt⟩
    have heq : (⟨nextF (prevF x.val), nextF_ltN (prevF_ltN x.isLt)⟩ : Fin 14) = x := Fin.ext hpn
    rw [heq] at h; exact h.symm
  have hF_iff : ∀ x y : Fin 14, F.Adj (e x) (e y) ↔ adjFB x.val y.val = true := by
    intro x y
    let p : Fin 14 := ⟨prevF x.val, prevF_ltN x.isLt⟩
    let q : Fin 14 := ⟨nextF x.val, nextF_ltN x.isLt⟩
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
  let m : Fin 14 → Fin 14 := fun x => e.symm (mate (e x))
  have hm_invol : Function.Involutive m := fun x => by
    dsimp only [m]; rw [Equiv.apply_symm_apply, hm, Equiv.symm_apply_apply]
  have hm_noFix : ∀ x, m x ≠ x := fun x h => by
    have := congrArg e h; simp only [m, Equiv.apply_symm_apply] at this; exact hn (e x) this
  have hm_noF : ∀ x, adjFB x.val (m x).val = false := by
    intro x; by_contra h
    have ht : adjFB x.val (m x).val = true := Bool.eq_true_of_not_eq_false h
    have hf := (hF_iff x (m x)).mpr ht
    simp only [m, Equiv.apply_symm_apply] at hf; exact hsep (e x) hf
  have hm_noDist2 : ∀ x y : Fin 14, adjFB x.val y.val = true → adjFB y.val (m x).val = false := by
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
  have hm_noIntB : ∀ x : Fin 14, 4 ≤ x.val → x.val < 9 → ¬ (4 ≤ (m x).val ∧ (m x).val < 9) := by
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
    let crossB : Finset (Fin 14) :=
      Finset.univ.filter (fun x : Fin 14 => 4 ≤ x.val ∧ x.val < 9 ∧ ¬ (4 ≤ (m x).val ∧ (m x).val < 9))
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
          have hno : ∀ u0 v0 : Fin 14, 4 ≤ u0.val → u0.val < 9 → ¬ (4 ≤ v0.val ∧ v0.val < 9) → adjFB u0.val v0.val = false := by decide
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
    let BB := Finset.univ.filter (fun x : Fin 14 => 4 ≤ x.val ∧ x.val < 9)
    let intB := Finset.univ.filter (fun x : Fin 14 => 4 ≤ x.val ∧ x.val < 9 ∧ 4 ≤ (m x).val ∧ (m x).val < 9)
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
  have hm_crossC5 : 5 ≤ (Finset.univ.filter (fun x : Fin 14 => 9 ≤ x.val ∧ (m x).val < 9)).card := by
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
    let crossC : Finset (Fin 14) := Finset.univ.filter (fun x : Fin 14 => 9 ≤ x.val ∧ (m x).val < 9)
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
          have hno : ∀ u0 v0 : Fin 14, 9 ≤ u0.val → v0.val < 9 → adjFB u0.val v0.val = false := by decide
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
    let CC := Finset.univ.filter (fun x : Fin 14 => 9 ≤ x.val)
    let intC := Finset.univ.filter (fun x : Fin 14 => 9 ≤ x.val ∧ 9 ≤ (m x).val)
    have hCC_card : CC.card = 5 := by decide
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
  have hm_noCover : ¬ ∃ S T : Finset (Sym2 (Fin 14)),
      let GN := mkGraphRaw m hm_invol hm_noFix
      S ⊆ GN.edgeFinset ∧ T ⊆ GN.edgeFinset ∧ S ∪ T = GN.edgeFinset ∧
        (∀ v, Even (S.filter (v ∈ ·)).card) ∧ (∀ v, Even (T.filter (v ∈ ·)).card) := by
    rintro ⟨S, T, hS, hT, hST, hSe, hTe⟩
    apply hNp
    let fSym : Sym2 (Fin 14) → Sym2 V := Sym2.map e
    have hmem_edge : ∀ e0 : Sym2 (Fin 14),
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
    have hcard_filt : ∀ (U : Finset (Sym2 (Fin 14))) (v : V),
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
  exact validMate_false ⟨hm_invol, hm_noFix, hm_noF, hm_noDist2, hm_noIntB, hm_crossC5, hm_noCover⟩

end Snark14_455

namespace Order14Finish

open Finset SimpleGraph H1Dispatch

theorem reduce_shapes_14 (r : List ℕ) (hs : r.sum = 14) (hr : r ∈ H1Dispatch.shapeTable) :
    r = [5, 9] ∨ r = [7, 7] ∨ r = [4, 5, 5] := by
  simp only [H1Dispatch.shapeTable, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst r <;> simp at hs ⊢

theorem main_proof :
    OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
  classical
  intro n hn G _ _ hc htri
  subst hn
  by_contra h
  push Not at h
  rcases h with ⟨hNoTait, hCutAll⟩
  have hcut : ∀ L : Set (Fin 14),
      (∃ a, ∃ p : G.Walk a a, p.IsCycle ∧ p.toSubgraph.verts ⊆ L) →
      (∃ a, ∃ p : G.Walk a a, p.IsCycle ∧ p.toSubgraph.verts ⊆ Lᶜ) →
      4 ≤ ({f : Sym2 (Fin 14) | ∃ a b, f = s(a, b) ∧ a ∈ L ∧ b ∉ L ∧ G.Adj a b} : Set (Sym2 (Fin 14))).ncard := by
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
  have hmem_fold : ∀ (ls : List (Finset (Fin 14))) (v : Fin 14),
      v ∈ ls.foldr (· ∪ ·) ∅ ↔ ∃ s ∈ ls, v ∈ s := by
    intro ls v
    induction ls with
    | nil => simp
    | cons x xs ih =>
      simp only [List.foldr_cons, Finset.mem_union, ih, List.mem_cons, exists_eq_or_imp]
  have hsum : (rs.map FactorRing.len).sum = 14 := by
    have hbij : (Finset.univ : Finset (Fin 14)).card = (rs.map (fun r => (r.verts.toFinset).card)).sum := by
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
        rw [Snark14Common.mem_cycle_verts_iff r.cyclic]
        constructor
        · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, hi⟩, rfl⟩
        · rintro ⟨i, rfl⟩; exact ⟨i.val, i.isLt, rfl⟩
      rw [himg, Finset.card_image_of_injective]
      · simp
      · intro i j hij
        exact Fin.ext (Snark14Common.cycle_getVert_inj r.cyclic i.isLt j.isLt hij)
    have hmap : rs.map (fun r => r.verts.toFinset.card) = rs.map FactorRing.len :=
      List.map_congr_left fun r _ => hcard_len r
    rw [← hmap, ← hbij]
    simp
  have h3cases := reduce_shapes_14 (rs.map FactorRing.len) hsum hshape
  rcases h3cases with h59 | h77 | h455
  · cases rs with
    | nil => simp at h59
    | cons p1 rest1 =>
      cases rest1 with
      | nil => simp at h59
      | cons p2 rest2 =>
        cases rest2 with
        | cons _ _ => simp at h59
        | nil =>
          simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h59
          have hdisj : Disjoint p1.verts p2.verts := by
            simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hd
            exact hd.1
          have hcov : ∀ v : Fin 14, v ∈ p1.verts ∨ v ∈ p2.verts := by
            intro v; obtain ⟨r, hr, hvr⟩ := hu v
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl; exact Or.inl hvr; exact Or.inr hvr
          exact Snark14_59.refute G F mate p1.walk p2.walk p1.cyclic p2.cyclic h59.1 h59.2
            hdisj hcov hF hm hn hsep ha htri hcut hNp
  · cases rs with
    | nil => simp at h77
    | cons p1 rest1 =>
      cases rest1 with
      | nil => simp at h77
      | cons p2 rest2 =>
        cases rest2 with
        | cons _ _ => simp at h77
        | nil =>
          simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h77
          have hdisj : Disjoint p1.verts p2.verts := by
            simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hd
            exact hd.1
          have hcov : ∀ v : Fin 14, v ∈ p1.verts ∨ v ∈ p2.verts := by
            intro v; obtain ⟨r, hr, hvr⟩ := hu v
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl; exact Or.inl hvr; exact Or.inr hvr
          exact Snark14_77.refute G F mate p1.walk p2.walk p1.cyclic p2.cyclic h77.1 h77.2
            hdisj hcov hF hm hn hsep ha htri hcut hNp
  · cases rs with
    | nil => simp at h455
    | cons p1 rest1 =>
      cases rest1 with
      | nil => simp at h455
      | cons p2 rest2 =>
        cases rest2 with
        | nil => simp at h455
        | cons p3 rest3 =>
          cases rest3 with
          | cons _ _ => simp at h455
          | nil =>
            simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h455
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
            have hcov : ∀ v : Fin 14, v ∈ p1.verts ∨ v ∈ p2.verts ∨ v ∈ p3.verts := by
              intro v; obtain ⟨r, hr, hvr⟩ := hu v
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl | rfl
              · exact Or.inl hvr
              · exact Or.inr (Or.inl hvr)
              · exact Or.inr (Or.inr hvr)
            exact Snark14_455.refute G F mate p1.walk p2.walk p3.walk p1.cyclic p2.cyclic p3.cyclic
              h455.1 h455.2.1 h455.2.2 hdisj12 hdisj13 hdisj23 hcov hF hm hn hsep ha htri hcut hNp

end Order14Finish

theorem OMA.solution :
    OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 :=
  Order14Finish.main_proof
