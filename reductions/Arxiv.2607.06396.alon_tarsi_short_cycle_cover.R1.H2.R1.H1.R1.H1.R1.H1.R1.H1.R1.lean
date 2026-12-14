import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-! Four reductions on the small cubic H1 target. The native certificate is a family of
actual even physical edge sets at the original budget. The only induction hypothesis
passed to a child concerns strictly fewer edges on another bridgeless cubic graph. -/

namespace H1RootFacts
open Finset SimpleGraph
section
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
theorem rowHandshake (S : Finset (Sym2 V)) (hS : S ⊆ G.edgeFinset) :
    (∑ v : V, (S.filter (v ∈ ·)).card) = 2 * S.card := by
  classical
  let H := SimpleGraph.fromEdgeSet (S : Set (Sym2 V))
  letI : Fintype H.edgeSet := H.fintypeEdgeSet
  have he : H.edgeFinset = S := by
    ext e
    rw [mem_edgeFinset]
    change e ∈ (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).edgeSet ↔ e ∈ S
    rw [edgeSet_fromEdgeSet]
    exact ⟨fun h => h.1, fun h => ⟨h, G.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp (hS h))⟩⟩
  have hdeg (v : V) : (S.filter (v ∈ ·)).card = H.degree v := by
    rw [← card_incidenceFinset_eq_degree, incidenceFinset_eq_filter, he]
  calc
    _ = ∑ v : V, H.degree v := Finset.sum_congr rfl fun v _ => hdeg v
    _ = 2 * H.edgeFinset.card := H.sum_degrees_eq_twice_card_edges
    _ = 2 * S.card := congrArg (fun t : Finset (Sym2 V) => 2*t.card) he

end
theorem existing_two_even_native_h1 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hc : ∀ v, G.degree v=3)
    (S T : Finset (Sym2 V)) (hS : S ⊆ G.edgeFinset) (hT : T ⊆ G.edgeFinset)
    (hU : S ∪ T = G.edgeFinset)
    (hse : ∀ v, Even (S.filter (v∈·)).card) (hte : ∀ v, Even (T.filter (v∈·)).card) :
    ∃ rows : List (Finset (Sym2 V)),
    (∀ S ∈ rows, S ⊆ G.edgeFinset ∧ ∀ v, Even (S.filter (v ∈ ·)).card) ∧
    (∀ e ∈ G.edgeFinset, ∃ S ∈ rows, e ∈ S) ∧
    5 * (rows.map Finset.card).sum ≤ 7 * G.edgeFinset.card := by
  have hf (v : V) : (G.edgeFinset.filter (v∈·)).card = 3 := by
    rw [← incidenceFinset_eq_filter,card_incidenceFinset_eq_degree,hc]
  have hLoc (v : V) : (S.filter (v∈·)).card=2 ∧ (T.filter (v∈·)).card=2 := by
    have hls := card_le_card (filter_subset_filter (fun e => v∈e) hS)
    have hlt := card_le_card (filter_subset_filter (fun e => v∈e) hT)
    have huo := congrArg (fun X : Finset (Sym2 V) => (X.filter (v∈·)).card) hU
    rw [filter_union,hf] at huo
    have hsum := Finset.card_union_le (S.filter (v∈·)) (T.filter (v∈·))
    rw [huo] at hsum
    obtain ⟨a,ha⟩ := hse v
    obtain ⟨b,hb⟩ := hte v
    rw [hf] at hls hlt
    omega
  have sl : S.card = Fintype.card V := by
    have h := rowHandshake G S hS
    simp [fun v => (hLoc v).1,Nat.mul_comm] at h
    omega
  have tl : T.card = Fintype.card V := by
    have h := rowHandshake G T hT
    simp [fun v => (hLoc v).2,Nat.mul_comm] at h
    omega
  have hg : 2*G.edgeFinset.card=3*Fintype.card V := by
    rw [← G.sum_degrees_eq_twice_card_edges]; simp [hc,Nat.mul_comm]
  refine ⟨[S,T],?_,?_,?_⟩
  · intro W hW
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hW
    rcases hW with rfl | rfl
    · exact ⟨hS,hse⟩
    · exact ⟨hT,hte⟩
  · intro e he
    rw [←hU,mem_union] at he
    rcases he with h | h
    · exact ⟨S,by simp,h⟩
    · exact ⟨T,by simp,h⟩
  · simp [sl,tl]
    omega


private theorem crossing {V : Type*} {G : SimpleGraph V} (S : Set V)
    {a b : V} (ha : a∈S) (hb : b∉S) (h : G.Reachable a b) :
    ∃ x y, G.Adj x y ∧ x∈S ∧ y∉S := by
  classical
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact False.elim (hb ha)
  | @cons x y z hxy p ih =>
    by_cases hy : y∈S
    · exact ih hy hb
    · exact ⟨x,y,hxy,ha,hy⟩

theorem cut_floor {V : Type} [Finite V] (G : SimpleGraph V)
    (conn : G.Connected) (hb : G.IsBridgeless) (S : Set V)
    (hL : ∃ a, ∃ p : G.Walk a a, p.IsCycle ∧ p.toSubgraph.verts ⊆ S)
    (hR : ∃ a, ∃ p : G.Walk a a, p.IsCycle ∧ p.toSubgraph.verts ⊆ Sᶜ) :
    2≤({e : Sym2 V | ∃ a b, e=s(a,b) ∧ a∈S ∧ b∉S ∧ G.Adj a b} : Set (Sym2 V)).ncard := by
  classical
  let T : Set (Sym2 V) := {e | ∃ a b, e=s(a,b) ∧ a∈S ∧ b∉S ∧ G.Adj a b}
  change 2≤T.ncard
  obtain ⟨a,p,hp,hpS⟩ := hL
  obtain ⟨b,q,hq,hqS⟩ := hR
  obtain ⟨x,y,hxy,hx,hy⟩ := crossing S
    (hpS (p.mem_verts_toSubgraph.mpr p.start_mem_support))
    (hqS (q.mem_verts_toSubgraph.mpr q.start_mem_support)) (conn.preconnected a b)
  have hT : s(x,y)∈T := ⟨x,y,rfl,hx,hy,hxy⟩
  have pos : 0<T.ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨_,hT⟩
  have notone : T.ncard≠1 := by
    intro hc
    obtain ⟨e,he⟩ := Set.ncard_eq_one.mp hc
    have er : s(x,y)=e := by rwa [he,Set.mem_singleton_iff] at hT
    have hreach : (G.deleteEdges {s(x,y)}).Reachable x y := by
      by_contra h
      exact hb _ (G.mem_edgeSet.mpr hxy) (isBridge_iff.mpr h)
    obtain ⟨z,w,hzw,hz,hw⟩ := crossing S hx hy hreach
    obtain ⟨hG,hdel⟩ := deleteEdges_adj.mp hzw
    have hz' : s(z,w)∈T := ⟨z,w,rfl,hz,hw,hG⟩
    rw [he,← er] at hz'
    exact hdel hz'
  omega
end H1RootFacts

open SimpleGraph

namespace H1EvenLists

/-- The module's only external inputs are the two public cover definitions,
    additivity of total length, and Veblen's even-set lemma. -/
theorem cover_list {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {Cy : Type} (onEdge : Sym2 V → Cy → Prop)
    (lengths : Multiset Cy → ℕ)
    (zeroLength : lengths 0 = 0)
    (addLength : ∀ C D, lengths (C + D) = lengths C + lengths D)
    (evenCover : ∀ S : Finset (Sym2 V), S ⊆ G.edgeFinset →
      (∀ v, Even (S.filter (v ∈ ·)).card) →
      ∃ C : Multiset Cy, (∀ e ∈ S, ∃ c ∈ C, onEdge e c) ∧ lengths C ≤ S.card)
    (sets : List (Finset (Sym2 V)))
    (hsub : ∀ s ∈ sets, s ⊆ G.edgeFinset)
    (hev : ∀ s ∈ sets, ∀ v, Even (s.filter (v ∈ ·)).card) :
    ∃ C : Multiset Cy,
      (∀ e, (∃ s ∈ sets, e ∈ s) → ∃ c ∈ C, onEdge e c) ∧
      lengths C ≤ (sets.map Finset.card).sum := by
  induction sets with
  | nil =>
    exact ⟨0, by simp, by simp [zeroLength]⟩
  | cons s rest ih =>
    obtain ⟨D, hcD, hlD⟩ := evenCover s (hsub s (by simp)) (hev s (by simp))
    obtain ⟨C, hcC, hlC⟩ := ih
      (fun t ht => hsub t (List.mem_cons_of_mem _ ht))
      (fun t ht => hev t (List.mem_cons_of_mem _ ht))
    refine ⟨D + C, ?_, ?_⟩
    · rintro e ⟨t, ht, he⟩
      rcases List.mem_cons.mp ht with rfl | ht
      · obtain ⟨c, hc, hce⟩ := hcD e he
        exact ⟨c, Multiset.mem_add.mpr (Or.inl hc), hce⟩
      · obtain ⟨c, hc, hce⟩ := hcC e ⟨t, ht, he⟩
        exact ⟨c, Multiset.mem_add.mpr (Or.inr hc), hce⟩
    · rw [addLength]
      simp only [List.map_cons, List.sum_cons]
      omega

end H1EvenLists

open SimpleGraph
namespace H1EvenLists
open Arxiv.«2607.06396»
theorem official_cover {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (sets : List (Finset (Sym2 V)))
    (hsub : ∀ s ∈ sets, s ⊆ G.edgeFinset)
    (hev : ∀ s ∈ sets, ∀ v, Even (s.filter (v ∈ ·)).card)
    (hcov : ∀ e ∈ G.edgeFinset, ∃ s ∈ sets, e ∈ s)
    (hcost : 5 * (sets.map Finset.card).sum ≤ 7 * G.edgeFinset.card) :
    ∃ C : Multiset (Cycle G), IsCycleCover G C ∧
       (totalLength C : ℚ) ≤ 7 / 5 * G.edgeFinset.card := by
  obtain ⟨C, hc, hb⟩ := cover_list G (fun e (c : Cycle G) => e ∈ c.edges)
    totalLength totalLength_zero totalLength_add
    (OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1.even_set_cover G)
    sets hsub hev
  refine ⟨C, fun e he => hc e (hcov e he), ?_⟩
  exact (totalLength_le_seven_fifths_iff G C).2 (by omega)
end H1EvenLists


namespace OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
open SimpleGraph Finset H1RootFacts

/-- Disconnected or triangle-bearing inputs. -/
def H1 : Prop :=
  let N := fun (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] =>
    ∃ rows : List (Finset (Sym2 V)),
    (∀ S ∈ rows, S ⊆ G.edgeFinset ∧ ∀ v, Even (S.filter (v ∈ ·)).card) ∧
    (∀ e ∈ G.edgeFinset, ∃ S ∈ rows, e ∈ S) ∧
    5 * (rows.map Finset.card).sum ≤ 7 * G.edgeFinset.card
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsBridgeless → (∀ v, G.degree v=3) → G.edgeFinset.card<30 →
    ((Nonempty V ∧ ¬G.Connected) ∨ (G.Connected ∧ ∃ X : Finset V, G.IsNClique 3 X)) →
    (∀ (W : Type) [Fintype W] [DecidableEq W] (J : SimpleGraph W) [DecidableRel J.Adj],
      J.IsBridgeless → (∀ v, J.degree v=3) → J.edgeFinset.card<G.edgeFinset.card → N W J) → N V G

/-- A cyclic two-edge cut. -/
def H2 : Prop :=
  let N := fun (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] =>
    ∃ rows : List (Finset (Sym2 V)),
    (∀ S ∈ rows, S ⊆ G.edgeFinset ∧ ∀ v, Even (S.filter (v ∈ ·)).card) ∧
    (∀ e ∈ G.edgeFinset, ∃ S ∈ rows, e ∈ S) ∧
    5 * (rows.map Finset.card).sum ≤ 7 * G.edgeFinset.card
  let C := fun (V : Type) (G : SimpleGraph V) (S : Set V) =>
    ({e : Sym2 V | ∃ a b, e = s(a,b) ∧ a∈S ∧ b∉S ∧ G.Adj a b} : Set (Sym2 V)).ncard
  let P := fun (V : Type) (G : SimpleGraph V) (S : Set V) =>
    ∃ a, ∃ p : G.Walk a a, p.IsCycle ∧ p.toSubgraph.verts ⊆ S
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsBridgeless → (∀ v, G.degree v=3) → G.edgeFinset.card<30 → G.Connected → G.CliqueFree 3 →
    (∃ L, C V G L=2 ∧ P V G L ∧ P V G Lᶜ) →
    (∀ (W : Type) [Fintype W] [DecidableEq W] (J : SimpleGraph W) [DecidableRel J.Adj],
      J.IsBridgeless → (∀ v, J.degree v=3) → J.edgeFinset.card<G.edgeFinset.card → N W J) → N V G

/-- A cyclic three-edge cut, in the absence of smaller cyclic cuts. -/
def H3 : Prop :=
  let N := fun (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] =>
    ∃ rows : List (Finset (Sym2 V)),
    (∀ S ∈ rows, S ⊆ G.edgeFinset ∧ ∀ v, Even (S.filter (v ∈ ·)).card) ∧
    (∀ e ∈ G.edgeFinset, ∃ S ∈ rows, e ∈ S) ∧
    5 * (rows.map Finset.card).sum ≤ 7 * G.edgeFinset.card
  let C := fun (V : Type) (G : SimpleGraph V) (S : Set V) =>
    ({e : Sym2 V | ∃ a b, e = s(a,b) ∧ a∈S ∧ b∉S ∧ G.Adj a b} : Set (Sym2 V)).ncard
  let P := fun (V : Type) (G : SimpleGraph V) (S : Set V) =>
    ∃ a, ∃ p : G.Walk a a, p.IsCycle ∧ p.toSubgraph.verts ⊆ S
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsBridgeless → (∀ v, G.degree v=3) → G.edgeFinset.card<30 → G.Connected → G.CliqueFree 3 →
    (∀ L, P V G L → P V G Lᶜ → 3≤C V G L) →
    (∃ L, C V G L=3 ∧ P V G L ∧ P V G Lᶜ) →
    (∀ (W : Type) [Fintype W] [DecidableEq W] (J : SimpleGraph W) [DecidableRel J.Adj],
      J.IsBridgeless → (∀ v, J.degree v=3) → J.edgeFinset.card<G.edgeFinset.card → N W J) → N V G

/-- The small triangle-free cyclically 4-connected core, without a two-even-set cover. -/
def H4 : Prop :=
  let N := fun (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] =>
    ∃ rows : List (Finset (Sym2 V)),
    (∀ S ∈ rows, S ⊆ G.edgeFinset ∧ ∀ v, Even (S.filter (v ∈ ·)).card) ∧
    (∀ e ∈ G.edgeFinset, ∃ S ∈ rows, e ∈ S) ∧
    5 * (rows.map Finset.card).sum ≤ 7 * G.edgeFinset.card
  let C := fun (V : Type) (G : SimpleGraph V) (S : Set V) =>
    ({e : Sym2 V | ∃ a b, e = s(a,b) ∧ a∈S ∧ b∉S ∧ G.Adj a b} : Set (Sym2 V)).ncard
  let P := fun (V : Type) (G : SimpleGraph V) (S : Set V) =>
    ∃ a, ∃ p : G.Walk a a, p.IsCycle ∧ p.toSubgraph.verts ⊆ S
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsBridgeless → (∀ v, G.degree v=3) → G.edgeFinset.card<30 → Nonempty V → G.Connected → G.CliqueFree 3 →
    (∀ L, P V G L → P V G Lᶜ → 4≤C V G L) →
    (¬ ∃ S T : Finset (Sym2 V), S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧
      S ∪ T = G.edgeFinset ∧ (∀ v, Even (S.filter (v ∈ ·)).card) ∧
      (∀ v, Even (T.filter (v ∈ ·)).card)) → N V G

open Finset

-- Credit: @sovrana
set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4 V _ _ G _ hb hc hs _
  classical
  let N := fun (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] =>
    ∃ rows : List (Finset (Sym2 V)),
    (∀ S ∈ rows, S ⊆ G.edgeFinset ∧ ∀ v, Even (S.filter (v ∈ ·)).card) ∧
    (∀ e ∈ G.edgeFinset, ∃ S ∈ rows, e ∈ S) ∧
    5 * (rows.map Finset.card).sum ≤ 7 * G.edgeFinset.card
  let C := fun (V : Type) (G : SimpleGraph V) (S : Set V) =>
    ({e : Sym2 V | ∃ a b, e = s(a,b) ∧ a∈S ∧ b∉S ∧ G.Adj a b} : Set (Sym2 V)).ncard
  let P := fun (V : Type) (G : SimpleGraph V) (S : Set V) =>
    ∃ a, ∃ p : G.Walk a a, p.IsCycle ∧ p.toSubgraph.verts ⊆ S
  have all : ∀ (m : Nat) (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V=m → G.IsBridgeless → (∀ v, G.degree v=3) → G.edgeFinset.card<30 → N V G := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro V _ _ G _ hn hb hc he
      have lower : (∀ (W : Type) [Fintype W] [DecidableEq W] (J : SimpleGraph W) [DecidableRel J.Adj],
      J.IsBridgeless → (∀ v, J.degree v=3) → J.edgeFinset.card<G.edgeFinset.card → N W J) := by
        intro W _ _ J _ hb' hc' hs'
        have cG : 2*G.edgeFinset.card=3*Fintype.card V := by
          rw [← G.sum_degrees_eq_twice_card_edges]
          simp [hc,Nat.mul_comm]
        have cJ : 2*J.edgeFinset.card=3*Fintype.card W := by
          rw [← J.sum_degrees_eq_twice_card_edges]
          simp [hc',Nat.mul_comm]
        exact ih (Fintype.card W) (by omega) W J rfl hb' hc' (hs'.trans he)
      by_cases ne : Nonempty V
      · by_cases pair : ∃ S T : Finset (Sym2 V), S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧
      S ∪ T = G.edgeFinset ∧ (∀ v, Even (S.filter (v ∈ ·)).card) ∧
      (∀ v, Even (T.filter (v ∈ ·)).card)
        · obtain ⟨S,T,hS,hT,hU,hse,hte⟩ := pair
          exact existing_two_even_native_h1 G hc S T hS hT hU hse hte
        by_cases conn : G.Connected
        · by_cases hx : ∃ X : Finset V, G.IsNClique 3 X
          · exact h1 V G hb hc he (Or.inr ⟨conn,hx⟩) lower
          have hf : G.CliqueFree 3 := fun X hX => hx ⟨X,hX⟩
          by_cases two : ∃ L, C V G L=2 ∧ P V G L ∧ P V G Lᶜ
          · exact h2 V G hb hc he conn hf two lower
          have hlow (L) (hL : P V G L) (hR : P V G Lᶜ) : 3≤C V G L := by
            have h : 2≤C V G L := cut_floor G conn hb L hL hR
            have hn : C V G L≠2 := fun eq => two ⟨L,eq,hL,hR⟩
            omega
          by_cases three : ∃ L, C V G L=3 ∧ P V G L ∧ P V G Lᶜ
          · exact h3 V G hb hc he conn hf hlow three lower
          have hcore (L) (hL : P V G L) (hR : P V G Lᶜ) : 4≤C V G L := by
            have h := hlow L hL hR
            have hn : C V G L≠3 := fun eq => three ⟨L,eq,hL,hR⟩
            omega
          exact h4 V G hb hc he ne conn hf hcore pair
        · exact h1 V G hb hc he (Or.inl ⟨ne,conn⟩) lower
      · have eV : IsEmpty V := not_nonempty_iff.mp ne
        refine ⟨[],by simp,?_,by simp⟩
        intro e _
        induction e using Sym2.inductionOn with
        | hf u _ => exact isEmptyElim u
  obtain ⟨rows,hr,hcover,hcost⟩ := all (Fintype.card V) V G rfl hb hc hs
  exact H1EvenLists.official_cover G rows (fun S hS => (hr S hS).1)
    (fun S hS => (hr S hS).2) hcover hcost

end OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
