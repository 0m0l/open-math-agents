import OMAReductions.R_opg_the_borodin_kostochka_conjecture_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

namespace BK.State
open Finset
open scoped Classical
noncomputable section
variable {V I : Type} [DecidableEq V] [DecidableEq I]
/-- A directed walk in the multigraph on indices, with each arc carrying its
original ordered pair of vertices. -/
private inductive IndexWalk (index : V → I) : I → I → List (V × V) → Prop
  | nil (a : I) : IndexWalk index a a []
  | cons {e : V × V} {b : I} {es : List (V × V)} :
      IndexWalk index (index e.2) b es → IndexWalk index (index e.1) b (e :: es)

private structure IndexTrail (V I : Type) where
  edges : Finset (V × V)
  start : I
  finish : I
  deriving DecidableEq

private def IndexTrail.Valid (p : IndexTrail V I) (index : V → I) : Prop :=
  p.edges.Nonempty ∧ ∃ es : List (V × V), es.Nodup ∧ es.toFinset = p.edges ∧
    IndexWalk index p.start p.finish es

private def IndexTrail.ends (p : IndexTrail V I) : Finset I :=
  if p.start = p.finish then ∅ else {p.start, p.finish}

private def IndexTrail.score (p : IndexTrail V I) : ℕ := 3 ^ p.edges.card

private def trailScore (T : Finset (IndexTrail V I)) : ℕ := ∑ p ∈ T, p.score

/-- Pairwise disjoint arc sets partition the matching. The open endpoints
are also pairwise disjoint. -/
private def TrailPartition (index : V → I) (T : Finset (IndexTrail V I)) : Prop :=
  (∀ p ∈ T, p.Valid index) ∧
  (T : Set (IndexTrail V I)).PairwiseDisjoint IndexTrail.edges ∧
  (T : Set (IndexTrail V I)).PairwiseDisjoint IndexTrail.ends


end
end BK.State

namespace BK.State
open Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
private def chooseMarkIndex (F : FirstFamily G)
    (split : ∀ D : Finset V, Option (SpecialSplit (G := G) D)) (v : V) : MarkIndex V :=
  if h : ∃ k, ValidMarkIndex F split v k then Classical.choose h else MarkIndex.paired ∅ ∅

private lemma chooseMarkIndex_valid (F : FirstFamily G)
    (split : ∀ D : Finset V, Option (SpecialSplit (G := G) D)) {v : V}
    (h : ∃ k, ValidMarkIndex F split v k) : ValidMarkIndex F split v (chooseMarkIndex F split v) := by
  unfold chooseMarkIndex
  rw [dif_pos h]
  exact Classical.choose_spec h

private def makeIndexing (F : FirstFamily G) (M : MarkMatching G)
    (split : ∀ D : Finset V, Option (SpecialSplit (G := G) D))
    (hs : ∀ D, (split D).isSome ↔ ∃ K, SpecialPair G D K)
    (hi : ∀ v ∈ M.marks false ∪ M.marks true, ∃ k, ValidMarkIndex F split v k) :
    MarkIndexing F M :=
  MarkIndexing.mk split hs (chooseMarkIndex F split)
    (fun v hv => chooseMarkIndex_valid F split (hi v hv))

private instance : Fintype (MarkIndex V) :=
  Fintype.ofInjective (fun k : MarkIndex V =>
    match k with
    | MarkIndex.required i slot => Sum.inl (i, slot)
    | MarkIndex.paired C D => Sum.inr (C, D)) (by intro a b h; cases a <;> cases b <;> simp_all)

private instance {I : Type} [Fintype I] : Fintype (IndexTrail V I) :=
  Fintype.ofInjective (fun p : IndexTrail V I => (p.edges, p.start, p.finish))
    (by intro a b h; cases a; cases b; simpa using h)

private def EligibleTrails (F : FirstFamily G)
    (split : ∀ D : Finset V, Option (SpecialSplit (G := G) D))
    (H : Bool → Finset V) (root : State G) : Set (Finset (IndexTrail V (MarkIndex V))) :=
  {T | ∃ (M : MarkMatching G) (J : MarkIndexing F M),
    J.split = split ∧ J.index = chooseMarkIndex F split ∧
      J.Admissible H root ∧ TrailPartition J.index T ∧ T.biUnion IndexTrail.edges = M.edges}

/-- The feasible partitions form a finite set. -/
theorem eligibleTrails_finite (F : FirstFamily G)
    (split : ∀ D : Finset V, Option (SpecialSplit (G := G) D))
    (H : Bool → Finset V) (root : State G) : (EligibleTrails F split H root).Finite :=
  Set.toFinite _

/-- A full anchor state makes the empty matching and empty trail partition feasible. -/
theorem eligibleTrails_empty (F : FirstFamily G)
    (split : ∀ D : Finset V, Option (SpecialSplit (G := G) D))
    (hsplit : ∀ D, (split D).isSome ↔ ∃ K, SpecialPair G D K)
    {H : Bool → Finset V} {root : State G}
    (hfull : ∃ s ∈ F.carrier, HeldReach H root s ∧ Holds H s ∧ s.vacancies = ∅) :
    ∅ ∈ EligibleTrails F split H root := by
  obtain ⟨s, hs, hr, hH, _⟩ := hfull
  let M : MarkMatching G := MarkMatching.mk ∅ (by simp) (by simp) (by simp) (by simp)
  have hM (b : Bool) : M.marks b = ∅ := by simp [MarkMatching.marks, MarkMatching.edges, M]
  let J := makeIndexing F M split hsplit (by simp [hM])
  refine ⟨M, J, rfl, rfl, ⟨?_, ?_, s, hs, hr, hH, ?_⟩, ?_, rfl⟩
  · simp [MarkMatching.Balanced, hM]
  · simp [hM]
  · exact fun b => by simp [hM]
  · simp [TrailPartition]

end
end BK.State

namespace OMA.R_opg_the_borodin_kostochka_conjecture_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
open Finset BK BK.State
open scoped Classical

private def MaximumTrails {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ (F : FirstFamily G) (split : ∀ D : Finset V, Option (SpecialSplit (G := G) D)),
    (∀ D, (split D).isSome ↔ ∃ K, SpecialPair G D K) →
    ∀ {H : Bool → Finset V} {root : State G},
    (∃ s ∈ F.carrier, HeldReach H root s ∧ Holds H s ∧ s.vacancies = ∅) →
    ∃ T ∈ EligibleTrails F split H root,
      ∀ U ∈ EligibleTrails F split H root, trailScore U ≤ trailScore T

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], MaximumTrails G

def H2 : Prop :=
  let SG:=SimpleGraph.{0}
  let O (W:Type)(K:SG W):=
  ∀ P:(W:Type)→SG W→Prop,(∀ W (K:SG W),Nonempty (K ≃g (⊤:SG (Fin 5)))→P W K)→(∀ M N W (A:SG M)(B:SG N)(K:SG W)(x y:M)(z:N)(S:Set N)(e:M ⊕ {n:N//n≠z} ≃ W),P M A→P N B→A.Adj x y→(∃ n∈S,B.Adj z n)→(∃ n∉S,B.Adj z n)→(∀ m m',K.Adj (e (.inl m)) (e (.inl m'))↔A.Adj m m'∧s(m,m')≠s(x,y))→(∀ n n',K.Adj (e (.inr n)) (e (.inr n'))↔B.Adj n n')→(∀ m n,K.Adj (e (.inl m)) (e (.inr n))↔B.Adj z n∧(m=x∧↑n∈S∨m=y∧↑n∉S))→P W K)→P W K;
  (∀ U [Fintype U](J:SG U),
  ¬ J.Colorable 4→(∀ T:J.Subgraph,T≠⊤→T.coe.Colorable 4)→
  ¬ O U J→18*Fintype.card U≤8*J.edgeSet.ncard+4)→
  ∀ V [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
  let g {W} (J : SimpleGraph W):=J.CliqueFree 9∧∀ v,(J.neighborSet v).ncard≤9
  g G→¬G.Colorable 8→
  (∀ W [Fintype W] (J : SimpleGraph W),Fintype.card W<Fintype.card V→ g J→J.Colorable 8)→
  BKMarkedModel.AnchorRule G → BKMarkedModel.MarkedFull G → MaximumTrails G → False

theorem main : H1 → H2 → OMA.R_opg_the_borodin_kostochka_conjecture_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro maximize finish
  dsimp only [OMA.R_opg_the_borodin_kostochka_conjecture_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2]
  intro density V _ _ G _ good uncolorable minimal anchored marked
  exact finish density V G good uncolorable minimal anchored marked (maximize V G)

end OMA.R_opg_the_borodin_kostochka_conjecture_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

namespace BKMarkedModel
export OMA.R_opg_the_borodin_kostochka_conjecture_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1 (MaximumTrails)
end BKMarkedModel
