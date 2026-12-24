import OMAReductions.R_opg_the_borodin_kostochka_conjecture_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

namespace BK.State
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
private def orient (s : State G) (right : Bool) : State G := if right then s.swap else s
end BK.State



namespace BK
open Finset
open scoped BigOperators
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private structure Critical4 (J : SimpleGraph V) (S : Finset V) : Prop where
  stored_noColor : ∀ c : V → Fin 4, ¬ PC J S c
  stored_vertexMinimal : ∀ A ⊆ S, A ≠ S → ∃ c : V → Fin 4, PC J A c
  stored_edgeMinimal : ∀ K : SimpleGraph V, K ≤ J →
    (∃ a ∈ S, ∃ b ∈ S, J.Adj a b ∧ ¬ K.Adj a b) → ∃ c : V → Fin 4, PC K S c

private noncomputable def State.releasables (s : State G) : Finset V := by
  classical
  exact s.left.filter (s.ReleasableLeft)

private noncomputable def State.group (s : State G) (Q : Finset V) : Finset V := by
  classical
  exact s.releasables.filter (fun v => nb G s.right v = Q)

private noncomputable def State.supportClass (s : State G) (x : V) : Finset V :=
  fiveClass G (insert x (nb G s.right x))

private def contacts (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) : ℕ :=
  ∑ a ∈ A, (nb G B a).card

private abbrev Critical4.noColor := @Critical4.stored_noColor
private abbrev Critical4.vertexMinimal := @Critical4.stored_vertexMinimal
private abbrev Critical4.edgeMinimal := @Critical4.stored_edgeMinimal

end BK

namespace BKPackage28
export BK (Critical4 Critical4.mk Critical4.noColor Critical4.vertexMinimal Critical4.edgeMinimal contacts)
end BKPackage28

namespace BK
export BKPackage28 (Critical4 Critical4.mk Critical4.noColor Critical4.vertexMinimal Critical4.edgeMinimal contacts)
end BK

namespace BKPackage28
export BK.State (releasables group supportClass)
end BKPackage28

namespace BK.State
export BKPackage28 (releasables group supportClass)
end BK.State

namespace OMA.R_opg_the_borodin_kostochka_conjecture_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
open Finset BK BK.State
open scoped Classical

/-- Insert the new marked edge using the full-state witnesses for both potential vertices. -/
private def PotentialInsertion {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ {F : FirstFamily G} {M M' : MarkMatching G}
    (I : MarkIndexing F M) (I' : MarkIndexing F M')
    (hbal : M.Balanced I.index) (hbal' : M'.Balanced I'.index)
    {H : Bool → Finset V} (ha : F.Anchors H) (hmax : F.MaximalTips H)
    {root s t : State G} (hs : s ∈ F.carrier) (ht : t ∈ F.carrier) (hreach : HeldReach H root s)
    (hH : Holds H s) (hM : Holds M.marks s)
    (hsf : s.vacancies = ∅) (htf : t.vacancies = ∅)
    (right : Bool) {x g : V} (hx : x ∈ (s.orient right).left) (hg : g ∈ (t.orient right).left)
    (hxf : (s.orient right).FreeLeft x) (hgf : (t.orient right).FreeLeft g)
    (hxr : (s.orient right).ReleasableLeft x) (hgr : (t.orient right).ReleasableLeft g)
    (hAdj : G.Adj x g) (hn : fiveClass G (insert x (nb G (s.orient right).right x)) ≠
      fiveClass G (insert g (nb G (t.orient right).right g)))
    (hleft : M'.marks right ⊆ insert g (M.marks right))
    (hright : M'.marks (!right) ⊆ insert x (M.marks (!right)))
    (hdisj : Disjoint (M'.marks false ∪ M'.marks true) (H false ∪ H true)),
    I'.Admissible H root

/-- Optional-support mover branch of Lemma 5.4. -/
private def OptionalMover {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ {F : FirstFamily G} {M M' : MarkMatching G}
    (I : MarkIndexing F M) (I' : MarkIndexing F M')
    (hbal : M.Balanced I.index) (hbal' : M'.Balanced I'.index)
    {H : Bool → Finset V} (ha : F.Anchors H)
    {root s : State G} (hs : s ∈ F.carrier) (hreach : HeldReach H root s)
    (hH : Holds H s) (hM : Holds M.marks s) (hfull : s.vacancies = ∅)
    (right : Bool) {g x : V} (hx : x ∈ (s.orient right).left)
    (hr : (s.orient right).ReleasableLeft x)
    (hopt : (s.orient right).swap.OptionalLeft
      (fiveClass G (insert x (nb G (s.orient right).right x))))
    (hAdj : G.Adj x g) (hn : ¬ ∃ K, Five G K ∧ x ∈ K ∧ g ∈ K)
    (hleft : M'.marks right ⊆ insert g (M.marks right))
    (hright : M'.marks (!right) ⊆ insert x (M.marks (!right)))
    (hdisj : Disjoint (M'.marks false ∪ M'.marks true) (H false ∪ H true)),
    I'.Admissible H root

/-- Paired-mover branch of Lemma 5.4. -/
private def PairedMover {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ {F : FirstFamily G} {M M' : MarkMatching G}
    (I' : MarkIndexing F M') (hbal' : M'.Balanced I'.index)
    {H : Bool → Finset V} (ha : F.Anchors H)
    {root s : State G} (hs : s ∈ F.carrier) (hreach : HeldReach H root s)
    (hH : Holds H s) (hM : Holds M.marks s) (hfull : s.vacancies = ∅)
    {C D : Finset V} (hp : F.PairedIndex C D) (right : Bool) {g x : V}
    (hx : x ∈ s.side right) (hxU : UniversalIn (G := G) (C ∪ D) x)
    (hr : (s.orient right).ReleasableLeft x)
    (hAdj : G.Adj x g) (hn : ¬ ∃ K, Five G K ∧ x ∈ K ∧ g ∈ K)
    (hxM' : x ∈ M'.marks (!right)) (hgi : I'.index g ≠ MarkIndex.paired C D)
    (hleft : M'.marks right ⊆ insert g (M.marks right))
    (hright : M'.marks (!right) ⊆ insert x (M.marks (!right)))
    (hdisj : Disjoint (M'.marks false ∪ M'.marks true) (H false ∪ H true)),
    I'.Admissible H root

/-- Free-mover branch of Lemma 5.4. -/
private def FreeMover {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ {F : FirstFamily G} {M M' : MarkMatching G}
    (I : MarkIndexing F M) (I' : MarkIndexing F M')
    (hbal : M.Balanced I.index) (hbal' : M'.Balanced I'.index)
    {H : Bool → Finset V} (ha : F.Anchors H) (hmax : F.MaximalTips H)
    {root s : State G} (hs : s ∈ F.carrier) (hreach : HeldReach H root s)
    (hH : Holds H s) (hM : Holds M.marks s) (hfull : s.vacancies = ∅)
    (right : Bool) {g x : V} (hx : x ∈ (s.orient right).left)
    (hf : (s.orient right).FreeLeft x) (hr : (s.orient right).ReleasableLeft x)
    (hAdj : G.Adj x g) (hn : ¬ ∃ K, Five G K ∧ x ∈ K ∧ g ∈ K)
    (hleft : M'.marks right ⊆ insert g (M.marks right))
    (hright : M'.marks (!right) ⊆ insert x (M.marks (!right)))
    (hdisj : Disjoint (M'.marks false ∪ M'.marks true) (H false ∪ H true)),
    I'.Admissible H root


/-- Every eligible endpoint has an index, and the two marked endpoints have distinct indices. -/
private def RequiredNeighbor {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ (F : FirstFamily G) {s : State G}, s ∈ F.carrier → s.vacancies = ∅ →
  ∀ b : Bool, let a := s.orient b
  ∀ {x z}, x ∈ a.left → z ∈ a.left → a.ReleasableLeft x → a.ReleasableLeft z →
  G.Adj x z → nb G a.right x ≠ nb G a.right z → ¬ a.FreeLeft x →
  ¬ a.swap.OptionalLeft (fiveClass G (insert x (nb G a.right x))) →
  ∃ C D, F.PairedIndex C D ∧ UniversalIn (G := G) (C ∪ D) x

private def IndexConsequences {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ (F : FirstFamily G) {s : State G}, s ∈ F.carrier → s.vacancies = ∅ →
    ∀ b : Bool, let a := s.orient b
    ∀ {x z}, x ∈ a.left → z ∈ a.left → a.ReleasableLeft x → a.ReleasableLeft z →
    G.Adj x z → nb G a.right x ≠ nb G a.right z →
    (∀ (split : ∀ D : Finset V, Option (SpecialSplit (G := G) D)) {H : Bool → Finset V},
      F.Anchors H → F.MaximalTips H → Holds H s → ∃ k, ValidMarkIndex F split x k) ∧
    (∀ {M : MarkMatching G} (I : MarkIndexing F M), x ∈ M.marks false ∪ M.marks true →
      z ∈ M.marks false ∪ M.marks true → I.index x ≠ I.index z)

private def ReleasableSeparation {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ {s : State G}, s.Primary → s.vacancies = ∅ →
    ∀ {x z}, x ∈ s.left → z ∈ s.left → s.ReleasableLeft x → s.ReleasableLeft z →
    nb G s.right x ≠ nb G s.right z → ¬ ∃ K, Five G K ∧ x ∈ K ∧ z ∈ K

private def UniversalPairedIndex {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ {F : FirstFamily G} {M : MarkMatching G}
    (I : MarkIndexing F M) {C D : Finset V}, F.PairedIndex C D →
    ∀ {v : V}, UniversalIn (G := G) (C ∪ D) v →
    v ∈ M.marks false ∪ M.marks true → I.index v = MarkIndex.paired C D

private def PairedExhaustion {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ (F : FirstFamily G)
    {C D : Finset V} (hp : F.PairedIndex C D) {s : State G} (hs : s ∈ F.carrier),
    (s.left ∩ C).card = 4 ∧ (s.right ∩ D).card = 4 ∧
    (s.left ∩ C) ∪ (s.right ∩ D) = C ∪ D ∧
    LabelledPack (G := G) s.left (s.left ∩ C) C ∧
    LabelledPack (G := G) s.right (s.right ∩ D) D

private def PotentialSeparation {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ (F : FirstFamily G)
    {s t : State G} (hs : s ∈ F.carrier) (ht : t ∈ F.carrier)
    (hsf : s.vacancies = ∅) (htf : t.vacancies = ∅)
    {x z : V} (hx : x ∈ s.left) (hz : z ∈ t.left)
    (hfx : s.FreeLeft x) (hfz : t.FreeLeft z)
    (hrx : s.ReleasableLeft x) (hrz : t.ReleasableLeft z)
    (hneq : fiveClass G (insert x (nb G s.right x)) ≠ fiveClass G (insert z (nb G t.right z))),
    ¬ ∃ K, Five G K ∧ x ∈ K ∧ z ∈ K

private def PotentialFacts {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  (∀ (F : FirstFamily G)
    {H : Bool → Finset V} (ha : F.Anchors H) (hmax : F.MaximalTips H)
    {s t : State G} (hs : s ∈ F.carrier) (ht : t ∈ F.carrier)
    (hsH : Holds H s) (htH : Holds H t) (hsf : s.vacancies = ∅) (htf : t.vacancies = ∅)
    (right : Bool) {x y : V} (hx : x ∈ (s.orient right).left) (hy : y ∈ (t.orient right).left)
    (hxf : (s.orient right).FreeLeft x) (hyf : (t.orient right).FreeLeft y)
    (hxr : (s.orient right).ReleasableLeft x) (hyr : (t.orient right).ReleasableLeft y)
    (hxy : x ≠ y)
    (he : fiveClass G (insert x (nb G (s.orient right).right x)) =
      fiveClass G (insert y (nb G (t.orient right).right y))),
    G.Adj x y) ∧
  (∀ (F : FirstFamily G)
    (split : ∀ D : Finset V, Option (SpecialSplit (G := G) D))
    {H : Bool → Finset V} (ha : F.Anchors H) (hmax : F.MaximalTips H)
    {s : State G} (hs : s ∈ F.carrier) (hH : Holds H s) (hf : s.vacancies = ∅)
    (right : Bool) {x : V} (hx : x ∈ (s.orient right).left)
    (hfree : (s.orient right).FreeLeft x) (hr : (s.orient right).ReleasableLeft x),
    ∃ k, ValidMarkIndex F split x k)

private def GroupContacts {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ {J : SimpleGraph V} [DecidableRel J.Adj] {s : State G} (hs : s.Primary)
    {S : Finset V} (hJ : Critical4 J S) (hJG : J ≤ G) (hS : S ⊆ s.left)
    {x : V} (hx : x ∈ S) (hx5 : (nb J S x).card = 5)
    (hGroup : 2 ≤ (s.group (nb G s.right x)).card)
    {A : Finset V} (hA : A ⊆ s.group (nb G s.right x))
    (h5 : ∀ v ∈ A, (nb J S v).card = 5),
    let P := s.group (nb G s.right x)
    2 ≤ P.card ∧ P.card ≤ (s.supportClass x).card - 4 ∧
      (s.supportClass x).card - 4 ≤ 4 ∧ contacts G P (s.left \ S) ≤ P.card - A.card

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], Host G → GroupContacts G

def H2 : Prop :=
  let SG:=SimpleGraph.{0}
  let O (W:Type)(K:SG W):=
  ∀ P:(W:Type)→SG W→Prop,(∀ W (K:SG W),Nonempty (K ≃g (⊤:SG (Fin 5)))→P W K)→(∀ M N W (A:SG M)(B:SG N)(K:SG W)(x y:M)(z:N)(S:Set N)(e:M ⊕ {n:N//n≠z} ≃ W),P M A→P N B→A.Adj x y→(∃ n∈S,B.Adj z n)→(∃ n∉S,B.Adj z n)→(∀ m m',K.Adj (e (.inl m)) (e (.inl m'))↔A.Adj m m'∧s(m,m')≠s(x,y))→(∀ n n',K.Adj (e (.inr n)) (e (.inr n'))↔B.Adj n n')→(∀ m n,K.Adj (e (.inl m)) (e (.inr n))↔B.Adj z n∧(m=x∧↑n∈S∨m=y∧↑n∉S))→P W K)→P W K;
  (∀ U [Fintype U](J:SG U),
  ¬ J.Colorable 4→(∀ T:J.Subgraph,T≠⊤→T.coe.Colorable 4)→
  ¬ O U J→18*Fintype.card U≤8*J.edgeSet.ncard+4)→
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], Host G →
  BKMarkedModel.AnchorRule G → BKMarkedModel.MarkedFull G → BKMarkedModel.MaximumTrails G →
  PotentialInsertion G → OptionalMover G → PairedMover G → FreeMover G →
  RequiredNeighbor G →
  IndexConsequences G → ReleasableSeparation G → UniversalPairedIndex G → PairedExhaustion G → PotentialSeparation G → PotentialFacts G → GroupContacts G → False

theorem main : H1 → H2 → OMA.R_opg_the_borodin_kostochka_conjecture_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro cut finish
  dsimp only [OMA.R_opg_the_borodin_kostochka_conjecture_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2]
  intro density V _ _ G _ host anchored marked trails potentialInsert optionalMover pairedMover freeMover
    requiredNeighbor indexConsequences separateReleasables universalPairedIndex pairedExhaustion potentialSeparation potentialFacts
  exact finish density V G host anchored marked trails potentialInsert optionalMover pairedMover freeMover
    requiredNeighbor indexConsequences separateReleasables universalPairedIndex pairedExhaustion potentialSeparation potentialFacts (cut V G host)

end OMA.R_opg_the_borodin_kostochka_conjecture_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
