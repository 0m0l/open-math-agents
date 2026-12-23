import OMAReductions.R_opg_the_borodin_kostochka_conjecture_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1
import Mathlib

namespace BK
open Finset BK.State

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {F : FirstFamily G} {M : MarkMatching G} {H : Bool → Finset V}

private structure ConflictDomain (F : FirstFamily G) (M : MarkMatching G)
    (H : Bool → Finset V) (D : Finset V) where
  members : Finset V
  capacity : ℕ
  universal : ∀ v ∈ members, UniversalIn (G := G) D v
  kind : members ⊆ F.balanceChoices H M (true,D) ∨
    (F.PairedIndex D D ∧ ∀ v ∈ members, v ∉ M.marks false ∪ M.marks true)

namespace ConflictDomain

variable {D : Finset V} (d : ConflictDomain F M H D)

private def selected (s : State G) : Finset V := s.left ∩ d.members

private def spares (s : State G) : Finset V := s.right ∩ d.members

private def Fits (s : State G) : Prop :=
  d.selected s = s.group (s.right ∩ D) ∧
  d.capacity + 1 = (d.selected s).card ∧ 2 ≤ (d.selected s).card ∧
  (d.spares s).card = d.capacity ∧
  (∀ v ∈ d.selected s, s.supportClass v = D) ∧
  ∃ A ⊆ D, Clq G A ∧ A.card = 6

end ConflictDomain
end BK

namespace BKConflictModel
export BK (ConflictDomain ConflictDomain.mk ConflictDomain.members ConflictDomain.capacity
  ConflictDomain.universal ConflictDomain.kind ConflictDomain.selected ConflictDomain.spares ConflictDomain.Fits)
end BKConflictModel

namespace BK
export BKConflictModel (ConflictDomain ConflictDomain.mk ConflictDomain.members ConflictDomain.capacity
  ConflictDomain.universal ConflictDomain.kind ConflictDomain.selected ConflictDomain.spares ConflictDomain.Fits)
end BK

namespace OMA.R_opg_the_borodin_kostochka_conjecture_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1
open Finset BK BK.State BKMovePremises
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

private def DensityPremise : Prop :=
  let SG:=SimpleGraph.{0}
  let O (W:Type)(K:SG W):=
  ∀ P:(W:Type)→SG W→Prop,(∀ W (K:SG W),Nonempty (K ≃g (⊤:SG (Fin 5)))→P W K)→(∀ M N W (A:SG M)(B:SG N)(K:SG W)(x y:M)(z:N)(S:Set N)(e:M ⊕ {n:N//n≠z} ≃ W),P M A→P N B→A.Adj x y→(∃ n∈S,B.Adj z n)→(∃ n∉S,B.Adj z n)→(∀ m m',K.Adj (e (.inl m)) (e (.inl m'))↔A.Adj m m'∧s(m,m')≠s(x,y))→(∀ n n',K.Adj (e (.inr n)) (e (.inr n'))↔B.Adj n n')→(∀ m n,K.Adj (e (.inl m)) (e (.inr n))↔B.Adj z n∧(m=x∧↑n∈S∨m=y∧↑n∉S))→P W K)→P W K;
  ∀ U [Fintype U](J:SG U),
  ¬ J.Colorable 4→(∀ T:J.Subgraph,T≠⊤→T.coe.Colorable 4)→
  ¬ O U J→18*Fintype.card U≤8*J.edgeSet.ncard+4

private def PacketExclusion {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ {J : SimpleGraph V} [DecidableRel J.Adj] {s : State G} (hs : s.Primary)
    {P D C : Finset V} {x z : V} (hPD : P ⊆ D) (hx : x ∈ D) (hxP : x ∉ P)
    (hz : z ∈ C) (hPacket : s.Packet C) (hxz : G.Adj x z)
    (hQualified : (nb G D z).card ≤ P.card)
    (hShare : s.SharesSupport)
    (hTrial : ∀ v ∈ P, ∃ t, s.DirectReplacement t v x ∧ x ∈ nb G s.right v ∧ t.SharesSupport)
    {S : Finset V} (hJ : Critical4 J S) (hJG : J ≤ G) (hS : S ⊆ s.left),
    Disjoint C S

private def NonfreeGroupGeometry {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ {s : State G} (hs : s.Primary)
    (hFull : s.vacancies = ∅) {x : V} (hx : x ∈ s.releasables)
    (hnFree : ¬ s.FreeLeft x) (hSix : 6 ≤ (s.supportClass x).card),
    let D := s.supportClass x
    let Q := nb G s.right x
    UniversalIn (G := G) D x ∧
      ((D.card = 8 ∧ ¬ s.OptionalLeft D ∧
        ∀ z ∈ s.group Q, ¬ s.FreeLeft z) ∨
        (D.card = 6 ∧ ∃ y ∈ Q, ∃ R,
          LabelledPack (G := G) s.left R (insert y R) ∧ x ∈ R ∧
          (insert y R) ∩ D = {x,y} ∧
          insert x (nb G univ x) = insert y (nb G univ y)))

private def GroupGeometry {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ {J : SimpleGraph V} [DecidableRel J.Adj] {s : State G} (hs : s.Primary)
    {S : Finset V} (hJ : Critical4 J S) (hJG : J ≤ G) (hS : S ⊆ s.left)
    {x : V} (hx : x ∈ S) (hx5 : (nb J S x).card = 5)
    (hP : 2 ≤ (s.group (nb G s.right x)).card),
    let Q := nb G s.right x
    let P := s.group Q
    let D := s.supportClass x
    Clq G P ∧ P ⊆ S ∧ s.right ∩ D = Q ∧ P.card + 4 ≤ D.card ∧
      D.card ≤ 8 ∧ ∃ A ⊆ D, Clq G A ∧ A.card = 6

private def PotentialUniversality {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ (F : FirstFamily G)
    {H : Bool → Finset V} (ha : F.Anchors H) (hmax : F.MaximalTips H)
    {s : State G} (hs : s ∈ F.carrier) (hH : Holds H s) (hfull : s.vacancies = ∅)
    (right : Bool) {x : V} (hx : x ∈ (s.orient right).left) (hf : (s.orient right).FreeLeft x)
    (hr : (s.orient right).ReleasableLeft x),
    let Q := nb G (s.orient right).right x
    let C := fiveClass G (insert x Q)
    UniversalIn (G := G) C x ∧ ∀ y ∈ Q, y ∉ H (!right) → UniversalIn (G := G) C y

private def ReservedTriangle {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ {J : SimpleGraph V} [DecidableRel J.Adj] {s : State G} (hs : s.Primary)
    (hFull : s.vacancies = ∅) (hShare : s.SharesSupport)
    {S : Finset V} (hJ : Critical4 J S) (hJG : J ≤ G) (hS : S ⊆ s.left)
    {x : V} (hx : x ∈ S) (hx5 : (nb J S x).card = 5)
    (hnFree : ¬ s.FreeLeft x) (hSix : (s.supportClass x).card = 6),
    ∃ T, T.card = 3 ∧ Clq J T ∧ T ⊆ (S.filter (fun v => (nb J S v).card = 4)) ∧
      (∀ v ∈ T, ¬ s.ReleasableLeft v) ∧ ∀ v ∈ T, J.Adj x v

private def MarkedGeometry {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ [HasOreCatalog], PotentialFacts G → PotentialSeparation G → UniversalPairedIndex G →
    ReleasableSeparation G → IndexConsequences G → RequiredNeighbor G → FreeMover G →
    PairedMover G → OptionalMover G → PotentialInsertion G → BKMarkedModel.MaximumTrails G →
    BKMarkedModel.MarkedFull G →
    ∀ (F : FirstFamily G) (hG : Host G) {H : Bool → Finset V}
      (ha : F.Anchors H) (hTips : F.MaximalTips H) {root : State G},
      (∃ s ∈ F.carrier, HeldReach H root s ∧ Holds H s ∧ s.vacancies = ∅) →
      ∃ (M : MarkMatching G) (I : MarkIndexing F M) (base : State G),
        I.Admissible H root ∧ (∃ s, FullMarkedState F H M root base s) ∧
          I.FullSupportGeometry H root base

private def InitialDomain {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ [HasOreCatalog], PotentialUniversality G → GroupGeometry G → NonfreeGroupGeometry G →
    PairedExhaustion G →
    ∀ {J : SimpleGraph V} [DecidableRel J.Adj]
      {F : FirstFamily G} {M : MarkMatching G} {H : Bool → Finset V}
      {I : MarkIndexing F M} {root base : State G},
    Host G → F.Anchors H → F.MaximalTips H → I.Admissible H root → M.Balanced I.index →
    ∀ {s : State G}, I.BalancedState H root base s →
    ∀ {S : Finset V}, Critical4 J S → J ≤ G → S ⊆ s.left →
    ∀ {x : V}, x ∈ S → (nb J S x).card = 5 →
    2 ≤ (s.group (nb G s.right x)).card →
    ((s.supportClass x).card = 6 → ∀ v ∈ s.group (nb G s.right x), s.FreeLeft v) →
    ∃ d : ConflictDomain F M H (s.supportClass x), d.Fits s

private def DomainTrial {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ [HasOreCatalog], PairedExhaustion G →
    ∀ {F : FirstFamily G} {M : MarkMatching G} {H : Bool → Finset V}
      {I : MarkIndexing F M} {root base : State G}
      {D : Finset V} (d : ConflictDomain F M H D),
      Host G → F.Anchors H → F.MaximalTips H → I.Admissible H root →
      ∀ {s : State G}, I.BalancedState H root base s → d.Fits s →
      ∀ {x y : V}, x ∈ d.selected s → y ∈ d.spares s →
      y ∈ nb G s.right x ∧ ∃ t, I.BalancedState H root base t ∧ s.DirectReplacement t x y

private def GeometryLaw : Prop := ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], MarkedGeometry G
private def DomainLaw : Prop := ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], InitialDomain G
private def TrialLaw : Prop := ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], DomainTrial G

def H1 : Prop := GeometryLaw

def H2 : Prop := DomainLaw

def H3 : Prop := TrialLaw

def H4 : Prop :=
  GeometryLaw → DomainLaw → TrialLaw →
  DensityPremise →
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], Host G →
  BKMarkedModel.AnchorRule G → BKMarkedModel.MarkedFull G → BKMarkedModel.MaximumTrails G →
  PotentialInsertion G → OptionalMover G → PairedMover G → FreeMover G →
  RequiredNeighbor G →
  IndexConsequences G → ReleasableSeparation G → UniversalPairedIndex G → PairedExhaustion G → PotentialSeparation G → PotentialFacts G → GroupContacts G → PacketExclusion G → NonfreeGroupGeometry G → GroupGeometry G → PotentialUniversality G → ReservedTriangle G → DirectedPreservation G → NoReturn G → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_opg_the_borodin_kostochka_conjecture_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H4 := by
  intro geom domain trial finish
  exact finish geom domain trial

end OMA.R_opg_the_borodin_kostochka_conjecture_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1
