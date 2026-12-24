import OMAReductions.R_opg_the_borodin_kostochka_conjecture_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

open Finset
open scoped Classical BigOperators

namespace OMA.R_opg_the_borodin_kostochka_conjecture_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-- Extend a disjoint partition of directed trails by a new edge. -/
def H1 : Prop :=
  ∀ (V I : Type) [DecidableEq V] [DecidableEq I] (index : V → I),
    let E := V × V
    let Q := Finset E × I × I
    let edges (p : Q) := p.1
    let ends (p : Q) : Finset I := if p.2.1 = p.2.2 then ∅ else {p.2.1, p.2.2}
    let legal (p : Q) :=
      p.1.Nonempty ∧ ∃ l : List E, l.Nodup ∧ l.toFinset = p.1 ∧
        l.map (fun e => index e.1) ++ [p.2.2] =
          p.2.1 :: l.map (fun e => index e.2)
    let good (T : Finset Q) := (∀ p ∈ T, legal p) ∧
      (T : Set Q).PairwiseDisjoint edges ∧ (T : Set Q).PairwiseDisjoint ends
    let score (T : Finset Q) := ∑ p ∈ T, 3 ^ (edges p).card
    ∀ (T : Finset Q) (e : E), good T → e ∉ T.biUnion edges → e.swap ∉ T.biUnion edges →
      ∃ f ∈ ({e, e.swap} : Finset E), ∃ U : Finset Q, good U ∧ f ∈ U.biUnion edges ∧
        U.biUnion edges ⊆ insert f (T.biUnion edges) ∧ score T < score U

/-- Build the shore dynamics using the directed-trail extension rule. -/
def H2 : Prop :=
  (∀ (V I : Type) [DecidableEq V] [DecidableEq I] (index : V → I),
    let E := V × V
    let Q := Finset E × I × I
    let edges (p : Q) := p.1
    let ends (p : Q) : Finset I := if p.2.1 = p.2.2 then ∅ else {p.2.1, p.2.2}
    let legal (p : Q) :=
      p.1.Nonempty ∧ ∃ l : List E, l.Nodup ∧ l.toFinset = p.1 ∧
        l.map (fun e => index e.1) ++ [p.2.2] =
          p.2.1 :: l.map (fun e => index e.2)
    let good (T : Finset Q) := (∀ p ∈ T, legal p) ∧
      (T : Set Q).PairwiseDisjoint edges ∧ (T : Set Q).PairwiseDisjoint ends
    let score (T : Finset Q) := ∑ p ∈ T, 3 ^ (edges p).card
    ∀ (T : Finset Q) (e : E), good T → e ∉ T.biUnion edges → e.swap ∉ T.biUnion edges →
      ∃ f ∈ ({e, e.swap} : Finset E), ∃ U : Finset Q, good U ∧ f ∈ U.biUnion edges ∧
        U.biUnion edges ⊆ insert f (T.biUnion edges) ∧ score T < score U) →
  let SG:=SimpleGraph.{0}
  let O (W:Type) (K:SG W) :=
  ∀ P:(W:Type)→SG W→Prop, (∀ W (K:SG W), Nonempty (K ≃g (⊤:SG (Fin 5)))→P W K)→(∀ M N W (A:SG M) (B:SG N) (K:SG W) (x y:M) (z:N) (S:Set N) (e:M ⊕ {n:N // n ≠ z} ≃ W), P M A→P N B→A.Adj x y→(∃ n ∈ S, B.Adj z n)→(∃ n ∉ S, B.Adj z n)→(∀ m m', K.Adj (e (.inl m)) (e (.inl m'))↔A.Adj m m'∧s(m, m') ≠ s(x, y))→(∀ n n', K.Adj (e (.inr n)) (e (.inr n'))↔B.Adj n n')→(∀ m n, K.Adj (e (.inl m)) (e (.inr n))↔B.Adj z n∧(m=x∧↑n ∈ S ∨ m=y∧↑n ∉ S))→P W K)→P W K;
  (∀ U [Fintype U] (J:SG U),
  ¬ J.Colorable 4→(∀ T:J.Subgraph, T ≠ ⊤→T.coe.Colorable 4) →
  ¬ O U J→18 * Fintype.card U≤8 * J.edgeSet.ncard + 4) →
  let good {V:Type} (G:SG V) :=
  G.CliqueFree 9∧∀ v, (G.neighborSet v).ncard≤9
  ∀ V [Fintype V] [DecidableEq V] (G:SG V) [DecidableRel G.Adj], good G→¬ G.Colorable 8 →
  (∀ W [Fintype W] (J:SG W), Fintype.card W < Fintype.card V → good J→J.Colorable 8) →
  let c (S:Set V):=(G.induce S).Colorable 4
  ∃ A:Set (Set V),A.Nonempty∧(∀ S∈A,Sᶜ∈A)∧
    ∃ R:Set V→Set V→Prop,(∀ S T,R S T→c Sᶜ→c Tᶜ)∧
      ∀ S∈A,∃ T∈A,Relation.ReflTransGen R S T∧c T


theorem main : H1 → H2 → OMA.R_opg_the_borodin_kostochka_conjecture_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro splice dynamics
  dsimp only [OMA.R_opg_the_borodin_kostochka_conjecture_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2]
  intro _ density V _ _ G _ good uncolorable minimal _
  exact dynamics splice density V G good uncolorable minimal

end OMA.R_opg_the_borodin_kostochka_conjecture_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
