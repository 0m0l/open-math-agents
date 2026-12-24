import OMAReductions.R_opg_the_borodin_kostochka_conjecture_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

open Finset
open scoped Classical

namespace OMA.R_opg_the_borodin_kostochka_conjecture_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-- Single moves that preserve the opposite coloring also preserve it along a path. -/
def H1 : Prop :=
  ∀ (S : Type) [Compl S] (c : S → Prop) (A : Set S) (R : S → S → Prop),
    (∀ a b, R a b → c aᶜ → c bᶜ) →
    (∀ a ∈ A, ∃ b ∈ A, Relation.ReflTransGen R a b ∧ c b) →
    ∀ a ∈ A, ∃ b ∈ A, c b ∧ (c aᶜ → c bᶜ)

/-- Construct a family closed under shore reversal, with paths to colorable shores. -/
def H2 : Prop :=
  (∀ (S L X:Type) [Fintype L] [Nonempty L] [DecidableEq X] (C:Set S) (U:S→Finset X) (P:L→X→Prop),
  (∀ w:S→ℕ,∃ s∈C,∀ t∈C,w t≤w s)→
  (∀ s∈C,∀ i x y,x∈U s→y∈U s→P i x→P i y→x=y)→
  ∃ s∈C,∃ H⊆U s,∃ l:X→L,Set.InjOn l (H:Set X)∧(∀ x∈H,P (l x) x)∧
    ∀ t∈C,H⊆U t→∀ i x,x∈U t→P i x→x∈H)→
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
  let F:=Finset V
  let T:=F×F×F
  let k (Q:F):=G.IsClique (Q:Set V)
  let f (X:F):=∀ Q⊆X,k Q→Q.card≠5
  let a (X:F):=Finset.sup (Finset.univ.filter (fun B:Finset F=>
    (∀ Q∈B,k Q∧Q.card=4)∧(∀ Q∈B,Q⊆X)∧(B:Set F).PairwiseDisjoint id))
    (fun B=>(G.edgeFinset∩(X\B.biUnion id).sym2).card+7*B.card)
  let ok (s:T):=Disjoint s.1 s.2.1∧Disjoint s.1 s.2.2∧Disjoint s.2.1 s.2.2∧
    s.1∪s.2.1∪s.2.2=Finset.univ∧f s.1∧f s.2.1
  let p (s:T):=a s.1+a s.2.1+5*s.2.2.card
  let m (s:T):=∀ t,ok t→p s≤p t
  (∃ s:T,ok s∧m s∧s.2.2=∅)→
  let c (S:Set V):=(G.induce S).Colorable 4
  ∃ A:Set (Set V),A.Nonempty∧(∀ S∈A,Sᶜ∈A)∧
    ∃ R:Set V→Set V→Prop,(∀ S T,R S T→c Sᶜ→c Tᶜ)∧
      ∀ S∈A,∃ T∈A,Relation.ReflTransGen R S T∧c T

theorem main : H1 → H2 → OMA.R_opg_the_borodin_kostochka_conjecture_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro propagate dynamics
  dsimp only [H2] at dynamics
  dsimp only [OMA.R_opg_the_borodin_kostochka_conjecture_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2]
  intro anchor density V _ _ G _ bounded uncolorable minimal initial
  obtain ⟨A, nonempty, reverse, R, step, path⟩ :=
    dynamics anchor density V G bounded uncolorable minimal initial
  exact ⟨A, nonempty, fun S hs =>
    ⟨reverse S hs, propagate (Set V) (fun T => (G.induce T).Colorable 4) A R step path S hs⟩⟩

end OMA.R_opg_the_borodin_kostochka_conjecture_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
