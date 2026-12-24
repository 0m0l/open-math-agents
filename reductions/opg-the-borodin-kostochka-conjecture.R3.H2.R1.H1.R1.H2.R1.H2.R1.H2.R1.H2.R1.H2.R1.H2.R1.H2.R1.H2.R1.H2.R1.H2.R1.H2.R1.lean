import OMAReductions.R_opg_the_borodin_kostochka_conjecture_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

open Finset
open scoped Classical

namespace OMA.R_opg_the_borodin_kostochka_conjecture_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-- A full state retains the maximal anchors of the first family. -/
def H1 : Prop :=
  ∀ (V:Type) [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj],
  let g {W} (J:SimpleGraph W):=J.CliqueFree 9∧∀ v,(J.neighborSet v).ncard≤9
  g G→¬G.Colorable 8→
  (∀ W [Fintype W] (J:SimpleGraph W),Fintype.card W<Fintype.card V→ g J→J.Colorable 8)→
  let F:=Finset V
  let k (Q:F):=G.IsClique (Q:Set V)
  let c (Q:F):=k Q∧Q.card=5
  let f (X:F):=∀ Q⊆X,¬ c Q
  let a (X:F):=(univ.filter fun B:Finset F=>
    (∀ Q∈B,k Q∧Q.card=4∧Q⊆X)∧(B:Set F).PairwiseDisjoint id).sup
    (fun B=> (G.edgeFinset∩(X\B.biUnion id).sym2).card+7*B.card)
  let S:=F×F×F
  let u (s:S)(i:Bool):=if i then s.2.1 else s.1
  let o (s:S):=Disjoint s.1 s.2.1∧s.2.2=univ\(s.1∪s.2.1)∧f s.1∧f s.2.1
  let p (s:S):=a s.1+a s.2.1+5*s.2.2.card
  let R (s t:S):=o t∧∃ v∈s.2.2,∃ i,u t (!i)=u s (!i)∧
    (u t i=insert v (u s i)∨
     ¬f (insert v (u s i))∧∃ w∈u s i,u t i=(insert v (u s i)).erase w∧
        p t≤p s)
  let r:=Relation.ReflTransGen (fun A B:F=> c A∧c B∧4≤(A∩B).card)
  let d (Q:F)(C:F):=∀ x,x∈C↔∃ B,r Q B∧c B∧x∈B
  let q (C:F)(x:V):=x∈C∧∃ y∈C,y≠x∧¬G.Adj x y
  ∀ (D:Set S)(L:Bool→Set F),D.Nonempty→
  (∀ s∈D,o s∧s.2.2.card≤1∧∀ t,o t→p s≤p t)→
  (∀ s∈D,∀ t,R s t→t∈D)→
  (∀ s∈D,∀ i,∀ C∈L i,let Q:=u s i∩C; Q.card=4∧∃ B,c B∧Q⊆B∧d B C)→
  ∃ s∈D,s.2.2=∅∧∃ (H:Bool→F)(l:Bool→V→F),
    let h (t:S):=∀ i,H i⊆u t i
    h s∧(∀ i,Set.InjOn (l i) (H i:Set V)∧∀ x∈H i,l i x∈L i∧q (l i x) x)∧
    ∀ t∈D,h t→∀ i,∀ C∈L i,∀ x∈u t i,q C x→x∈H i

/-- Use a full anchored state to close the coloring argument. -/
def H2 : Prop :=
  let SG:=SimpleGraph.{0}
  let O (W:Type)(K:SG W):=
  ∀ P:(W:Type)→SG W→Prop,(∀ W (K:SG W),Nonempty (K ≃g (⊤:SG (Fin 5)))→P W K)→(∀ M N W (A:SG M)(B:SG N)(K:SG W)(x y:M)(z:N)(S:Set N)(e:M ⊕ {n:N//n≠z} ≃ W),P M A→P N B→A.Adj x y→(∃ n∈S,B.Adj z n)→(∃ n∉S,B.Adj z n)→(∀ m m',K.Adj (e (.inl m)) (e (.inl m'))↔A.Adj m m'∧s(m,m')≠s(x,y))→(∀ n n',K.Adj (e (.inr n)) (e (.inr n'))↔B.Adj n n')→(∀ m n,K.Adj (e (.inl m)) (e (.inr n))↔B.Adj z n∧(m=x∧↑n∈S∨m=y∧↑n∉S))→P W K)→P W K;
  (∀ U [Fintype U](J:SG U),
  ¬ J.Colorable 4→(∀ T:J.Subgraph,T≠⊤→T.coe.Colorable 4)→
  ¬ O U J→18*Fintype.card U≤8*J.edgeSet.ncard+4)→
  ∀ V [Fintype V] [DecidableEq V] (G:SG V) [DecidableRel G.Adj],
  let g {W} (J:SG W):=J.CliqueFree 9∧∀ v,(J.neighborSet v).ncard≤9
  g G→¬G.Colorable 8→
  (∀ W [Fintype W] (J:SG W),Fintype.card W<Fintype.card V→ g J→J.Colorable 8)→
  (let F:=Finset V
  let k (Q:F):=G.IsClique (Q:Set V)
  let c (Q:F):=k Q∧Q.card=5
  let f (X:F):=∀ Q⊆X,¬ c Q
  let a (X:F):=(univ.filter fun B:Finset F=>
    (∀ Q∈B,k Q∧Q.card=4∧Q⊆X)∧(B:Set F).PairwiseDisjoint id).sup
    (fun B=> (G.edgeFinset∩(X\B.biUnion id).sym2).card+7*B.card)
  let S:=F×F×F
  let u (s:S)(i:Bool):=if i then s.2.1 else s.1
  let o (s:S):=Disjoint s.1 s.2.1∧s.2.2=univ\(s.1∪s.2.1)∧f s.1∧f s.2.1
  let p (s:S):=a s.1+a s.2.1+5*s.2.2.card
  let R (s t:S):=o t∧∃ v∈s.2.2,∃ i,u t (!i)=u s (!i)∧
    (u t i=insert v (u s i)∨
     ¬f (insert v (u s i))∧∃ w∈u s i,u t i=(insert v (u s i)).erase w∧
        p t≤p s)
  let r:=Relation.ReflTransGen (fun A B:F=> c A∧c B∧4≤(A∩B).card)
  let d (Q:F)(C:F):=∀ x,x∈C↔∃ B,r Q B∧c B∧x∈B
  let q (C:F)(x:V):=x∈C∧∃ y∈C,y≠x∧¬G.Adj x y
  ∀ (D:Set S)(L:Bool→Set F),D.Nonempty→
  (∀ s∈D,o s∧s.2.2.card≤1∧∀ t,o t→p s≤p t)→
  (∀ s∈D,∀ t,R s t→t∈D)→
  (∀ s∈D,∀ i,∀ C∈L i,let Q:=u s i∩C; Q.card=4∧∃ B,c B∧Q⊆B∧d B C)→
  ∃ s∈D,s.2.2=∅∧∃ (H:Bool→F)(l:Bool→V→F),
    let h (t:S):=∀ i,H i⊆u t i
    h s∧(∀ i,Set.InjOn (l i) (H i:Set V)∧∀ x∈H i,l i x∈L i∧q (l i x) x)∧
    ∀ t∈D,h t→∀ i,∀ C∈L i,∀ x∈u t i,q C x→x∈H i)→False

theorem main : H1 → H2 → OMA.R_opg_the_borodin_kostochka_conjecture_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro anchored coloring
  dsimp only [OMA.R_opg_the_borodin_kostochka_conjecture_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2]
  intro _ density V _ _ G _ good uncolorable minimal
  exact (coloring density V G good uncolorable minimal
    (anchored V G good uncolorable minimal)).elim

end OMA.R_opg_the_borodin_kostochka_conjecture_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
