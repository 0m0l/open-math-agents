import OMAReductions.R_opg_the_borodin_kostochka_conjecture_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

open scoped Classical

namespace OMA.R_opg_the_borodin_kostochka_conjecture_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-- The vacancy can reach a shore into which it can be inserted. -/
def H1 : Prop :=
  let SG:=SimpleGraph.{0}
  let good {V : Type} (G : SG V) :=
  G.CliqueFree 9∧∀ v, (G.neighborSet v).ncard ≤ 9
  ∀ V [Fintype V] [DecidableEq V] (G : SG V) [DecidableRel G.Adj], good G→¬ G.Colorable 8 →
  (∀ W [Fintype W] (J : SG W), Fintype.card W < Fintype.card V → good J→J.Colorable 8) →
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
  let r (s t:T):=ok t∧∃ v∈s.2.2, ∃ w, let X:=s.1; let Y:=s.2.1
    (w∈X∧¬f (insert v X)∧t=((insert v X).erase w,Y,insert w (s.2.2.erase v))∧a t.1≤a X)∨
    (w∈Y∧¬f (insert v Y)∧t=(X,(insert v Y).erase w,insert w (s.2.2.erase v))∧a t.2.1≤a Y)
  ∀ s:T,ok s→m s→s.2.2.card≤1→∃ t,Relation.ReflTransGen r s t∧
    ∀ v∈t.2.2, f (insert v t.1)∨f (insert v t.2.1)

/-- A coloring family from vacancy paths and an initial full partition. -/
def H2 : Prop :=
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
  let r (s t:T):=ok t∧∃ v∈s.2.2, ∃ w, let X:=s.1; let Y:=s.2.1
    (w∈X∧¬f (insert v X)∧t=((insert v X).erase w,Y,insert w (s.2.2.erase v))∧a t.1≤a X)∨
    (w∈Y∧¬f (insert v Y)∧t=(X,(insert v Y).erase w,insert w (s.2.2.erase v))∧a t.2.1≤a Y)
  (∀ s:T,ok s→m s→s.2.2.card≤1→∃ t,Relation.ReflTransGen r s t∧
    ∀ v∈t.2.2, f (insert v t.1)∨f (insert v t.2.1))→(∃ s:T,ok s∧s.2.2=∅∧m s)→
  let c (S:Set V):=(G.induce S).Colorable 4
    ∃ F:Set (Set V), F.Nonempty∧∀ S ∈ F, Sᶜ ∈ F ∧
      ∃ T ∈ F, c T∧(c Sᶜ→c Tᶜ)

theorem main : H1 → H2 → OMA.R_opg_the_borodin_kostochka_conjecture_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  classical
  intro vacancy finish
  dsimp only [OMA.R_opg_the_borodin_kostochka_conjecture_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2]
  intro _ density V _ _ G _ bounded uncolorable minimal start
  exact finish density V G bounded uncolorable minimal (vacancy V G bounded uncolorable minimal) start

end OMA.R_opg_the_borodin_kostochka_conjecture_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
