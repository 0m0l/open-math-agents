import OMAReductions.R_opg_the_borodin_kostochka_conjecture_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

open scoped Classical

namespace OMA.R_opg_the_borodin_kostochka_conjecture_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-- A minimum counterexample admits a full partition with minimum packing potential. -/
def H1 : Prop :=
  let SG := SimpleGraph.{0}
  let good {V : Type} (G : SG V) :=
  G.CliqueFree 9 ∧ ∀ v, (G.neighborSet v).ncard ≤ 9
  ∀ V [Fintype V] [DecidableEq V] (G : SG V) [DecidableRel G.Adj], good G → ¬ G.Colorable 8 →
  (∀ W [Fintype W] (J : SG W), Fintype.card W < Fintype.card V → good J → J.Colorable 8) →
  let F := Finset V
  let C (K : F) := G.IsClique (K : Set V)
  let free (Y : F) := ∀ K ⊆ Y, C K → K.card ≠ 5
  let T := F × F × F
  let ok (s : T) := Disjoint s.1 s.2.1 ∧ Disjoint s.1 s.2.2 ∧ Disjoint s.2.1 s.2.2 ∧
    s.1 ∪ s.2.1 ∪ s.2.2 = Finset.univ ∧ free s.1 ∧ free s.2.1
  let a (Y : F) := Finset.sup (Finset.filter (fun (B : Finset F) =>
    (∀ Q ∈ B, C Q ∧ Q.card = 4) ∧ (∀ Q ∈ B, Q ⊆ Y) ∧ (B : Set F).PairwiseDisjoint id) Finset.univ)
    (fun B => (G.edgeFinset ∩ (Y \ B.biUnion id).sym2).card + 7 * B.card)
  let score (s : T) := a s.1 + a s.2.1 + 5 * s.2.2.card
  ∃ s : T, ok s ∧ s.2.2 = ∅ ∧ ∀ t, ok t → score s ≤ score t

/-- A full minimum-potential partition starts the one-shore coloring argument. -/
def H2 : Prop :=
  (∀ (S : Type) [Fintype S] [Nonempty S] (r : S→S→Prop),
  let p := Relation.ReflTransGen r
  ∃ a, ∀ b, p a b→p b a) →
  let SG := SimpleGraph.{0}
  let O (W : Type) (K : SG W) :=
  ∀ P : (W : Type)→SG W→Prop, (∀ W (K : SG W), Nonempty (K ≃g (⊤ : SG (Fin 5)))→P W K)→(∀ M N W (A : SG M) (B : SG N) (K : SG W) (x y : M) (z : N) (S : Set N) (e : M ⊕ {n : N // n ≠ z} ≃ W), P M A→P N B→A.Adj x y→(∃ n ∈ S, B.Adj z n)→(∃ n ∉ S, B.Adj z n)→(∀ m m', K.Adj (e (.inl m)) (e (.inl m')) ↔ A.Adj m m'∧s(m, m') ≠ s(x, y))→(∀ n n', K.Adj (e (.inr n)) (e (.inr n')) ↔ B.Adj n n')→(∀ m n, K.Adj (e (.inl m)) (e (.inr n)) ↔ B.Adj z n∧(m = x∧↑n ∈ S ∨ m = y∧↑n ∉ S))→P W K)→P W K;
  (∀ U [Fintype U] (J : SG U),
  ¬ J.Colorable 4→(∀ T : J.Subgraph, T ≠ ⊤→T.coe.Colorable 4) →
  ¬ O U J→18 * Fintype.card U ≤ 8 * J.edgeSet.ncard + 4) →
  let good {V : Type} (G : SG V) :=
  G.CliqueFree 9∧∀ v, (G.neighborSet v).ncard ≤ 9
  ∀ V [Fintype V] [DecidableEq V] (G : SG V) [DecidableRel G.Adj], good G→¬ G.Colorable 8 →
  (∀ W [Fintype W] (J : SG W), Fintype.card W < Fintype.card V → good J→J.Colorable 8) →
  (
  let F := Finset V
  let C (K : F) := G.IsClique (K : Set V)
  let free (Y : F) := ∀ K ⊆ Y, C K→K.card ≠ 5
  let T := F × F × F
  let ok (s : T) := Disjoint s.1 s.2.1∧Disjoint s.1 s.2.2∧Disjoint s.2.1 s.2.2 ∧
    s.1 ∪ s.2.1 ∪ s.2.2 = Finset.univ∧free s.1∧free s.2.1
  let a (Y : F) := Finset.sup (Finset.filter (fun (B : Finset F) =>
    (∀ Q ∈ B, C Q∧Q.card = 4)∧(∀ Q ∈ B, Q ⊆ Y)∧(B : Set F).PairwiseDisjoint id) Finset.univ)
    (fun B => (G.edgeFinset ∩ (Y \ B.biUnion id).sym2).card + 7 * B.card)
  let score (s : T) := a s.1 + a s.2.1 + 5 * s.2.2.card
  ∃ s : T, ok s∧s.2.2 = ∅∧∀ t, ok t → score s ≤ score t) →
  let c (S : Set V) := (G.induce S).Colorable 4
    ∃ F : Set (Set V), F.Nonempty∧∀ S ∈ F, Sᶜ ∈ F ∧
      ∃ T ∈ F, c T∧(c Sᶜ→c Tᶜ)

theorem main : H1 → H2 → OMA.R_opg_the_borodin_kostochka_conjecture_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  classical
  intro initial color
  dsimp only [OMA.R_opg_the_borodin_kostochka_conjecture_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2]
  intro sink _ density V _ G bounded uncolorable minimal
  exact color sink density V G bounded uncolorable minimal (initial V G bounded uncolorable minimal)

end OMA.R_opg_the_borodin_kostochka_conjecture_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
