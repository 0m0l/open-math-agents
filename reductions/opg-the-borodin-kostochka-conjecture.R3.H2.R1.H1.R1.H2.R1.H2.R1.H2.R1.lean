import OMAReductions.R_opg_the_borodin_kostochka_conjecture_R3_H2_R1_H1_R1_H2_R1_H2_R1

namespace OMA.R_opg_the_borodin_kostochka_conjecture_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

/-- A finite directed relation has a vertex from which every reachable vertex can return. -/
def H1 : Prop :=
  ∀ (S : Type) [Fintype S] [Nonempty S] (r : S → S → Prop),
  let p := Relation.ReflTransGen r
  ∃ a, ∀ b, p a b → p b a

/-- The graph-specific first-family construction and coloring, given finite sink selection. -/
def H2 : Prop :=
  (∀ (S : Type) [Fintype S] [Nonempty S] (r : S → S → Prop),
  let p := Relation.ReflTransGen r
  ∃ a, ∀ b, p a b → p b a) →
  let SG := SimpleGraph.{0}
  let double a b c d := #[1140,6256,a,b,99,83,51,780,652,396,c,d,3082]
  let tail := #[387,323,195,3084,2572,1548,24624,20528,12336];
  let O (W : Type) (K : SG W) :=
  ∀ P : (W : Type)→SG W→Prop, (∀ W (K : SG W), Nonempty (K ≃g (⊤ : SG (Fin 5)))→P W K)→(∀ M N W (A : SG M) (B : SG N) (K : SG W) (x y : M) (z : N) (S : Set N) (e : M ⊕ {n : N // n ≠ z} ≃ W), P M A→P N B→A.Adj x y→(∃ n ∈ S, B.Adj z n)→(∃ n ∉ S, B.Adj z n)→(∀ m m', K.Adj (e (.inl m)) (e (.inl m')) ↔ A.Adj m m'∧s(m, m') ≠ s(x, y))→(∀ n n', K.Adj (e (.inr n)) (e (.inr n')) ↔ B.Adj n n')→(∀ m n, K.Adj (e (.inl m)) (e (.inr n)) ↔ B.Adj z n∧(m = x∧↑n ∈ S ∨ m = y∧↑n ∉ S))→P W K)→P W K;
  (∀ W [Fintype W] (K : SG W) [DecidableRel K.Adj],
  O W K →
  (∀ v, K.degree v ≤ 5) →
  (let h v := K.degree v = 5; ∀ a b c, h a→h b→h c→a ≠ c→K.Adj a b→K.Adj b c→K.Adj a c) →
  ∃ R ∈ [#[30,29,27,23,15],
  #[124,412,27,23,15,449,417,354,226],
  double 1921 7040 6149 5130,
  double 2945 6016 6153 5126,
  #[2164,4216,6529,7682,99,83,51,1796,1668,1416,904,4109,2062],
  #[33220,66016,69121,36368,94216,61442]++tail++#[65577,32790],
  #[33220,66016,36353,69136,94216,61442]++tail++#[65573,32794],
  #[468,98752,3601,101888,28677,126976]++tail++#[65578,32810]],
  ∃ e : W ≃ Fin R.size,
  ∀ a b, K.Adj a b ↔ (R[(e a).val]?.getD 0).testBit (e b).val = true) →
  (∀ U [Fintype U] (J : SG U),
  ¬ J.Colorable 4→(∀ T : J.Subgraph, T ≠ ⊤→T.coe.Colorable 4) →
  ¬ O U J→18 * Fintype.card U ≤ 8 * J.edgeSet.ncard + 4) →
  let good {V : Type} (G : SG V) :=
  G.CliqueFree 9∧∀ v, (G.neighborSet v).ncard ≤ 9
  ∀ V [Fintype V] (G : SG V), good G→¬ G.Colorable 8 →
  (∀ W [Fintype W] (J : SG W), Fintype.card W < Fintype.card V → good J→J.Colorable 8) →
  let c (S : Set V) := (G.induce S).Colorable 4
    ∃ F : Set (Set V), F.Nonempty∧∀ S ∈ F, Sᶜ ∈ F ∧
      ∃ T ∈ F, c T∧(c Sᶜ→c Tᶜ)

theorem main : H1 → H2 → OMA.R_opg_the_borodin_kostochka_conjecture_R3_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro sink component
  exact component sink

end OMA.R_opg_the_borodin_kostochka_conjecture_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
