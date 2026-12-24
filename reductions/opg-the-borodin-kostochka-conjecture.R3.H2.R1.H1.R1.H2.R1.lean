import OMAReductions.R_opg_the_borodin_kostochka_conjecture_R3_H2_R1_H1_R1

namespace OMA.R_opg_the_borodin_kostochka_conjecture_R3_H2_R1_H1_R1_H2_R1

/-- Two complementary four-colorings give an eight-coloring. -/
def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) (S : Set V),
    (G.induce S).Colorable 4 → (G.induce Sᶜ).Colorable 4 → G.Colorable 8

/-- The Ore catalog and density bound give four-colorable shores in a minimum counterexample. -/
def H2 : Prop :=
  let tail := #[387,323,195,3084,2572,1548,24624,20528,12336];
  let O (W : Type) (K : SimpleGraph W) :=
  ∀ P : (W : Type) → SimpleGraph W → Prop, (∀ (W : Type) (K : SimpleGraph W), Nonempty (K ≃g (⊤ : SimpleGraph (Fin 5))) → P W K) → (∀ (M N W : Type) (A : SimpleGraph M) (B : SimpleGraph N) (K : SimpleGraph W) (x y : M) (z : N) (S : Set N) (e : M ⊕ {n : N // n ≠ z} ≃ W), P M A → P N B → A.Adj x y → (∃ n ∈ S, B.Adj z n) → (∃ n ∉ S, B.Adj z n) → (∀ m m', K.Adj (e (.inl m)) (e (.inl m')) ↔ A.Adj m m' ∧ s(m, m') ≠ s(x, y)) → (∀ n n', K.Adj (e (.inr n)) (e (.inr n')) ↔ B.Adj n n') → (∀ m n, K.Adj (e (.inl m)) (e (.inr n)) ↔ B.Adj z n ∧ (m = x ∧ ↑n ∈ S ∨ m = y ∧ ↑n ∉ S)) → P W K) → P W K;
  (∀ (W : Type) [Fintype W] (K : SimpleGraph W) [DecidableRel K.Adj],
  O W K →
  (∀ v, K.degree v ≤ 5) →
  (∀ a b c, K.degree a = 5 → K.degree b = 5 → K.degree c = 5 →
  a ≠ c → K.Adj a b → K.Adj b c → K.Adj a c) →
  ∃ rows ∈ ([#[30,29,27,23,15],
  #[124,412,27,23,15,449,417,354,226],
  #[1140,6256,1921,7040,99,83,51,780,652,396,6149,5130,3082],
  #[1140,6256,2945,6016,99,83,51,780,652,396,6153,5126,3082],
  #[2164,4216,6529,7682,99,83,51,1796,1668,1416,904,4109,2062],
  #[33220,66016,69121,36368,94216,61442]++tail++#[65577,32790],
  #[33220,66016,36353,69136,94216,61442]++tail++#[65573,32794],
  #[468,98752,3601,101888,28677,126976]++tail++#[65578,32810]]),
  ∃ e : W ≃ Fin rows.size,
  ∀ a b, K.Adj a b ↔ ((rows[(e a).val]?).getD 0).testBit (e b).val = true) →
  (∀ (U : Type) [Fintype U] (J : SimpleGraph U),
  ¬ J.Colorable 4 → (∀ T : J.Subgraph, T ≠ ⊤ → T.coe.Colorable 4) →
  ¬ O U J → 18 * Fintype.card U ≤ 8 * J.edgeSet.ncard + 4) →
  let good {V : Type} (G : SimpleGraph V) :=
  G.CliqueFree 9 ∧ ∀ v, (G.neighborSet v).ncard ≤ 9
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), good G → ¬ G.Colorable 8 →
  (∀ (W : Type) [Fintype W] (J : SimpleGraph W),
  Fintype.card W < Fintype.card V → good J → J.Colorable 8) →
  ∃ S : Set V, (G.induce S).Colorable 4 ∧ (G.induce Sᶜ).Colorable 4

theorem main : H1 → H2 → OMA.R_opg_the_borodin_kostochka_conjecture_R3_H2_R1_H1_R1.H2 := by
  intro combine shores
  dsimp only [OMA.R_opg_the_borodin_kostochka_conjecture_R3_H2_R1_H1_R1.H2]
  intro catalog density V _ G hGood
  classical
  by_contra noColor
  let bad (n : Nat) := ∃ (W : Type) (f : Fintype W) (K : SimpleGraph W),
    @Fintype.card W f = n ∧ (K.CliqueFree 9 ∧ ∀ v, (K.neighborSet v).ncard ≤ 9) ∧
      ¬ K.Colorable 8
  have existsBad : ∃ n, bad n := ⟨Fintype.card V, V, inferInstance, G, rfl, hGood, noColor⟩
  obtain ⟨W, f, K, hCard, hBound, hNo⟩ := Nat.find_spec existsBad
  letI := f
  have minimal : ∀ (U : Type) [Fintype U] (J : SimpleGraph U),
      Fintype.card U < Fintype.card W →
      (J.CliqueFree 9 ∧ ∀ v, (J.neighborSet v).ncard ≤ 9) → J.Colorable 8 := by
    intro U _ J hSmaller hGoodJ
    by_contra hn
    have contra : bad (Fintype.card U) := ⟨U, inferInstance, J, rfl, hGoodJ, hn⟩
    exact (not_le_of_gt (hCard ▸ hSmaller)) (Nat.find_min' existsBad contra)
  obtain ⟨S, hLeft, hRight⟩ := shores catalog density W K hBound hNo minimal
  exact hNo (combine W K S hLeft hRight)

end OMA.R_opg_the_borodin_kostochka_conjecture_R3_H2_R1_H1_R1_H2_R1
