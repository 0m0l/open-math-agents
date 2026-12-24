import OMAReductions.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1

namespace OMA.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H2_R1

/-- KY 2014, Theorem 4, specialized to 5-critical graphs. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    ¬ G.Colorable 4 → (∀ T : G.Subgraph, T ≠ ⊤ → T.coe.Colorable 4) →
    18 * Fintype.card V ≤ 8 * G.edgeSet.ncard + 10

/-- KY 2014, Corollary 12(ii), in the weaker form used for discharging. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    ¬ G.Colorable 4 → (∀ T : G.Subgraph, T ≠ ⊤ → T.coe.Colorable 4) →
    ∀ A B : Set V, Disjoint A B → G.IsIndepSet A →
      (∀ a ∈ A, (G.neighborSet a).ncard = 4) → (∀ b ∈ B, (G.neighborSet b).ncard = 5) →
      {p : V × V | p.1 ∈ A ∧ p.2 ∈ B ∧ G.Adj p.1 p.2}.ncard ≤ A.ncard + 3 * B.ncard

theorem main : H1 → H2 → OMA.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1.H2 := by
  intro hDensity hCross
  exact ⟨fun V _ G h => hDensity V G h.1 h.2, fun V _ G h => hCross V G h.1 h.2⟩

end OMA.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H2_R1
