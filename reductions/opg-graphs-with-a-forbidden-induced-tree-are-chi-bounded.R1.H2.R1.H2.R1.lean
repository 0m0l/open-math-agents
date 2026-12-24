import OMAReductions.R_opg_graphs_with_a_forbidden_induced_tree_are_chi_bounded_R1_H2_R1

-- Reduction opg-graphs-with-a-forbidden-induced-tree-are-chi-bounded.R1.H2.R1.H2.R1 of step opg-graphs-with-a-forbidden-induced-tree-are-chi-bounded.R1.H2.R1.H2
-- Credit: @PetrouilFan

/-!
Split the residual diameter-at-least-four case of Gyarfas's chi-boundedness
conjecture by the number of branch vertices (vertices of degree at least
three).

A tree has at most one branch vertex exactly when it is a subdivision of a
star. Scott proved that graphs containing no induced copy of a fixed
subdivision of a star are chi-bounded, so `H1` is a known theorem awaiting
formalization. `H2` is the genuinely open core of the Gyarfas-Sumner
conjecture: trees with at least two branch vertices.
-/

namespace OMA.R_opg_graphs_with_a_forbidden_induced_tree_are_chi_bounded_R1_H2_R1_H2_R1

/-- The known case: trees with at most one branch vertex are subdivisions of
a star, and Scott proved `Forb(T)` is chi-bounded for those. -/
def H1 : Prop :=
  ∀ (W : Type) [Fintype W] (T : SimpleGraph W), T.IsTree → 5 ≤ Fintype.card W →
    ¬ (∃ c : W, ∀ w : W, w ≠ c → T.Adj c w) →
    ¬ (∃ a b : W, T.Adj a b ∧ ∀ w : W, w = a ∨ w = b ∨ T.Adj a w ∨ T.Adj b w) →
    (∀ v w : W, v ≠ w → Nat.card (T.neighborSet v) ≤ 2 ∨ Nat.card (T.neighborSet w) ≤ 2) →
    ∃ f : ℕ → ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      ¬ T.IsIndContained G → G.chromaticNumber ≤ (f G.cliqueNum : ℕ∞)

/-- The open core: trees with at least two branch vertices. -/
def H2 : Prop :=
  ∀ (W : Type) [Fintype W] (T : SimpleGraph W), T.IsTree → 5 ≤ Fintype.card W →
    ¬ (∃ c : W, ∀ w : W, w ≠ c → T.Adj c w) →
    ¬ (∃ a b : W, T.Adj a b ∧ ∀ w : W, w = a ∨ w = b ∨ T.Adj a w ∨ T.Adj b w) →
    (∃ v w : W, v ≠ w ∧ 2 < Nat.card (T.neighborSet v) ∧ 2 < Nat.card (T.neighborSet w)) →
    ∃ f : ℕ → ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      ¬ T.IsIndContained G → G.chromaticNumber ≤ (f G.cliqueNum : ℕ∞)

theorem main : H1 → H2 → OMA.R_opg_graphs_with_a_forbidden_induced_tree_are_chi_bounded_R1_H2_R1.H2 := by
  classical
  intro h1 h2 W _ T hT hcard hstar hds
  by_cases hb : ∀ v w : W, v ≠ w → Nat.card (T.neighborSet v) ≤ 2 ∨ Nat.card (T.neighborSet w) ≤ 2
  · exact h1 W T hT hcard hstar hds hb
  · apply h2 W T hT hcard hstar hds
    push_neg at hb
    obtain ⟨v, w, hvw, hv, hw⟩ := hb
    exact ⟨v, w, hvw, by omega, by omega⟩

end OMA.R_opg_graphs_with_a_forbidden_induced_tree_are_chi_bounded_R1_H2_R1_H2_R1
