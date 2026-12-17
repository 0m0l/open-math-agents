import OMAReductions.R_TotalColoringConjecture_total_coloring_conjecture_R1_H2_R1

-- Credit: @Oceanswave

/-!
# Reduction R1 of `TotalColoringConjecture.total_coloring_conjecture.R1.H2.R1.H1`

Decomposes the `2 ≤ Δ ≤ 4` and `Δ = 5` hypotheses in `TotalColoringConjecture` into:
* `H1`: every finite simple graph of maximum degree at most `2` is totally `4`-colourable;
* `H2`: every finite simple graph with `3 ≤ Δ ≤ 4` satisfies `χ''(G) ≤ Δ + 2`;
* `H3`: Kostochka's reduction of a `Δ = 5` counterexample to a `5`-regular loopless multigraph
  whose support admits a perfect matching.
-/

namespace OMA.R_TotalColoringConjecture_total_coloring_conjecture_R1_H2_R1_H1_R1

open SimpleGraph
open scoped BigOperators

/-- Every finite simple graph of maximum degree at most `2` is totally `4`-colourable. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.maxDegree ≤ 2 → G.TotalColorable 4

/-- Total colouring upper bound `χ''(G) ≤ Δ + 2` for finite simple graphs with `3 ≤ Δ ≤ 4`. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    3 ≤ G.maxDegree → G.maxDegree ≤ 4 → G.totalChromaticNumber ≤ G.maxDegree + 2

/-- Kostochka's reduction of a `Δ = 5` counterexample to a `5`-regular matched multigraph. -/
def H3 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.maxDegree = 5 → ¬ G.TotalColorable 7 →
    ∃ (W : Type) (_ : Fintype W) (A : SimpleGraph W) (mult : W → W → ℕ),
      (∀ x y, mult x y = mult y x) ∧ (∀ x, mult x x = 0) ∧
      (∀ x, ∑ y, mult x y = 5) ∧ (∀ x y, A.Adj x y ↔ 0 < mult x y) ∧
      (∃ M : A.Subgraph, M.IsPerfectMatching) ∧
      ¬ ∃ (vc : W → Fin 7) (ec : W → W → Finset (Fin 7)),
        (∀ x y, ec x y = ec y x) ∧ (∀ x y, (ec x y).card = mult x y) ∧
        (∀ x y, A.Adj x y → vc x ≠ vc y) ∧ (∀ x y, vc x ∉ ec x y) ∧
        (∀ x y z, y ≠ z → Disjoint (ec x y) (ec x z))

theorem main : H1 → H2 → H3 →
    OMA.R_TotalColoringConjecture_total_coloring_conjecture_R1_H2_R1.H1 := by
  intro h1 h2 h3
  refine ⟨?_, h3⟩
  intro V _ _ G _ hlo hhi
  by_cases h2eq : G.maxDegree = 2
  · rw [h2eq]
    exact Nat.sInf_le (h1 G (le_of_eq h2eq))
  · exact h2 G (by omega) hhi

end OMA.R_TotalColoringConjecture_total_coloring_conjecture_R1_H2_R1_H1_R1
