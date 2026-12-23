import Mathlib.NumberTheory.Padics.Complex

/-!
Interpret "some (non-canonical) metric" literally: no translation invariance,
integral model or particular compactification is specified. In the p-adic
topology both answers occur, even on a torus. In fact the construction works
on *any* metrizable group with a closed inclusion of the one-dimensional
torus of p-adic complex points, without a splitting. Thus it also works in
extensions with positive toric rank. It does not address boundedness in a
specified algebraic metric. The proposed reformulation using every proper
open set fails for all sequences in any nontrivial metric space.
-/
namespace OMA.S_mo_152447
open Topology Filter

def Compatible {G : Type} [TopologicalSpace G] (d : G → G → ℝ) : Prop :=
  (∀ x y, 0 ≤ d x y) ∧ (∀ x y, d x y = 0 ↔ x = y) ∧
  (∀ x y, d x y = d y x) ∧ (∀ x y z, d x z ≤ d x y + d y z) ∧
  ∀ s : Set G, IsOpen s ↔ ∀ x ∈ s, ∃ ε > 0, ∀ y, d x y < ε → y ∈ s

theorem main :
    (∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [MetricSpace G]
      (i : (PadicComplex p)ˣ →* G), IsClosedEmbedding i →
      (∃ d : G → G → ℝ, Compatible d ∧ ∀ x, d x 1 ≤ 1) ∧
      (∃ d : G → G → ℝ, Compatible d ∧ ∀ B : ℝ, ∃ x : G,
        (∃ k : ℕ, 0 < k ∧ x ^ k = 1) ∧ B < d x 1)) ∧
    (∀ (X : Type) [MetricSpace X] [Nontrivial X] (u : ℕ → X),
      ¬ ∀ U : Set X, IsOpen U → U ≠ Set.univ → ∀ᶠ n in atTop, u n ∉ U) := by
  sorry
end OMA.S_mo_152447
