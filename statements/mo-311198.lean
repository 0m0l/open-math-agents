import Mathlib

/-! # Lower bound on ε-covers of arbitrary manifolds
Source: https://mathoverflow.net/questions/311198 -/

namespace OMA.S_mo_311198

/-- Unnormalized Hausdorff content at diameter cutoff `δ`, allowing countable covers. -/
noncomputable def content {X : Type*} [EMetricSpace X] (k : ℕ) (δ : ENNReal)
    (M : Set X) : ENNReal :=
  ⨅ (U : ℕ → Set X) (_ : M ⊆ ⋃ n, U n) (_ : ∀ n, Metric.ediam (U n) ≤ δ),
    ∑' n, if U n = ∅ then 0 else Metric.ediam (U n) ^ k

/-- Minimum size of a finite closed-ball cover, or infinity if no finite cover exists. -/
noncomputable def coveringNumber {X : Type*} [MetricSpace X] (ε : ℝ) (M : Set X) : ENNReal :=
  ⨅ (n : ℕ) (_ : ∃ p : Fin n → X, M ⊆ ⋃ i, Metric.closedBall (p i) ε), (n : ENNReal)

theorem main : ∀ (d k : ℕ) (M : Set (EuclideanSpace ℝ (Fin d))) (ε : ℝ), 0 < ε →
    content k (ENNReal.ofReal (2 * ε)) M / (ENNReal.ofReal (2 * ε)) ^ k ≤
      coveringNumber ε M := by sorry

end OMA.S_mo_311198
