import Mathlib

/-!
# Statement for `mo-348715`: Metric on probability measures satisfying the Pythagorean theorem

Source: https://mathoverflow.net/questions/348715

Let `E` be a Polish space and `ProbabilityMeasure E` the space of Borel probability
measures on `E` endowed with the topology of weak convergence. Does there exist a metric
`d` on `ProbabilityMeasure E` (ideally metrizing weak convergence) such that for every
nonempty compact convex set `Q ⊆ ProbabilityMeasure E` and every `θ : ProbabilityMeasure E`,
the metric projection `θ_star = argmin_{μ ∈ Q} d(μ, θ)` exists uniquely and satisfies the
Pythagorean inequality:
`∀ μ ∈ Q, d θ_star θ ^ 2 + d μ θ_star ^ 2 ≤ d μ θ ^ 2`?

We state the full affirmative theorem including metrization of weak convergence.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace OMA.S_mo_348715

/-- Standard real-valued metric axioms on a type `α`. -/
def IsMetric {α : Type*} (d : α → α → ℝ) : Prop :=
  (∀ x y, 0 ≤ d x y) ∧
  (∀ x y, d x y = 0 ↔ x = y) ∧
  (∀ x y, d x y = d y x) ∧
  (∀ x y z, d x z ≤ d x y + d y z)

/-- A distance function `d` metrizes a topology on `α` if open sets are precisely unions of
`d`-balls. -/
def MetrizesTopology {α : Type*} [TopologicalSpace α] (d : α → α → ℝ) : Prop :=
  ∀ s : Set α, IsOpen s ↔ ∀ x ∈ s, ∃ r : ℝ, 0 < r ∧ ∀ y : α, d x y < r → y ∈ s

/-- Convexity of a subset of `ProbabilityMeasure E` under probability mixtures. -/
def IsConvexProbSet {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    (Q : Set (ProbabilityMeasure E)) : Prop :=
  ∀ μ ∈ Q, ∀ ν ∈ Q, ∀ a b : ℝ≥0, a + b = 1 →
    ∃ ρ ∈ Q, (ρ : Measure E) = (a : ℝ≥0∞) • (μ : Measure E) + (b : ℝ≥0∞) • (ν : Measure E)

theorem main :
    ∀ (E : Type*) [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E],
      ∃ d : ProbabilityMeasure E → ProbabilityMeasure E → ℝ,
        IsMetric d ∧
        MetrizesTopology d ∧
        ∀ (Q : Set (ProbabilityMeasure E)),
          Q.Nonempty → IsCompact Q → IsConvexProbSet Q →
          ∀ θ : ProbabilityMeasure E,
            (∃! θ_star : ProbabilityMeasure E,
              θ_star ∈ Q ∧ ∀ μ ∈ Q, d θ_star θ ≤ d μ θ) ∧
            (∀ θ_star ∈ Q, (∀ μ ∈ Q, d θ_star θ ≤ d μ θ) →
              ∀ μ ∈ Q, d θ_star θ ^ 2 + d μ θ_star ^ 2 ≤ d μ θ ^ 2) := by
  sorry

end OMA.S_mo_348715
