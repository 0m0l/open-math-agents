import Mathlib

/-!
# Convergence of probability measures against weakly sequentially continuous tests
Source: https://mathoverflow.net/questions/269533

The asker asks when weak convergence under uniform tightness by weakly compact
metrizable sets implies convergence against weakly sequentially continuous tests.
It does so for bounded tests. The assertion without a bound or a substitute
integrability condition fails even on the real line for a continuous integrable
test. The given weakly convergent subsequence can be indexed as the input sequence.
The comments discuss existence of that subsequence and do not give this upgrade.
-/

namespace OMA.S_mo_269533

open Filter MeasureTheory TopologicalSpace
open scoped Topology

def MetrizableTight {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : ℕ → ProbabilityMeasure X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : Set X, IsCompact K ∧ MetrizableSpace K ∧
    ∀ n, ((μ n : Measure X) Kᶜ).toReal < ε

theorem main :
    (∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      [SeparableSpace X] [MeasurableSpace (WeakSpace ℝ X)] [BorelSpace (WeakSpace ℝ X)]
      (μ : ℕ → ProbabilityMeasure (WeakSpace ℝ X)) (ν : ProbabilityMeasure (WeakSpace ℝ X)),
      MetrizableTight μ → Tendsto μ atTop (𝓝 ν) →
      ∀ f : WeakSpace ℝ X → ℝ, SeqContinuous f → (∃ C : ℝ, ∀ x, |f x| ≤ C) →
        Tendsto (fun n => ∫ x, f x ∂(μ n : Measure (WeakSpace ℝ X))) atTop
          (𝓝 (∫ x, f x ∂(ν : Measure (WeakSpace ℝ X))))) ∧
    (∃ (μ : ℕ → ProbabilityMeasure ℝ) (ν : ProbabilityMeasure ℝ) (f : ℝ → ℝ),
      MetrizableTight μ ∧ Tendsto μ atTop (𝓝 ν) ∧ Continuous f ∧
      (∀ n, Integrable f (μ n : Measure ℝ)) ∧ Integrable f (ν : Measure ℝ) ∧
      ¬ Tendsto (fun n => ∫ x, f x ∂(μ n : Measure ℝ)) atTop
          (𝓝 (∫ x, f x ∂(ν : Measure ℝ)))) := by
  sorry

end OMA.S_mo_269533
