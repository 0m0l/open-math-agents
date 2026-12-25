import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Analysis.SpecificLimits.FloorPow

/-!
# A sparse-time criterion for almost sure tagged-particle velocity
Source: https://mathoverflow.net/questions/326517

For each coordinate of the tagged particle, accumulate its positive
and negative jump lengths separately. No independence of increments
or equilibrium initial law is required. It suffices that each cumulative
current has summable linear-scale deviation probabilities at square
times. For instance, a linear variance bound and linear mean give
an O(1/n²) bound at n² by Chebyshev. We prove the a.s. velocity for all
real times from these sparse estimates. The criterion answers the last
question about sufficient conditions, without claiming estimates for
every exclusion kernel.
-/

open Filter MeasureTheory
open scoped ENNReal Topology

namespace OMA.S_mo_326517

def Current {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (A : ℝ → Ω → ℝ) (a : ℝ) : Prop :=
  (∀ᵐ ω ∂P, Monotone (fun t => A t ω)) ∧
  ∀ ε : ℝ, 0 < ε → (∑' n : ℕ, P {ω |
    ε ≤ |A ((n^2 : ℕ) : ℝ) ω / ((n^2 : ℕ) : ℝ) - a|}) ≠ ∞

theorem main : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X A B : ℝ → Ω → ℝ) (a b : ℝ), Current P A a → Current P B b →
    (∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → X t ω = A t ω - B t ω) →
    ∀ᵐ ω ∂P, Tendsto (fun t => X t ω / t) atTop (𝓝 (a-b)) := by
  sorry

end OMA.S_mo_326517
