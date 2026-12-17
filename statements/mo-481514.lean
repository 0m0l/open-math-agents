import Mathlib

/-!
# Recovery of a Polish metric space from its 1-Wasserstein space

Source: https://mathoverflow.net/questions/481514
Question by Florentin Münch; formalization credited to @matteson.

We use Borel probability measures with finite first moment. The Wasserstein
cost is the infimum of the extended nonnegative distance integrals over all
couplings. On these measures it is finite and is the usual W₁ distance.
An isometric isomorphism is expressed by a bijection preserving this cost.
No compactness or preservation of Dirac masses is assumed.
-/

namespace OMA.S_mo_481514

open MeasureTheory
open scoped ENNReal

universe u v

variable (X : Type u) [MetricSpace X] [MeasurableSpace X]

/-- Finite first moment, with an existential basepoint, including empty spaces. -/
def HasFiniteFirstMoment (μ : ProbabilityMeasure X) : Prop :=
  ∃ x₀ : X, (∫⁻ x, edist x x₀ ∂(μ : Measure X)) ≠ ⊤

/-- The underlying set of the 1-Wasserstein space. -/
def P1 := {μ : ProbabilityMeasure X // HasFiniteFirstMoment X μ}

/-- Infimum transport cost over Borel probability couplings. -/
noncomputable def wassersteinOne (μ ν : P1 X) : ℝ≥0∞ :=
  ⨅ (γ : ProbabilityMeasure (X × X))
    (_ : (γ : Measure (X × X)).fst = (μ.val : Measure X))
    (_ : (γ : Measure (X × X)).snd = (ν.val : Measure X)),
    ∫⁻ z, edist z.1 z.2 ∂(γ : Measure (X × X))

/-- The recovery question for all Polish metric spaces. -/
theorem main :
    ∀ (X : Type u) (Y : Type v)
      [MetricSpace X] [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
      [MeasurableSpace X] [BorelSpace X]
      [MetricSpace Y] [CompleteSpace Y] [TopologicalSpace.SeparableSpace Y]
      [MeasurableSpace Y] [BorelSpace Y],
      (∃ e : P1 X ≃ P1 Y,
        ∀ μ ν : P1 X, wassersteinOne Y (e μ) (e ν) = wassersteinOne X μ ν) →
      Nonempty (X ≃ᵢ Y) := by
  sorry

end OMA.S_mo_481514
