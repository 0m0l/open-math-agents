import Mathlib

/-!
# Two ergodic decomposition theorems

Source: https://mathoverflow.net/questions/444729 (Salini Mendisi, 13 April 2023)
Credit: @sobrien032

Question: “I am wondering if there is a proof of this statement directly from the first one
(i.e. which avoids the measure disintegration machinery one usually employs to prove it).”

`main` states that the measure on ergodic components in the first decomposition yields the
pointwise decomposition in the second one, for each invariant probability measure `μ`.

Conventions:
* `X` is a compact metric space with its Borel sigma algebra, and `T : C(X, X)` is a
  continuous self-map. `InvariantProb T` and `ErgodicProb T` use Mathlib's probability measures,
  with `MeasurePreserving` and `Ergodic` respectively. Their sigma algebras are inherited from
  probability measures, where measurability is determined by evaluation on Borel sets.
  In this setting this is the Borel sigma algebra of the weak topology.
* For each `μ`, the hypothesis gives a mixing probability measure on the invariant subtype.
  “Supported on” means concentrated on the ergodic measures, expressed almost everywhere. Thus
  the integral over the ergodic measures is written over the invariant subtype. The test functions
  are all real continuous functions, which also give the complex-valued identity by taking real
  and imaginary parts.
* The conclusion gives one measurable map into the ergodic measures, defined on all of `X`.
  Its identity holds for every Borel set. The integral written as `∫⁻` is the nonnegative
  integral of the component's probability of that set.
* The Choquet proof of the first decomposition is background. Avoiding disintegration is a
  requirement on the proof method, so the proposition expresses the implication and the proof
  uses orbit averages and integration against the given mixing measure.
-/

open MeasureTheory

namespace OMA.S_mo_444729

/-- The invariant Borel probability measures for the self-map. -/
abbrev InvariantProb {X : Type*} [MeasurableSpace X] (T : X → X) :=
  {ν : ProbabilityMeasure X // MeasurePreserving T ν.toMeasure ν.toMeasure}

/-- The ergodic Borel probability measures for the self-map. -/
abbrev ErgodicProb {X : Type*} [MeasurableSpace X] (T : X → X) :=
  {ν : ProbabilityMeasure X // Ergodic T ν.toMeasure}

/-- The first decomposition implies the second decomposition. -/
theorem main : ∀ (X : Type*) [MetricSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (T : C(X, X)) (μ : InvariantProb T),
    (∃ mix : ProbabilityMeasure (InvariantProb T),
      (∀ᵐ ν ∂mix.toMeasure, Ergodic T ν.val.toMeasure) ∧
      ∀ f : C(X, ℝ), (∫ x, f x ∂μ.val.toMeasure) =
        ∫ ν, (∫ x, f x ∂ν.val.toMeasure) ∂mix.toMeasure) →
    ∃ β : X → ErgodicProb T, Measurable β ∧
      ∀ A : Set X, MeasurableSet A →
        μ.val.toMeasure A = ∫⁻ x, (β x).val.toMeasure A ∂μ.val.toMeasure := by
  sorry

end OMA.S_mo_444729
