import Mathlib

/-! # Concentration bounds for two empirical Wasserstein distances
Source: https://mathoverflow.net/questions/384550

A general transfer bound answering the question for Wasserstein order one.
`W1` is the Kantorovich–Rubinstein dual definition of Wasserstein distance.
The Polish-space and finite-first-moment hypotheses put it in its usual
Wasserstein setting. `empirical` is the normalized sum of sample Dirac masses.
The conclusion bounds the two-sided deviation by the sum of the two one-sample
tail probabilities, so any known one-sample concentration bounds apply.
No independence between the two samples is necessary. The two-sided event is
written without subtraction, so that extended-real arithmetic is unambiguous.
-/
namespace OMA.S_mo_384550
open MeasureTheory
open scoped ENNReal

noncomputable def W1 {E : Type*} [MetricSpace E] [MeasurableSpace E]
    (μ ν : Measure E) : ℝ≥0∞ :=
  ⨆ f : {f : E → ℝ // LipschitzWith 1 f},
    ENNReal.ofReal |(∫ x, f.val x ∂μ) - (∫ x, f.val x ∂ν)|

noncomputable def empirical {E : Type*} [MeasurableSpace E]
    {n : ℕ} (x : Fin n → E) : Measure E :=
  (n : ℝ≥0∞)⁻¹ • ∑ i, Measure.dirac (x i)

/-- Two-sample W₁ concentration follows from the two one-sample tails. -/
theorem main :
    ∀ {E Ω : Type*} [MetricSpace E] [CompleteSpace E]
      [TopologicalSpace.SeparableSpace E]
      [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P]
      (μ ν : ProbabilityMeasure E) (x₀ : E),
      Integrable (fun x => dist x x₀) μ.toMeasure →
      Integrable (fun x => dist x x₀) ν.toMeasure →
      ∀ (n m : ℕ), 0 < n → 0 < m →
      ∀ (X : Ω → Fin n → E) (Y : Ω → Fin m → E),
      (∀ i, Measurable (fun ω => X ω i)) →
      (∀ j, Measurable (fun ω => Y ω j)) →
      ∀ (a b : ℝ≥0∞),
      P {ω | W1 μ.toMeasure ν.toMeasure >
                W1 (empirical (X ω)) (empirical (Y ω)) + (a + b) ∨
             W1 (empirical (X ω)) (empirical (Y ω)) >
                W1 μ.toMeasure ν.toMeasure + (a + b)} ≤
        P {ω | W1 μ.toMeasure (empirical (X ω)) > a} +
        P {ω | W1 ν.toMeasure (empirical (Y ω)) > b} := by
  sorry
end OMA.S_mo_384550
