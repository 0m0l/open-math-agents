import Mathlib

/-!
# Continuous-time subadditive decomposition

Source: https://mathoverflow.net/questions/39638

For a stationary subadditive process in continuous time, the question asks
whether Kingman's additive minorant can be chosen in continuous time with
the same time constant. Stationarity is expressed over a jointly measurable,
measure-preserving semiflow. The short-interval envelope is an integrable
majorant of the absolute values of all increments in the first unit interval.
-/

-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

namespace OMA.S_mo_39638

open Filter MeasureTheory
open scoped NNReal Topology

/-- An integrable increment process that is covariant under time shifts. -/
def Stationary {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (shift : ℝ≥0 → Ω → Ω) (X : ℝ≥0 → ℝ≥0 → Ω → ℝ) : Prop :=
  Measurable (fun z : (ℝ≥0 × ℝ≥0) × Ω ↦ X z.1.1 z.1.2 z.2) ∧
  (∀ s t, s < t → Integrable (X s t) μ) ∧
  ∀ r s t, s < t → X (r + s) (r + t) =ᵐ[μ] fun ω ↦ X s t (shift r ω)

/-- The time constant is the limit of expected increments divided by elapsed time. -/
def HasTimeConstant {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℝ≥0 → ℝ≥0 → Ω → ℝ) (c : ℝ) : Prop :=
  Tendsto (fun t : ℝ≥0 ↦ (∫ ω, X 0 t ω ∂μ) / (t : ℝ)) atTop (𝓝 c)

theorem main : ∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (shift : ℝ≥0 → Ω → Ω) (X : ℝ≥0 → ℝ≥0 → Ω → ℝ) (c : ℝ),
    Measurable (fun z : ℝ≥0 × Ω ↦ shift z.1 z.2) →
    (∀ ω, shift 0 ω = ω) →
    (∀ r s ω, shift (r + s) ω = shift s (shift r ω)) →
    (∀ r, MeasurePreserving (shift r) μ μ) →
    Stationary μ shift X →
    (∀ᵐ ω ∂μ, ∀ r s t, r < s → s < t → X r t ω ≤ X r s ω + X s t ω) →
    (∃ h : Ω → ℝ, Integrable h μ ∧ ∀ᵐ ω ∂μ, ∀ s t, s < t → t ≤ 1 → |X s t ω| ≤ h ω) →
    HasTimeConstant μ X c →
    ∃ Y : ℝ≥0 → ℝ≥0 → Ω → ℝ, Stationary μ shift Y ∧ HasTimeConstant μ Y c ∧
      (∀ r s t, r < s → s < t → ∀ᵐ ω ∂μ, Y r t ω = Y r s ω + Y s t ω) ∧
      ∀ s t, s < t → ∀ᵐ ω ∂μ, Y s t ω ≤ X s t ω := by
  sorry

end OMA.S_mo_39638
