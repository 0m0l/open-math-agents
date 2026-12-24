import Mathlib

/-! Source: https://mathoverflow.net/questions/129069 -/

namespace OMA.S_mo_129069

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory ProbabilityTheory

/-- Conditional expectation given an arbitrary sub-σ-algebra is the mean of a regular conditional distribution of the real-valued variable, calibrated on every observable event. -/
theorem main : ∀ {Ω : Type*} {m₀ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (m : MeasurableSpace Ω), m ≤ m₀ → ∀ Y : Ω → ℝ, Integrable Y μ →
  ∃ K : @Kernel Ω ℝ m inferInstance,
    IsMarkovKernel K ∧
    (μ[Y | m] =ᵐ[μ] fun a => ∫ y, y ∂K a) ∧
    ∀ (A : Set Ω) (B : Set ℝ),
      MeasurableSet[m] A → MeasurableSet B →
      (∫⁻ a in A, K a B ∂μ) = μ (A ∩ Y ⁻¹' B) := by sorry

end OMA.S_mo_129069
