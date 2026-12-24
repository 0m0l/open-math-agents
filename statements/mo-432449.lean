import Mathlib

/-! # Disintegration of measures: a confusion about an existence proof from a lecture note
Source: https://mathoverflow.net/questions/432449
-/

open MeasureTheory ProbabilityTheory Set TopologicalSpace
namespace OMA.S_mo_432449

theorem main : ∀ {Z X : Type*} [MetricSpace Z] [CompleteSpace Z] [SeparableSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] [MetricSpace X] [CompleteSpace X]
    [SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
    (π : Z → X) (hπ : Measurable π) (γ : Measure Z) [IsProbabilityMeasure γ],
    let μ := Measure.map π γ
    ∃ ν : Kernel X Z, IsMarkovKernel ν ∧
      (∀ᵐ x ∂μ, ν x (π ⁻¹' {x})ᶜ = 0) ∧
      (∀ C : Set Z, MeasurableSet C → Measurable fun z => (ν (π z) C).toReal) ∧
      (∀ f : Z → ℝ, Integrable f γ →
        ∫ z, f z ∂γ = ∫ x, (∫ y in π ⁻¹' {x}, f y ∂ν x) ∂μ) := by sorry

end OMA.S_mo_432449
