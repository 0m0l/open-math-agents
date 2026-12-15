import Mathlib

/-!
# Distribution domination for the second and fourth moments of centered sums

Source: Iv Yar, https://mathoverflow.net/questions/345774 (CC BY-SA 4.0).
This theorem treats finite independent real families with fourth moments.
The scalar fourth moment follows by expanding the independent centered sum,
as in the classical Rosenthal moment estimates. Domination of the aggregate
laws outside zero suffices, even for different probability spaces.
Formalization: @thomasharvey94.
-/

namespace OMA.S_mo_345774
open ProbabilityTheory MeasureTheory Set
noncomputable def aggregate {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} [Fintype ι]
    (μ : Measure Ω) (X : ι → Ω → ℝ) : Measure ℝ :=
  (∑ i, Measure.map (X i) μ).restrict ({0}ᶜ : Set ℝ)

theorem main : ∀ {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {ι κ : Type} [Fintype ι] [Fintype κ] (X : ι → Ω → ℝ) (Y : κ → Ω' → ℝ),
    iIndepFun X μ → iIndepFun Y ν → (∀ i, Measurable (X i)) → (∀ i, Measurable (Y i)) →
    (∀ i, MemLp (X i) 4 μ) → (∀ i, MemLp (Y i) 4 ν) →
    (∀ i, (∫ x, X i x ∂μ) = 0) → (∀ i, (∫ x, Y i x ∂ν) = 0) →
    aggregate μ X ≤ aggregate ν Y →
    ((∫ x, (∑ i, X i x)^2 ∂μ) ≤ ∫ x, (∑ i, Y i x)^2 ∂ν) ∧
    ((∫ x, (∑ i, X i x)^4 ∂μ) ≤ 4 * ∫ x, (∑ i, Y i x)^4 ∂ν) := by
  sorry

end OMA.S_mo_345774
