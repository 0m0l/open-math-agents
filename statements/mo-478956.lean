import Mathlib

/-!
# The average cost of approximating point evaluations by sections

Source: https://mathoverflow.net/questions/478956
Credit: @kent234535

This formalizes the first question, the upper exponential rate for the
averaged cost. For a smooth projective variety with its specified real locus,
take `X` to be that compact locus and `Section d` to be the full space of
global sections of the degree-`d` tensor power of the ample line bundle.
Fix the Hermitian metric on the bundle used to define the pointwise norm,
and give every tensor power its induced metric. The resulting pointwise norms
are continuous and multiply under the product of sections. Sufficiently high
powers of an ample line bundle are globally generated, so at each point
some section has strictly positive norm. Any Borel probability measure is
allowed, including every absolutely continuous probability measure in the
question. The logarithm is extended by assigning zero the value `⊥`.
-/

namespace OMA.S_mo_478956

open MeasureTheory Filter Set

structure SectionValues (X : Type*) [TopologicalSpace X] where
  Section : ℕ → Type*
  value : ∀ {d}, Section d → X → ℝ
  nonneg : ∀ {d} (s : Section d) (x : X), 0 ≤ value s x
  continuous : ∀ {d} (s : Section d), Continuous (value s)
  mul : ∀ {d e}, Section d → Section e → Section (d + e)
  value_mul : ∀ {d e} (s : Section d) (t : Section e) (x : X),
    value (mul s t) x = value s x * value t x
  generated : ∃ m : ℕ, ∀ d ≥ m, ∀ x : X, ∃ s : Section d, 0 < value s x

noncomputable def l2 {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (S : SectionValues X) (μ : Measure X) {d : ℕ} (s : S.Section d) : ℝ :=
  Real.sqrt (∫⁻ x, ENNReal.ofReal (S.value s x ^ 2) ∂μ).toReal

noncomputable def cost {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (S : SectionValues X) (μ : Measure X) (d : ℕ) (x : X) : ℝ :=
  sInf {r : ℝ | ∃ s : S.Section d, 0 < S.value s x ∧
    r = l2 S μ s / S.value s x}

noncomputable def average {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (S : SectionValues X) (μ : Measure X) (d : ℕ) : ℝ :=
  ∫ x, cost S μ d x ∂μ

/-- The average cost has at most exponential growth. For fixed section data
and pointwise norms, the rate is uniform over all probability measures. -/
theorem main : ∀ {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (S : SectionValues X),
    ∃ C : ℝ, 0 < C ∧ ∀ (μ : Measure X) [IsProbabilityMeasure μ],
      Filter.limsup
        (fun d : ℕ => ENNReal.log (ENNReal.ofReal (average S μ d)) / ((d : ℝ) : EReal))
        atTop ≤ (C : EReal) := by
  sorry

end OMA.S_mo_478956
