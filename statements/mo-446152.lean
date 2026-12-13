import Mathlib

open MeasureTheory
open scoped ENNReal

namespace OMA.S_mo_446152

noncomputable def distribution {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f : α → ℝ) (r : ℝ≥0∞) : ℝ≥0∞ :=
  μ {x | r < ENNReal.ofReal |f x|}

noncomputable def weakL1Norm {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f : α → ℝ) : ℝ≥0∞ :=
  ⨆ s : ℝ≥0∞, ⨆ (_ : 0 < s), s * distribution μ f s

noncomputable def K {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (t : ℝ≥0∞) (f : α → ℝ) : ℝ≥0∞ :=
  ⨅ g : {g : α → ℝ // AEMeasurable g μ},
    weakL1Norm μ (f - g.1) + t * eLpNorm g.1 (⊤ : ℝ≥0∞) μ

theorem main : ∀ {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (t : ℝ≥0∞), 0 < t →
    ∀ (f : α → ℝ), AEMeasurable f μ →
    K μ t f =
      ⨅ M : ℝ≥0∞,
        t * M + ⨆ s : ℝ≥0∞, ⨆ (_ : 0 < s),
          s * distribution μ f (s + M) := by sorry

end OMA.S_mo_446152
