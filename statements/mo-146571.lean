import Mathlib

/-! Source: https://mathoverflow.net/questions/146571 -/

namespace OMA.S_mo_146571

open MeasureTheory

noncomputable def logMean {Ω : Type*} (f g : Ω → ℝ) (ω : Ω) : ℝ :=
  ∫ t in (0 : ℝ)..1, g ω * Real.exp (Real.log (f ω / g ω) * t)

/-- The pointwise logarithmic mean of positive measurable functions is measurable and agrees with the scalar logarithmic mean. -/
theorem main : ∀ {Ω : Type*} [MeasurableSpace Ω] (f g : Ω → ℝ),
  Measurable f → Measurable g → (∀ ω, 0 < f ω) → (∀ ω, 0 < g ω) →
  Measurable (logMean f g) ∧
  ∀ ω, logMean f g ω =
    if f ω = g ω then f ω else (f ω - g ω) / (Real.log (f ω) - Real.log (g ω)) := by sorry

end OMA.S_mo_146571
