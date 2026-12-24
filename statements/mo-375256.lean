import Mathlib

open MeasureTheory Set
open scoped ENNReal

namespace OMA.S_mo_375256

namespace HardyGamma

/-- Decreasing rearrangement on the positive half-line. -/
noncomputable def starFun (k : ℝ → ℝ≥0∞) (s : ℝ) : ℝ≥0∞ :=
  sInf {a : ℝ≥0∞ | volume {x : ℝ | 0 < x ∧ a < k x} ≤ ENNReal.ofReal s}

/-- The maximal rearrangement f** in its variational form on nonatomic
Lebesgue space. The numerator is the integral of f* from zero to s. -/
noncomputable def maximalMean (f : ℝ → ℝ≥0∞) (s : ℝ) : ℝ≥0∞ :=
  (⨆ (E : Set ℝ) (_ : MeasurableSet E) (_ : E ⊆ Ioi 0)
      (_ : volume E ≤ ENNReal.ofReal s), ∫⁻ x in E, f x) / ENNReal.ofReal s

/-- Weighted Lorentz Gamma norm at exponent one. -/
noncomputable def gammaOne (w f : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ s in Ioi (0 : ℝ), w s * maximalMean f s

noncomputable def hardy (k h : ℝ → ℝ≥0∞) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ y in Ioo 0 t, h y * ∫⁻ s in Ioo y t, starFun k s

end HardyGamma

open HardyGamma

/-- A family of bounds on (0,∞) for the positive generalized Hardy operator.
One can take w(s) = s k*(s) and any integrable target weight v. -/
theorem main : ∀ (k h w v : ℝ → ℝ≥0∞), Measurable k → Measurable h →
    Measurable w → Measurable v →
    (∀ s : ℝ, 0 < s → ENNReal.ofReal s * starFun k s ≤ w s) →
    (∫⁻ s in Ioi (0 : ℝ), v s) < ∞ → gammaOne w h < ∞ →
    Measurable (hardy k h) ∧
    gammaOne v (hardy k h) ≤ (∫⁻ s in Ioi (0 : ℝ), v s) * gammaOne w h ∧
    gammaOne v (hardy k h) < ∞ := by sorry

end OMA.S_mo_375256
