import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-!
# The endpoint convolution estimate in a bilinear restriction argument

Source: https://mathoverflow.net/questions/500643 (InnocentFive)
Credit: @samuelkahessay

This is the middle comparison in the last displayed chain of estimates.
The parameters t and s each lie in the plane, with |(t,s)| ≤ 1 on the
support of the product. The kernel is nonnegative, so the extended
integral records divergence. Its value at zero is immaterial.
-/

namespace OMA.S_mo_500643

open MeasureTheory
open scoped ENNReal

abbrev Plane := EuclideanSpace ℝ (Fin 2)

noncomputable def potential (f : Plane → ℂ) (x : Plane) : ℝ≥0∞ :=
  ∫⁻ y : Plane, ENNReal.ofReal (‖f (x - y)‖ ^ 3 / ‖y‖ ^ 2)

theorem main :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ f : Plane → ℂ,
      Measurable f → eLpNorm f ∞ volume < ∞ →
      (∀ t s, f t ≠ 0 → f s ≠ 0 → ‖t‖ ^ 2 + ‖s‖ ^ 2 ≤ 1) →
      eLpNorm (fun x => ‖f x‖ ^ 3) 1 volume * essSup (potential f) volume ≤
        C * eLpNorm f 3 volume ^ 3 * eLpNorm (fun x => ‖f x‖ ^ 3) 3 volume := by
  sorry

end OMA.S_mo_500643
