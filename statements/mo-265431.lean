import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Probability.ProductMeasure

/-!
# A disk limit for random intersections with centroid rotations

Source https://mathoverflow.net/questions/265431
Credit @deepqntm

This states the proposed convex-case answer. The starting region is a
compact convex body in the complex plane with nonempty interior. At
each step an independent uniform angle in $[0,2\pi)$ is drawn. The new
body is the intersection with its rotated copy, using the area centroid
of the current body as the center. The recursion stops at the empty set
if the area ceases to be positive and finite.

The limiting region is represented by the intersection of the decreasing
sequence of compact regions. For nonempty nested compact regions this
agrees with their Hausdorff limit. The question is whether this limit is
almost surely a closed disk of positive radius.
-/

namespace OMA.S_mo_265431

open MeasureTheory
open scoped ENNReal

noncomputable def angleLaw : Measure ℝ :=
  ENNReal.ofReal ((2 * Real.pi)⁻¹) • volume.restrict (Set.Ico 0 (2 * Real.pi))

instance : IsProbabilityMeasure angleLaw := by
  constructor
  rw [angleLaw, Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Ico, sub_zero,
    smul_eq_mul, ← ENNReal.ofReal_mul (by positivity)]
  have h : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  rw [inv_mul_cancel₀ h, ENNReal.ofReal_one]

noncomputable def angleStream : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ => angleLaw)

noncomputable def centroid (R : Set ℂ) : ℂ :=
  ((volume R).toReal)⁻¹ • (∫ z in R, z ∂volume)

noncomputable def rotateAbout (c : ℂ) (θ : ℝ) (z : ℂ) : ℂ :=
  c + Complex.exp ((θ : ℂ) * Complex.I) * (z - c)

noncomputable def region (R : Set ℂ) (θ : ℕ → ℝ) : ℕ → Set ℂ
  | 0 => R
  | n + 1 =>
    let S := region R θ n
    if 0 < volume S ∧ volume S < ∞ then
      S ∩ rotateAbout (centroid S) (θ n) '' S
    else ∅

theorem main :
    ∀ R : Set ℂ, IsCompact R → Convex ℝ R → (interior R).Nonempty →
      ∀ᵐ θ ∂angleStream, ∃ (c : ℂ) (r : ℝ), 0 < r ∧
        (⋂ n : ℕ, region R θ n) = Metric.closedBall c r := by
  sorry

end OMA.S_mo_265431

