import Mathlib

/-!
# Absolutely Continuous Invariant Measures for Piecewise Convex Maps

Source: https://mathoverflow.net/questions/114059 (Tom Kempton, 2012-11-21; CC BY-SA).
Credit: @Toolbloxindex

The question asks, “Is it known that such functions f preserve absolutely continuous invariant probability measures?” Here the maps are continuous self-maps of the real unit interval, strictly increasing on the closed left half with values zero at zero and one at the midpoint, symmetric about the midpoint, right differentiable at zero with derivative greater than one, and convex but not strictly convex on each closed half. Each such map is asserted to preserve some absolutely continuous probability measure.

Conventions: The domain and codomain are `unitInterval`, the real closed interval `[0,1]`. An ambient real function represents the map by restriction, with `Set.MapsTo` imposing the codomain condition. `StrictMonoOn`, `ContinuousOn`, and the reflection identity refer to the displayed closed intervals. `HasDerivWithinAt` at zero in `unitInterval` is the right derivative, with a real derivative value. `ConvexOn` and the negation of `StrictConvexOn` hold separately on `[0,1/2]` and `[1/2,1]`. The probability measure is on the Borel space of the subtype `unitInterval`. Absolute continuity is with respect to real Lebesgue measure pulled back along the subtype inclusion, and invariance uses Mathlib's `MeasurePreserving` for the self-map on that subtype.

Not stated here: Existence results for additional regularity hypotheses and comments about stability under perturbation.
-/

namespace OMA.S_mo_114059

open Set MeasureTheory

theorem main :
    ∀ (f : ℝ → ℝ) (hf : MapsTo f unitInterval unitInterval),
      ((StrictMonoOn f (Icc 0 (1 / 2)) ∧ f 0 = 0 ∧ f (1 / 2) = 1) →
        (∀ x ∈ unitInterval, f x = f (1 - x)) →
        (∃ d : ℝ, HasDerivWithinAt f d unitInterval 0 ∧ 1 < d) →
        (ConvexOn ℝ (Icc 0 (1 / 2)) f ∧ (¬ StrictConvexOn ℝ (Icc 0 (1 / 2)) f) ∧
          ConvexOn ℝ (Icc (1 / 2) 1) f ∧ (¬ StrictConvexOn ℝ (Icc (1 / 2) 1) f)) →
        ContinuousOn f unitInterval →
        (∃ μ : Measure unitInterval, IsProbabilityMeasure μ ∧
          (μ ≪ Measure.comap ((↑) : unitInterval → ℝ) volume) ∧
          MeasurePreserving (fun x : unitInterval => ⟨f x, hf x.property⟩) μ μ)) := by
  sorry

end OMA.S_mo_114059
