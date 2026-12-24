import Mathlib

/-! # Smoothness of Radon transform
Source: https://mathoverflow.net/questions/421814

The delta integral is interpreted as the pushforward of the probability measure
with density f under x ↦ inner ℝ x w. Since the question allows every w,
including zero, no f can have the requested property: even existence of
Lebesgue densities for all these pushforwards is impossible. This obstruction
holds for every probability density, regardless of its smoothness (in particular
for Gaussian densities), so no smoothness condition or Sobolev bound can give
the requested conclusion as stated.
-/
namespace OMA.S_mo_421814
open MeasureTheory

theorem main : ∀ (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ), Measurable f →
    (∀ x, 0 ≤ f x) →
    IsProbabilityMeasure (volume.withDensity (fun x => ENNReal.ofReal (f x))) →
    ¬ ∃ g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ, ∀ w,
      Measure.map (fun x => inner ℝ x w) (volume.withDensity (fun x => ENNReal.ofReal (f x))) =
        volume.withDensity (fun b => ENNReal.ofReal (g w b)) := by sorry
end OMA.S_mo_421814
