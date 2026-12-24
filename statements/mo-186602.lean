import Mathlib

/-!
# Upper spherical Hausdorff densities under changes of coordinates

Source: https://mathoverflow.net/questions/186602

A positive and finite one-dimensional Hausdorff measure does not suffice for
invariance of the upper spherical density. An invertible linear map already
gives a counterexample in a Euclidean space.
-/

namespace OMA.S_mo_186602

open Set MeasureTheory
open scoped ENNReal

/-- The upper limit through positive radii of the normalized ball masses. -/
noncomputable def upperDensity {n : ℕ} (s : ℝ) (E : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ≥0∞ :=
  ⨅ (δ : ℝ) (_ : 0 < δ), ⨆ (r : ℝ) (_ : 0 < r) (_ : r < δ),
    μH[s] (E ∩ Metric.ball x r) / (ENNReal.ofReal (2 * r)) ^ s

theorem main :
    ∀ (n : ℕ) (s : ℝ) (E : Set (EuclideanSpace ℝ (Fin n)))
      (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
      0 < s → MeasurableSet E → 0 < μH[s] E → μH[s] E < ∞ →
      ContDiff ℝ 1 φ → (∀ x, Function.Bijective (fderiv ℝ φ x)) →
      ∀ᵐ x ∂(μH[s].restrict E), upperDensity s E x = upperDensity s (φ '' E) (φ x) := by
  sorry

end OMA.S_mo_186602
