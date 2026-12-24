import Mathlib

/-!
# Excess compared to distance from a geodesic ray

James W. Ogaja, *Complete open Kahler manifolds with nonnegative bisectional
curvature and non-maximal volume growth*, inequality (2.2) in the proof of Lemma 1.5.
https://arxiv.org/abs/1903.04594

A unit-speed minimizing ray is an isometric map from the nonnegative reals.
The distance from its origin to x minus its Busemann limit at x is at most
twice the distance from x to the image of the ray.
-/

namespace OMA.S_arxiv_1903_04594

open Filter Set
open scoped NNReal Topology

theorem main : ∀ {M : Type} [MetricSpace M] (γ : ℝ≥0 → M) (_ : Isometry γ) (x : M),
    ∃ b : ℝ, Tendsto (fun t : ℝ≥0 => (t : ℝ) - dist x (γ t)) atTop (𝓝 b) ∧
      dist (γ 0) x - b ≤ 2 * Metric.infDist x (range γ) := by
  sorry

end OMA.S_arxiv_1903_04594
