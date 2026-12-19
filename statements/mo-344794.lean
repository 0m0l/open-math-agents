import Mathlib
/-! # Ultrametric approximation to Rademacher
Source: https://mathoverflow.net/questions/344794
A uniform locally constant approximation theorem: at every positive scale,
a Lipschitz map from an ultrametric space admits a locally constant approximation
with the same Lipschitz constant and uniform error bounded by the constant times the scale.
-/
namespace OMA.S_mo_344794
 theorem main : ∀ (X Y : Type*) [MetricSpace X] [MetricSpace Y],
    (∀ x y z : X, dist x z ≤ max (dist x y) (dist y z)) →
    ∀ (L : NNReal) (f : X → Y), LipschitzWith L f →
    ∀ r : ℝ, 0 < r → ∃ g : X → Y, LipschitzWith L g ∧
      (∀ x y, dist x y < r → g x = g y) ∧
      (∀ x, dist (g x) (f x) ≤ (L : ℝ) * r) := by sorry
end OMA.S_mo_344794
