import Mathlib

/-!
# Jacobi fields on non-geodesic curves

Source: https://mathoverflow.net/questions/360093/jacobi-fields-on-non-geodesic-curves

The question asks how a variation along a solution to the Jacobi equation affects
geodesic curvature. Anton Petrunin's comment asserts equality of geodesic curvatures
in dimension two. We formalize the pointwise equality claim for the Euclidean
plane, where the curvature tensor vanishes and the Jacobi equation is J'' = 0.

For a smooth, regular, nongeodesic base curve and a smooth Jacobi field,
the claim is that all sufficiently nearby regular curves in the exponential
variation have the same geodesic curvature as the base curve at corresponding
parameter values. We use squared Euclidean geodesic curvature, so a failure of
equality rules out equality of either signed curvature or curvature magnitude.
-/

namespace OMA.S_mo_360093

/-- The exponential variation in the Euclidean plane. -/
noncomputable def variation (γ J : ℝ → ℝ × ℝ) (s : ℝ) (t : ℝ) : ℝ × ℝ :=
  γ t + s • J t

/-- A regular curve has nonzero velocity at every parameter value. -/
def Regular (γ : ℝ → ℝ × ℝ) : Prop :=
  ∀ t, deriv γ t ≠ 0

/-- Squared Euclidean geodesic curvature, defined for regular smooth curves. -/
noncomputable def curvatureSq (γ : ℝ → ℝ × ℝ) (t : ℝ) : ℝ :=
  let v := deriv γ t
  let a := deriv (deriv γ) t
  (v.1 * a.2 - v.2 * a.1) ^ 2 / (v.1 ^ 2 + v.2 ^ 2) ^ 3

theorem main :
    ∀ (γ J : ℝ → ℝ × ℝ),
      ContDiff ℝ ⊤ γ → ContDiff ℝ ⊤ J →
      Regular γ → (∃ t, deriv (deriv γ) t ≠ 0) →
      (∀ t, deriv (deriv J) t = 0) →
      ∃ ε : ℝ, 0 < ε ∧
        ∀ s : ℝ, |s| < ε → Regular (variation γ J s) →
          ∀ t : ℝ, curvatureSq (variation γ J s) t = curvatureSq γ t := by
  sorry

end OMA.S_mo_360093
