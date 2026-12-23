import Mathlib

/-!
# Estimates for solution to linear elliptic equations
Source: https://mathoverflow.net/questions/473972

The question asks whether the displayed sphere integral is always nonnegative for a
weak solution of a constant-coefficient uniformly elliptic divergence equation.
The answer is no. In dimension two there is a symmetric matrix with ellipticity
bounds 1 and 2 and a smooth solution for which the integral is strictly negative.
The classical divergence equation for this smooth function implies the weak equation.
The two dot products are written as coordinate sums, and the measure is the
surface measure obtained from Euclidean volume on the unit circle.
The post has no answer giving this counterexample.
-/

namespace OMA.S_mo_473972

open MeasureTheory
open scoped Matrix ContDiff

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Coordinate partial derivative on the Euclidean plane. -/
noncomputable def partialDeriv (u : Plane → ℝ) (i : Fin 2) (x : Plane) : ℝ :=
  deriv (fun t : ℝ => u (x + t • EuclideanSpace.single i 1)) 0

/-- The Euclidean gradient in coordinates. -/
noncomputable def grad (u : Plane → ℝ) (x : Plane) (i : Fin 2) : ℝ :=
  partialDeriv u i x

theorem main :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (u : Plane → ℝ),
      A.IsSymm ∧
      (∀ x : Plane, ‖x‖ ^ 2 ≤ ∑ i, (A *ᵥ (fun j => x j)) i * x i) ∧
      (∀ x : Plane, (∑ i, (A *ᵥ (fun j => x j)) i * x i) ≤ 2 * ‖x‖ ^ 2) ∧
      ContDiff ℝ ∞ u ∧
      (∀ x : Plane, (∑ i, partialDeriv (fun y => (A *ᵥ grad u y) i) i x) = 0) ∧
      (∫ x : Metric.sphere (0 : Plane) 1,
        (∑ i, (A *ᵥ grad u x.1) i * x.1 i) *
        (∑ i, (2 * grad u x.1 i - (A *ᵥ grad u x.1) i) * x.1 i)
          ∂(volume : Measure Plane).toSphere) < 0 := by
  sorry

end OMA.S_mo_473972
