import Mathlib

/-!
# Geometry of level sets of a convex function
Source: https://mathoverflow.net/questions/277532

Both questions in the edited post have an affirmative answer. Every attained level of the
semiconvex function has Hausdorff dimension one less than the ambient dimension, and its
Hausdorff measure in that dimension is locally finite in the open domain.

The ambient dimension is written as n + 1, so n is the codimension-one dimension.
The convexity hypothesis is exactly that of the post. At x, subtracting the tangent affine
function of the quadratic from the convex function leaves, up to a constant,
z ↦ f z + λ * ‖z - x‖ ^ 2. Saying that this tangent slope does not support the convex
function at x is equivalent to finding a point y where this centered function is strictly
smaller than at x. A level is restricted to the open domain. The Hausdorff dimension claim
uses the attained levels, and the neighborhood measure bound holds everywhere in the domain.

The post gives the convex case and has a comment about semiconvex gradient flows.
The proof uses local Lipschitz graphs obtained from monotonicity along a direction.
-/

namespace OMA.S_mo_277532

open Set MeasureTheory

theorem main :
    ∀ (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))
      (f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (a : ℝ),
      IsOpen Ω →
      ConvexOn ℝ Ω (fun x => f x + a * ‖x‖ ^ 2) →
      (∀ x ∈ Ω, ∃ y ∈ Ω, f y + a * ‖y - x‖ ^ 2 < f x) →
      ∀ c : ℝ, let L := {x ∈ Ω | f x = c}
        (L.Nonempty → dimH L = n) ∧
          (∀ x ∈ Ω, ∃ r > 0, μH[(n : ℝ)] (L ∩ Metric.ball x r) < ⊤) := by
  sorry

end OMA.S_mo_277532
