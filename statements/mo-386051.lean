import Mathlib

/-!
# A compass-and-straightedge bicentric 15-gon

This is the case of fifteen sides singled out in
[MathOverflow 386051](https://mathoverflow.net/questions/386051).
Constructible real numbers are in the smallest subfield of the reals closed
under square roots, starting from the rational unit. A constructible similarity
normalizes the circumcircle to the unit circle. The distinct vertices are in
counterclockwise boundary order, expressed by the supporting half-plane of
each consecutive edge. The closed disk of positive radius lies in the convex
hull. The center is at distance equal to the radius from each edge line,
giving tangency on the edge itself. A convex cyclic polygon is regular exactly
when all side lengths agree, so unequal side lengths express nonregularity.
-/

namespace OMA.S_mo_386051

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def Constructible (x : ℝ) : Prop :=
  ∀ K : Subfield ℝ, (∀ y ∈ K, Real.sqrt y ∈ K) → x ∈ K

def cross (x y : Plane) : ℝ := x 0 * y 1 - x 1 * y 0

theorem main :
    ∃ (p : Fin 15 → Plane) (c : Plane) (r : ℝ),
      Function.Injective p ∧
      (∀ i, ‖p i‖ = 1) ∧
      (∀ i j, 0 ≤ cross (p (i + 1) - p i) (p j - p i)) ∧
      (∀ i k, Constructible (p i k)) ∧ (∀ k, Constructible (c k)) ∧ Constructible r ∧
      0 < r ∧ Metric.closedBall c r ⊆ convexHull ℝ (Set.range p) ∧
      (∀ i, Metric.infDist c (affineSpan ℝ ({p i, p (i + 1)} : Set Plane) : Set Plane) = r) ∧
      ∃ i j, dist (p i) (p (i + 1)) ≠ dist (p j) (p (j + 1)) := by
  sorry

end OMA.S_mo_386051
