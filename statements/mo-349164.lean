import Mathlib

/-!
Source: https://mathoverflow.net/questions/349164
Credit: @kent234535

In a CAT(0) tangent cone, the metric projection onto a Euclidean plane
through the vertex increases the cone inner product with each point of
that plane. The tangent cone enters through the usual polar formula for
its metric. The conclusion applies to any minimizing point.
-/

namespace OMA.S_mo_349164

/-- The polarization of the squared cone distance at the vertex. -/
noncomputable def coneInner {X : Type*} [MetricSpace X] (o x y : X) : ℝ :=
  (dist x o ^ 2 + dist y o ^ 2 - dist x y ^ 2) / 2

/-- Polar representatives of the Euclidean metric cone over its space of
directions. The angle in the cosine law is truncated at π. -/
structure ConeCoordinates (D X : Type*) [MetricSpace D] [MetricSpace X] (o : X) where
  point : D → ℝ → X
  radius : ∀ (a : D) (r : ℝ), 0 ≤ r → dist (point a r) o = r
  covers : ∀ x : X, ∃ a : D, point a (dist x o) = x
  cosineLaw : ∀ (a b : D) (r s : ℝ), 0 ≤ r → 0 ≤ s →
    dist (point a r) (point b s) ^ 2 =
      r ^ 2 + s ^ 2 - 2 * r * s * Real.cos (min Real.pi (dist a b))

/-- The geodesic squared-distance comparison for a CAT(0) space. -/
def IsCATZero (X : Type*) [MetricSpace X] : Prop :=
  ∀ (a b : X) (t : ℝ), 0 ≤ t → t ≤ 1 →
    ∃ m : X, dist a m = t * dist a b ∧ dist m b = (1 - t) * dist a b ∧
      ∀ v : X, dist v m ^ 2 ≤
        (1 - t) * dist v a ^ 2 + t * dist v b ^ 2 - t * (1 - t) * dist a b ^ 2

/-- Write the flat through the vertex as an isometric copy of the Euclidean plane. -/
theorem main :
    ∀ (D X : Type*) [MetricSpace D] [MetricSpace X] (o : X),
      ConeCoordinates D X o → IsCATZero X →
      ∀ e : EuclideanSpace ℝ (Fin 2) → X, Isometry e → e 0 = o →
      ∀ (v : X) (p : EuclideanSpace ℝ (Fin 2)),
        (∀ q : EuclideanSpace ℝ (Fin 2), dist v (e p) ≤ dist v (e q)) →
        ∀ h : EuclideanSpace ℝ (Fin 2), coneInner o (e h) v ≤ coneInner o (e h) (e p) := by
  sorry

end OMA.S_mo_349164
