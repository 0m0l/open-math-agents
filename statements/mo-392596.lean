import Mathlib

/-!
# Equal-diameter triangular partitions of convex polygons

The first note asks whether a convex polygon can fail to admit an equal-diameter
triangular partition. We state that every convex polygon has such a partition.
[MathOverflow question 392596](https://mathoverflow.net/questions/392596)

A convex polygon is the convex hull of finitely many points in the Euclidean
plane with nonempty interior. Redundant generating points give the same polygon.
Each part is the closed convex hull of three affinely independent vertices.
The triangles cover the polygon and have pairwise disjoint interiors. Their
boundaries may meet along partial edges or at vertices. All parts have a common
positive Euclidean diameter.
-/

namespace OMA.S_mo_392596

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def triangle (vertices : Fin 3 → Plane) : Set Plane := convexHull ℝ (Set.range vertices)

theorem main : ∀ corners : Finset Plane,
    (interior (convexHull ℝ (corners : Set Plane))).Nonempty →
    ∃ (count : ℕ) (vertices : Fin count → Fin 3 → Plane) (diameter : ℝ),
      0 < count ∧ 0 < diameter ∧
      (∀ i, AffineIndependent ℝ (vertices i) ∧ Metric.diam (triangle (vertices i)) = diameter) ∧
      (⋃ i, triangle (vertices i)) = convexHull ℝ (corners : Set Plane) ∧
      Pairwise (fun i j => Disjoint (interior (triangle (vertices i)))
        (interior (triangle (vertices j)))) := by
  sorry

end OMA.S_mo_392596
