import Mathlib

/-!
# Rational viewing points in a polygon

Sinai Robins asks whether a convex polygon with a rational viewing point must have infinitely
many, and whether constructing the vertices from a vanishing sum of real multiples of roots of
unity guarantees a viewer other than the origin.
https://mathoverflow.net/questions/114079

Both answers are negative. One strictly convex octagon has the origin as its unique viewer
and has vertices given by a vanishing sum of positive multiples of the eight eighth roots of
unity. The polygon is the closed convex hull in the complex plane, and the strictly positive
determinants identify the sides in counterclockwise order. The viewing condition is the
ordinary unoriented angle between adjacent vertex rays, including angles of zero or pi on
the boundary. At a vertex, the rays to that vertex are undefined. The uniqueness conclusion
also works if only defined angles are tested, since Mathlib assigns pi/2 when a ray is zero.

The construction develops fedja's countability argument in the question's comments.
An independent Lean proof for the interior-point version of Problem 1 appears in
https://github.com/lefttosolve2/open-math-agents/pull/136695.
-/

namespace OMA.S_mo_114079

/-- A strict supporting-line test for the sides of a counterclockwise octagon. -/
def StrictPolygon (v : Fin 8 → ℂ) : Prop :=
  Function.Injective v ∧
    ∀ i j : Fin 8, j ≠ i → j ≠ i + 1 →
      0 < ((star (v (i + 1) - v i)) * (v j - v i)).im

/-- Every consecutive pair of vertex displacements makes a rational multiple of pi. -/
def RationalAngles (v : Fin 8 → ℂ) (p : ℂ) : Prop :=
  ∀ i : Fin 8, ∃ q : ℚ,
    InnerProductGeometry.angle (v i - p) (v (i + 1) - p) = (q : ℝ) * Real.pi

def RationalViewing (v : Fin 8 → ℂ) (p : ℂ) : Prop :=
  p ∈ convexHull ℝ (Set.range v) ∧ p ∉ Set.range v ∧ RationalAngles v p

theorem main :
    ∃ (v : Fin 8 → ℂ) (r : Fin 8 → ℝ),
      StrictPolygon v ∧
      (∀ i, 0 < r i ∧
        v i = (r i : ℂ) * Complex.exp (((i.val : ℝ) * Real.pi / 4 : ℝ) * Complex.I)) ∧
      (∑ i, v i) = 0 ∧
      RationalViewing v 0 ∧
      (∀ p, RationalAngles v p → p = 0) := by
  sorry

end OMA.S_mo_114079
