import Mathlib

/-!
# Does every unit-area convex set in the plane contain a centrally symmetric hexagon of area 2/3?

Source: https://mathoverflow.net/questions/470946
Credit: @rynkatze (formalization written with Claude Code, model claude-opus-5-5)

The question (RavenclawPrefect). The Kovner-Besicovitch theorem says that every planar convex set
`S` contains a centrally symmetric subset of at least `2/3` of its area, sharp for triangles, where
the optimal subset is the hexagon whose vertices lie a third of the way along the sides. Can one
always take this subset to be a hexagon: does every convex set of unit area contain a centrally
symmetric hexagon of area `2/3`? (The question also asks for the true lower bound if not; that
part asks for a value and is not formalized. Every planar convex set contains a parallelogram of at
least half its area, so the bound is at least `1/2`.) The question has no answer.

Conventions.
* Convex sets are taken compact (convex bodies). For a set that is not closed the question changes
  for a trivial reason: for an open triangle the optimal hexagon touches the boundary and is not
  contained in the set. Taking the closure does not change the area of a convex set.
* A centrally symmetric hexagon with center `c` is `convexHull {c ± u, c ± v, c ± w}`; every
  centrally symmetric hexagon has this form. Degenerate choices (for instance `w = v - u`, giving
  a parallelogram) are allowed: a centrally symmetric parallelogram is read as a degenerate
  hexagon, matching the question, which compares hexagons with inscribed parallelograms.
* Area is Lebesgue measure `volume` on `EuclideanSpace ℝ (Fin 2)`.
-/

namespace OMA.S_mo_470946

open MeasureTheory

/-- The centrally symmetric hexagon with center `c` and vertices `c ± u`, `c ± v`, `c ± w`. -/
def symHexagon (c u v w : EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  convexHull ℝ {c + u, c + v, c + w, c - u, c - v, c - w}

/-- Every compact convex set of area `1` in the plane contains a centrally symmetric hexagon of
area at least `2/3`. -/
theorem main : ∀ K : Set (EuclideanSpace ℝ (Fin 2)), Convex ℝ K → IsCompact K → volume K = 1 →
    ∃ c u v w : EuclideanSpace ℝ (Fin 2), symHexagon c u v w ⊆ K ∧
      (2 / 3 : ENNReal) ≤ volume (symHexagon c u v w) := by
  sorry

end OMA.S_mo_470946
