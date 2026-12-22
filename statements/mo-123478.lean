import Mathlib

/-!
# The convex hull of a finite set is compact and closed

Source: https://mathoverflow.net/questions/123478
Credit: @vince-gonzalez

The post asks whether the f-vectors of regular, or Delaunay, triangulations have a complete
characterization, these being the lower faces of a simplicial polytope.

Formalized here is the fact that makes the polytope in that description a polytope: the convex hull
of a finite set of points is compact, and so closed. A regular triangulation is read off the lower
faces of the hull of finitely many lifted points, and compactness is what gives that hull a finite
face lattice to count in the first place.

NOT captured: f-vectors and h-vectors, faces and face numbers, the Euler-Poincaré formula, the
lower faces of a lift, simplicial polytopes, Delaunay triangulations, and the characterization the
post asks for.
-/

namespace OMA.S_mo_123478

theorem main : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset E),
    IsCompact (convexHull ℝ (s : Set E)) ∧ IsClosed (convexHull ℝ (s : Set E)) := by
  sorry

end OMA.S_mo_123478
