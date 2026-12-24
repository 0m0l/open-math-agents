import Mathlib

/-!
# Largest-area convex 14-gon of unit diameter

Source: https://mathweb.ucsd.edu/~ronspubs/75_02_hexagon.pdf
Credit: @nlhoahiep

Problem, as stated: "Determine the maximum area of a convex 14-gon of diameter 1 (the diameter of a
polygon is the largest distance between two of its vertices), and exhibit a polygon attaining it.
For n = 6, 8, 10, 12 the maximum is attained by a polygon whose diameter graph (vertices of the
polygon, edges joining pairs at distance 1) is a cycle on n−1 vertices with one pendant edge. A
natural conjecture is that the same holds for n = 14; a proof or a disproof of this structure,
with the exact maximum area, settles the question."

Conventions:
* No value for the maximum area is conjectured, and a statement cannot carry an answer
  placeholder, so `main` states the structural conjecture the problem singles out: some convex
  14-gon of diameter 1 of maximum area has, as diameter graph, a cycle on 13 vertices with one
  pendant edge.
* A convex 14-gon is a map `v : Fin 14 → ℝ²` listing its vertices counterclockwise, every other
  vertex lying strictly to the left of each edge line `v i v (i+1)` (indices mod 14); so all
  interior angles are less than `π`. Its area is given by the shoelace formula.
* The diameter is `max_{i,j} ‖v i − v j‖` (Euclidean), here required to equal `1`.
* The model graph `cyclePlusPendant` on `Fin 14` is the cycle `0 – 1 – ⋯ – 12 – 0` plus the edge
  `13 – 0`; the diameter graph must be isomorphic to it.

`main` states the conjecture. Its negation disproves it.
-/

namespace OMA.S_community_largest_area_convex_even_gons_of_fixed_diameter

/-- The Euclidean plane. -/
abbrev Pt := EuclideanSpace ℝ (Fin 2)

/-- Twice the signed area of the triangle `a b c` (positive when counterclockwise). -/
def orient (a b c : Pt) : ℝ :=
  (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

/-- `v` lists the vertices of a convex 14-gon in counterclockwise order. -/
def IsConvexPolygon (v : Fin 14 → Pt) : Prop :=
  ∀ i k : Fin 14, k ≠ i → k ≠ i + 1 → 0 < orient (v i) (v (i + 1)) (v k)

/-- The area of the polygon (shoelace formula). -/
noncomputable def area (v : Fin 14 → Pt) : ℝ :=
  (∑ i : Fin 14, ((v i) 0 * (v (i + 1)) 1 - (v (i + 1)) 0 * (v i) 1)) / 2

/-- The polygon has diameter `1`: all vertex distances are at most `1`, and `1` is attained. -/
def HasUnitDiameter (v : Fin 14 → Pt) : Prop :=
  (∀ i j, dist (v i) (v j) ≤ 1) ∧ ∃ i j, dist (v i) (v j) = 1

/-- The convex 14-gons of diameter `1`. -/
def Admissible (v : Fin 14 → Pt) : Prop :=
  IsConvexPolygon v ∧ HasUnitDiameter v

/-- The diameter graph: vertices joined when at distance `1`. -/
def diameterGraph (v : Fin 14 → Pt) : SimpleGraph (Fin 14) :=
  SimpleGraph.fromRel fun i j => dist (v i) (v j) = 1

/-- The cycle on `0, …, 12` with the pendant edge `13 – 0`. -/
def cyclePlusPendant : SimpleGraph (Fin 14) :=
  SimpleGraph.fromRel fun a b =>
    (a.val < 13 ∧ b.val < 13 ∧ b.val = (a.val + 1) % 13) ∨ (a.val = 13 ∧ b.val = 0)

/-- Some maximum-area convex 14-gon of diameter `1` has diameter graph a 13-cycle with a pendant
edge. -/
theorem main : ∃ v : Fin 14 → Pt, Admissible v ∧ (∀ w, Admissible w → area w ≤ area v) ∧
    Nonempty (diameterGraph v ≃g cyclePlusPendant) := by
  sorry

end OMA.S_community_largest_area_convex_even_gons_of_fixed_diameter
