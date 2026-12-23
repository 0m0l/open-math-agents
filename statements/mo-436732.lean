import Mathlib

namespace OMA.S_mo_436732

open Set MeasureTheory

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def kleinDisk : Set Plane := {x | ‖x‖ < 1}

noncomputable def hyperbolicDistance (x y : Plane) : ℝ :=
  Real.arcosh ((1 - inner ℝ x y) /
    (Real.sqrt (1 - ‖x‖ ^ 2) * Real.sqrt (1 - ‖y‖ ^ 2)))

noncomputable def hyperbolicArea (s : Set Plane) : ℝ :=
  ∫ x in s, ((1 - ‖x‖ ^ 2) * Real.sqrt (1 - ‖x‖ ^ 2))⁻¹ ∂volume

def IsSimplePolygon {n : ℕ} (p : Polygon Plane n) : Prop :=
  3 ≤ n ∧ (∀ i, p i ∈ kleinDisk) ∧ Function.Injective p.vertices ∧
    ∀ i j : Fin n, i ≠ j →
      p.edgeSet ℝ i ∩ p.edgeSet ℝ j =
        ({p i, p (finRotate n i)} : Set Plane) ∩ {p j, p (finRotate n j)}

noncomputable def polygonRegion {n : ℕ} (p : Polygon Plane n) : Set Plane :=
  p.boundary ℝ ∪ {x | x ∉ p.boundary ℝ ∧
    Bornology.IsBounded (connectedComponentIn (p.boundary ℝ)ᶜ x)}

abbrev Triangle := Affine.Triangle ℝ Plane

def IsDissection {n : ℕ} (s : Set Plane) (pieces : Fin n → Triangle) : Prop :=
  (∀ i j, (pieces i).points j ∈ kleinDisk) ∧
    s = (⋃ i, (pieces i).closedInterior) ∧
    Pairwise (fun i j => Disjoint (pieces i).interior (pieces j).interior)

def TrianglesCongruent (t u : Triangle) : Prop :=
  ∃ σ : Equiv.Perm (Fin 3), ∀ i j,
    hyperbolicDistance (t.points i) (t.points j) =
      hyperbolicDistance (u.points (σ i)) (u.points (σ j))

def Equidecomposable (s t : Set Plane) : Prop :=
  ∃ (n : ℕ) (piecesS piecesT : Fin n → Triangle),
    IsDissection s piecesS ∧ IsDissection t piecesT ∧
      ∀ i, TrianglesCongruent (piecesS i) (piecesT i)

/--
Taras Banakh, https://mathoverflow.net/questions/436732
Credit: @evnsnclr

Two simple polygons in the hyperbolic plane have equal area if and only if
they admit finite dissections whose corresponding triangles are congruent.

The sentence asking for the hyperbolic analogue is interpreted in the curvature
−1 Klein disk. Its geodesic segments are Euclidean chords. Area is the integral
of the hyperbolic density (1 − ‖x‖²) raised to the power −3/2 against planar
Lebesgue measure. The fixed curvature sets the common unit of area.

From the opening sentence, simple polygons are finite cycles of distinct
vertices in the open disk whose edges meet only at common endpoints. Each
polygon is the union of its boundary and the bounded component of the
boundary's complement in the ambient Euclidean plane. The opening sentence
also specifies congruent triangular pieces. Each dissection is a finite exact
union of closed nondegenerate triangles with disjoint interiors. The cuts may
introduce new vertices. Matching side lengths up to a vertex permutation
express hyperbolic congruence by side-side-side, allowing reflections.

Not stated here: the request for a dissection method asks for a proof of the
equivalence. The comments ask how far the theory extends under weaker Tarski
axioms, a question of scope without a single specified claim.

Numerical controls used midpoint quadrature in Klein coordinates and compared
the integrated areas with angle defects computed from the hyperbolic side
lengths. The triangle with vertices (0,0), (0.3,0), (0,0.4) and its reflection
had matching side lengths and area about 0.064068. Extending the first leg to
0.5 gave area about 0.111732. Joining the original triangle to a reflected copy
across either leg gave two larger triangles with area about 0.128135 by angle
defect. Their two-piece dissections had matching side lengths, and the largest
side lengths of the whole triangles were about 0.847298 and 0.619039. The two
diagonal dissections of the square with corners (±0.3,±0.3) had matching piece
lengths and area about 0.396252.
For the concave L-shaped hexagon with vertices (0,0), (0.6,0), (0.6,0.2),
(0.2,0.2), (0.2,0.6), (0,0.6), integrating over two rectangles and summing over
four triangles from the origin both gave area about 0.265716.
-/
theorem main :
    ∀ {m n : ℕ} (p : Polygon Plane m) (q : Polygon Plane n),
      IsSimplePolygon p → IsSimplePolygon q →
        (hyperbolicArea (polygonRegion p) = hyperbolicArea (polygonRegion q) ↔
          Equidecomposable (polygonRegion p) (polygonRegion q)) := by
  sorry

end OMA.S_mo_436732

