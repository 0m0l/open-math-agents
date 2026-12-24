import Mathlib

/-!
# Edge-unfolding genus-0 polycubes along cube edges

Source: https://topp.openproblem.net/p64 (The Open Problems Project, Problem 64; see also
https://arxiv.org/abs/2407.01326)
Credit: @nlhoahiep

Question, as the source states it: "Is there any genus-zero orthogonal polyhedron P built by gluing
together cubes face-to-face that cannot be edge-unfolded, where all cube edges on the surface of P are
considered edges available for cutting?" The Left to Solve page asks the same: "Is there a genus-zero
polycube (cubes glued face to face, surface a sphere) that cannot be unfolded into one non-overlapping
planar piece when cuts may follow any cube edge on its surface?"

Conventions:
- Space is `EuclideanSpace ℝ (Fin 3)`. The unit cube at `p : Fin 3 → ℤ` is the closed box
  `∏ i, [p i, p i + 1]` (`cube p`). A polycube is a finite set `P` of such cubes, and the solid is the
  union `solid P`.
- Genus zero, with cubes glued face to face: the surface of the solid (its topological frontier) is
  homeomorphic to the unit sphere of `ℝ³`, as in arXiv 2407.01326 (a polycube is "homeomorphic to a
  sphere"). This excludes cubes touching only along an edge or at a vertex (the surface would not be
  a 2-manifold there), several components, and cavities or tunnels.
- Cells: a cell is a unit square `cell p i s` of the surface, the face of a cube `p ∈ P` normal to
  the axis `i`, on the side `s` (`false` = lower, `true` = upper), whose neighbouring cube across that
  face is not in `P` (`IsSurfaceCell`). Every flat face of the polyhedron is a union of cells.
- Cube edges on the surface: the unit lattice segments `seg a i` from `a` to `a + e_i`, for
  `a : Fin 3 → ℤ`. A cut set is any set `E` of them; cuts may follow every cube edge, including the
  edges between two coplanar cells inside one flat face of the polyhedron, as the source allows.
- An edge unfolding along `E` is a placement of every surface cell in the plane `ℝ²` by a map that
  preserves distances on that cell, such that:
  * two distinct cells sharing an uncut edge are placed so that they agree pointwise on that edge
    (they stay hinged there);
  * the cells form one piece: any two cells are joined by a chain of cells, consecutive ones sharing
    an uncut edge;
  * the piece does not overlap itself: the images of the relative interiors of distinct cells are
    disjoint (boundaries may touch).
  Cells meeting at a surface vertex where no edge is cut must close up around it; since the total
  angle there is not `2π` when the vertex is a corner of the polyhedron, the pointwise hinge condition
  forces cuts there, exactly as in a physical unfolding.

`main` states the positive answer to the question as asked: there is a genus-zero polycube with no
edge unfolding. (A proof that every genus-zero polycube has one disproves `main`.)
-/

namespace OMA.S_e_topp64_polycube_unfold

/-- The closed unit cube with lowest corner `p`. -/
def cube (p : Fin 3 → ℤ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | ∀ j, (p j : ℝ) ≤ x j ∧ x j ≤ (p j : ℝ) + 1}

/-- The solid of a polycube: the union of its cubes. -/
def solid (P : Finset (Fin 3 → ℤ)) : Set (EuclideanSpace ℝ (Fin 3)) :=
  ⋃ p ∈ P, cube p

/-- The face of the cube `p` normal to the axis `i`, on the lower (`false`) or upper (`true`) side. -/
def cell (p : Fin 3 → ℤ) (i : Fin 3) (s : Bool) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | x ∈ cube p ∧ x i = (p i : ℝ) + (if s then 1 else 0)}

/-- The relative interior of `cell p i s`. -/
def cellInterior (p : Fin 3 → ℤ) (i : Fin 3) (s : Bool) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | x i = (p i : ℝ) + (if s then 1 else 0) ∧ ∀ j, j ≠ i → (p j : ℝ) < x j ∧ x j < (p j : ℝ) + 1}

/-- The cube across the face `cell p i s`. -/
def neighbour (p : Fin 3 → ℤ) (i : Fin 3) (s : Bool) : Fin 3 → ℤ :=
  Function.update p i (if s then p i + 1 else p i - 1)

/-- `cell p i s` is a cell of the surface of `P`: its cube is in `P` and the cube across it is not. -/
def IsSurfaceCell (P : Finset (Fin 3 → ℤ)) (c : (Fin 3 → ℤ) × Fin 3 × Bool) : Prop :=
  c.1 ∈ P ∧ neighbour c.1 c.2.1 c.2.2 ∉ P

/-- The unit lattice segment from `a` to `a + e_i` (a cube edge). -/
def seg (a : Fin 3 → ℤ) (i : Fin 3) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | (a i : ℝ) ≤ x i ∧ x i ≤ (a i : ℝ) + 1 ∧ ∀ j, j ≠ i → x j = (a j : ℝ)}

/-- `P` is a genus-zero polycube: the surface of its solid is homeomorphic to the unit sphere. -/
def IsGenusZeroPolycube (P : Finset (Fin 3 → ℤ)) : Prop :=
  Nonempty (frontier (solid P) ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)

/-- `P` has an edge unfolding: a set `E` of cube edges to cut and a placement `g` of every surface
cell in the plane, isometric on the cell, hinged along uncut shared edges, forming one piece, with
pairwise disjoint images of cell interiors. -/
def HasEdgeUnfolding (P : Finset (Fin 3 → ℤ)) : Prop :=
  ∃ (E : Set ((Fin 3 → ℤ) × Fin 3))
    (g : (Fin 3 → ℤ) × Fin 3 × Bool → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)),
    (∀ c, IsSurfaceCell P c → ∀ x ∈ cell c.1 c.2.1 c.2.2, ∀ y ∈ cell c.1 c.2.1 c.2.2,
      dist (g c x) (g c y) = dist x y) ∧
    (∀ c d, IsSurfaceCell P c → IsSurfaceCell P d → c ≠ d → ∀ e, e ∉ E →
      seg e.1 e.2 ⊆ cell c.1 c.2.1 c.2.2 → seg e.1 e.2 ⊆ cell d.1 d.2.1 d.2.2 →
      ∀ x ∈ seg e.1 e.2, g c x = g d x) ∧
    (∀ c d, IsSurfaceCell P c → IsSurfaceCell P d →
      Relation.ReflTransGen
        (fun c' d' => IsSurfaceCell P c' ∧ IsSurfaceCell P d' ∧ ∃ e, e ∉ E ∧
          seg e.1 e.2 ⊆ cell c'.1 c'.2.1 c'.2.2 ∧ seg e.1 e.2 ⊆ cell d'.1 d'.2.1 d'.2.2) c d) ∧
    (∀ c d, IsSurfaceCell P c → IsSurfaceCell P d → c ≠ d →
      Disjoint (g c '' cellInterior c.1 c.2.1 c.2.2) (g d '' cellInterior d.1 d.2.1 d.2.2))

/-- Some genus-zero polycube cannot be edge-unfolded. -/
theorem main : ∃ P : Finset (Fin 3 → ℤ), IsGenusZeroPolycube P ∧ ¬ HasEdgeUnfolding P := by
  sorry

end OMA.S_e_topp64_polycube_unfold
