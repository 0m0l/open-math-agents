import Mathlib

namespace OMA.S_mo_159473

abbrev EuclideanCoordinates (m : ℕ) := Fin m → ℝ

abbrev Complex (m : ℕ) := Geometry.SimplicialComplex ℝ (EuclideanCoordinates m)

def IsSubdivision {m : ℕ} (L K : Complex m) : Prop :=
  L.faces.Finite ∧ L.space = K.space ∧
    ∀ t ∈ L.faces, ∃ s ∈ K.faces,
      convexHull ℝ (t : Set (EuclideanCoordinates m)) ⊆
        convexHull ℝ (s : Set (EuclideanCoordinates m))

def SimpliciallyIsomorphic {m p : ℕ} (K : Complex m) (L : Complex p) : Prop :=
  ∃ f : K.vertices ≃ L.vertices, ∀ s : Finset K.vertices,
    s.map (Function.Embedding.subtype _) ∈ K.faces ↔
      s.map (f.toEmbedding.trans (Function.Embedding.subtype _)) ∈ L.faces

def PLHomeomorphic {m p : ℕ}
    (A : Set (EuclideanCoordinates m)) (B : Set (EuclideanCoordinates p)) : Prop :=
  ∃ (K : Complex m) (L : Complex p),
    K.faces.Finite ∧ L.faces.Finite ∧ K.space = A ∧ L.space = B ∧
      SimpliciallyIsomorphic K L

def simplexBoundary (k : ℕ) : Set (EuclideanCoordinates k) :=
  {x ∈ stdSimplex ℝ (Fin k) | ∃ j, x j = 0}

def linkSpace {m : ℕ} (K : Complex m) (s : Finset (EuclideanCoordinates m)) :
    Set (EuclideanCoordinates m) := by
  classical
  exact ⋃ t ∈ {t ∈ K.faces | Disjoint s t ∧ s ∪ t ∈ K.faces},
    convexHull ℝ (t : Set (EuclideanCoordinates m))

def HasBallLink {m : ℕ} (n : ℕ) (K : Complex m) (s : Finset (EuclideanCoordinates m)) : Prop :=
  s.card ≤ n ∧ PLHomeomorphic (linkSpace K s) (stdSimplex ℝ (Fin (n + 1 - s.card)))

def IsPLManifold {m : ℕ} (n : ℕ) (K : Complex m) : Prop :=
  K.faces.Finite ∧ ∀ s ∈ K.faces,
    (∃ t ∈ K.faces, s ⊆ t ∧ t.card = n + 1) ∧
      (HasBallLink n K s ∨ PLHomeomorphic (linkSpace K s) (simplexBoundary (n + 2 - s.card)))

def manifoldBoundary {m : ℕ} (n : ℕ) (K : Complex m) : Set (EuclideanCoordinates m) :=
  ⋃ s ∈ {s ∈ K.faces | HasBallLink n K s}, convexHull ℝ (s : Set (EuclideanCoordinates m))

/-- For subcomplexes of a common triangulation, the infimum realizes their intersection. -/
def MeetsNicely {m : ℕ} (n : ℕ) (P Q : Complex m) : Prop :=
  IsPLManifold n P ∧ IsPLManifold n Q ∧
    (P ⊓ Q).space ⊆ manifoldBoundary n P ∩ manifoldBoundary n Q ∧
    (if n = 0 then (P ⊓ Q).space = ∅ else IsPLManifold (n - 1) (P ⊓ Q))

/--
Tom Goodwillie, *A question about something like shelling in a PL manifold*.
https://mathoverflow.net/questions/159473

Every triangulation of a compact PL manifold admits an ordered finite cover
by compact codimension-zero PL submanifolds. Each piece lies in a simplex of
the given triangulation and meets the union of its predecessors in a
codimension-zero PL submanifold of both manifold boundaries.

The phrase *triangulation of a compact PL manifold* is read as a finite
compatible triangulation, realized geometrically in a finite-dimensional
real coordinate space. A PL manifold may have boundary and may be
disconnected. Its face links are standard PL balls or spheres, including
the empty sphere as the link of a maximal simplex. PL type is expressed
by simplicially isomorphic finite triangulations of the two polyhedra.

As in the note about a finer triangulation, the pieces are represented by
subcomplexes of a common finite subdivision. A codimension-zero PL
submanifold uses the induced PL structure and the ambient dimension.
Containment in clause (3) is checked against the original triangulation.
The boundary in the opening definition and clause (2) is the intrinsic
manifold boundary, realized by the faces with ball links. The empty
manifold is allowed, so the first piece can meet the empty preceding union.
In dimension zero the boundaries are empty.

Goodwillie calls his follow-up question equivalent. Its accepted answer cites
Bruggesser and Mani for shellable subdivisions of PL cells and spheres.
https://mathoverflow.net/a/195754

Not stated here: the edit discusses a possible induction and asks for
references in addition to the decomposition claim.

Controls: enumerated the facet orders of a three-edge path, a four-edge
cycle, a four-triangle fan disk and a tetrahedron boundary. Compared
each prefix intersection with both boundary subcomplexes and checked
its links. The respective passing counts were 6 of 6, 24 of 24, 16 of 24
and 24 of 24. The fan test rejected a vertex-only attachment of two
triangles. Also checked a bisected interval against its original edge,
and checked that a two-point manifold and the empty manifold pass.
-/
theorem main : ∀ (m n : ℕ) (K : Complex m), IsPLManifold n K →
    ∃ (L : Complex m) (k : ℕ) (pieces : Fin k → Complex m),
      IsSubdivision L K ∧
      (∀ i, pieces i ≤ L) ∧
      (⋃ i, (pieces i).space) = K.space ∧
      (∀ i, ∃ P ≤ L,
        P.space = (⋃ j : {j : Fin k // j < i}, (pieces j.val).space) ∧
          MeetsNicely n P (pieces i)) ∧
      ∀ i, ∃ s ∈ K.faces,
        (pieces i).space ⊆ convexHull ℝ (s : Set (EuclideanCoordinates m)) := by
  sorry

end OMA.S_mo_159473
