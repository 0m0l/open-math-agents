import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Euclidean realisation of a polyhedral complex

Title: Euclidean realisation of a polyhedral complex
Author: aglearner
Source: https://mathoverflow.net/questions/143187
Asked: 2013-09-25

A Euclidean polyhedral manifold is a manifold glued from a finite number of Euclidean polyhedra
by identifying isometrically their codimension-1 faces, assuming that no two faces of one
polyhedron are glued together and that any two polyhedra share at most one face. A topological
polyhedral manifold is defined in the same way except that codimension-1 faces are identified
only by a smooth diffeomorphism (not necessarily an isometry), still requiring the glued space
to be a manifold.

Given a topological polyhedral 3-manifold, is it always possible to choose a Euclidean structure
on each of its 3-dimensional cells (making them Euclidean polyhedra) so that the manifold becomes
a Euclidean polyhedral manifold?

Following the standard definition of compact Euclidean polyhedra in `R^3` and the author's
clarification comment on convex polyhedra in `R^3`, a 3-dimensional Euclidean polyhedron is a
compact convex polyhedron in `R^3` (the convex hull of a finite set of points) with nonempty
interior, and its codimension-1 faces are its 2-dimensional exposed faces (facets).
-/

namespace OMA.S_mo_143187

/-- Standard 3-dimensional Euclidean space `R^3`. -/
abbrev Euclid3 : Type :=
  EuclideanSpace ℝ (Fin 3)

/-- A 3-dimensional compact convex Euclidean polyhedron in `R^3`: the convex hull of a finite set
of points in `R^3` with nonempty interior. -/
def IsEuclideanPolyhedron3 (P : Set Euclid3) : Prop :=
  (∃ V : Finset Euclid3, P = convexHull ℝ (V : Set Euclid3)) ∧ (interior P).Nonempty

/-- A codimension-1 face (facet) of a 3-dimensional Euclidean polyhedron `P` in `R^3`: the
intersection of `P` with a supporting hyperplane having 2-dimensional affine span. -/
def IsFacet (P F : Set Euclid3) : Prop :=
  F ⊆ P ∧
    (∃ (φ : Euclid3 →L[ℝ] ℝ) (c : ℝ),
      φ ≠ 0 ∧ (∀ x ∈ P, φ x ≤ c) ∧ F = {x ∈ P | φ x = c}) ∧
    Module.finrank ℝ (affineSpan ℝ F).direction = 2

/-- Two maps `f` and `g` form a mutually inverse smooth (`C^infty`) diffeomorphism between subsets
`S` and `T` of `R^3` if they extend smoothly to open neighborhoods of `S` and `T` and are mutual
inverses between `S` and `T`. -/
def IsSmoothDiffeoBetween (S T : Set Euclid3) (f g : Euclid3 → Euclid3) : Prop :=
  ∃ U V : Set Euclid3,
    IsOpen U ∧ S ⊆ U ∧ IsOpen V ∧ T ⊆ V ∧
    ContDiffOn ℝ (⊤ : ℕ∞) f U ∧ ContDiffOn ℝ (⊤ : ℕ∞) g V ∧
    Set.MapsTo f S T ∧ Set.MapsTo g T S ∧
    (∀ x ∈ S, g (f x) = x) ∧ ∀ y ∈ T, f (g y) = y

/-- Two maps `f` and `g` form a mutually inverse Euclidean isometry between subsets `S` and `T`
of `R^3`. -/
def IsIsometricBetween (S T : Set Euclid3) (f g : Euclid3 → Euclid3) : Prop :=
  Set.MapsTo f S T ∧ Set.MapsTo g T S ∧
    (∀ x ∈ S, g (f x) = x) ∧ (∀ y ∈ T, f (g y) = y) ∧
    ∀ x ∈ S, ∀ y ∈ S, dist (f x) (f y) = dist x y

/-- A finite collection of 3-dimensional Euclidean polyhedra with involutive pairings and
identifications of their codimension-1 faces such that no two faces of one polyhedron are glued
together and any two polyhedra share at most one face. -/
structure PolyhedralGluing3 where
  ι : Type
  instFintype : Fintype ι
  nonempty : Nonempty ι
  cell : ι → Set Euclid3
  isPoly : ∀ i, IsEuclideanPolyhedron3 (cell i)
  FacetIdx : ι → Type
  facetFintype : ∀ i, Fintype (FacetIdx i)
  facet : ∀ i, FacetIdx i → Set Euclid3
  facet_inj : ∀ i, Function.Injective (facet i)
  facet_iff : ∀ i F, (∃ a, facet i a = F) ↔ IsFacet (cell i) F
  partner : (Σ i, FacetIdx i) → (Σ i, FacetIdx i)
  partner_invol : ∀ p, partner (partner p) = p
  partner_no_self : ∀ p, (partner p).1 ≠ p.1
  partner_at_most_one : ∀ i (a b : FacetIdx i),
    (partner ⟨i, a⟩).1 = (partner ⟨i, b⟩).1 → a = b
  glue : (Σ i, FacetIdx i) → Euclid3 → Euclid3
  glue_mapsTo : ∀ p, Set.MapsTo (glue p) (facet p.1 p.2) (facet (partner p).1 (partner p).2)
  glue_invol : ∀ p, ∀ x ∈ facet p.1 p.2, glue (partner p) (glue p x) = x

/-- The disjoint union of the 3-dimensional polyhedral cells of `G`, endowed with the disjoint-union
topology of their Euclidean subspace topologies. -/
abbrev PolyhedralGluing3.CellPoint (G : PolyhedralGluing3) : Type :=
  Σ i : G.ι, G.cell i

/-- Elementary codimension-1 face-identification relation on `G.CellPoint`. -/
def PolyhedralGluing3.glueStep (G : PolyhedralGluing3) (x y : G.CellPoint) : Prop :=
  ∃ a : G.FacetIdx x.1,
    x.2.1 ∈ G.facet x.1 a ∧
    y.1 = (G.partner ⟨x.1, a⟩).1 ∧
    y.2.1 = G.glue ⟨x.1, a⟩ x.2.1

/-- The quotient topological space obtained by gluing the polyhedra of `G` along their paired
codimension-1 faces. -/
abbrev PolyhedralGluing3.gluedSpace (G : PolyhedralGluing3) : Type :=
  Quot G.glueStep

/-- A topological space is a topological 3-manifold (without boundary) if it is Hausdorff,
second-countable, and locally homeomorphic to open subsets of `R^3`. -/
def IsTopological3Manifold (X : Type*) [TopologicalSpace X] : Prop :=
  T2Space X ∧ SecondCountableTopology X ∧
    ∀ p : X, ∃ (U : Set X) (V : Set Euclid3), IsOpen U ∧ p ∈ U ∧ IsOpen V ∧ Nonempty (U ≃ₜ V)

/-- `G` defines a Euclidean polyhedral 3-manifold: all paired codimension-1 faces are identified
isometrically and the glued quotient space is a topological 3-manifold. -/
def PolyhedralGluing3.IsEuclidean (G : PolyhedralGluing3) : Prop :=
  (∀ p : Σ i, G.FacetIdx i,
    IsIsometricBetween (G.facet p.1 p.2) (G.facet (G.partner p).1 (G.partner p).2)
      (G.glue p) (G.glue (G.partner p))) ∧
    IsTopological3Manifold G.gluedSpace

/-- `G` defines a topological polyhedral 3-manifold: all paired codimension-1 faces are identified
by smooth diffeomorphisms and the glued quotient space is a topological 3-manifold. -/
def PolyhedralGluing3.IsTopological (G : PolyhedralGluing3) : Prop :=
  (∀ p : Σ i, G.FacetIdx i,
    IsSmoothDiffeoBetween (G.facet p.1 p.2) (G.facet (G.partner p).1 (G.partner p).2)
      (G.glue p) (G.glue (G.partner p))) ∧
    IsTopological3Manifold G.gluedSpace

/-- A polyhedral gluing `G` admits a Euclidean polyhedral realization if one can choose a
3-dimensional Euclidean polyhedron structure on each 3-cell of `G` (related to the original cell
by a facet-preserving homeomorphism) so that the induced codimension-1 face identifications are
isometric and form a Euclidean polyhedral 3-manifold. -/
def HasEuclideanRealization (G : PolyhedralGluing3) : Prop :=
  ∃ E : PolyhedralGluing3, E.IsEuclidean ∧
    ∃ (eCell : G.ι ≃ E.ι)
      (eFacet : ∀ i : G.ι, G.FacetIdx i ≃ E.FacetIdx (eCell i))
      (h : ∀ i : G.ι, G.cell i ≃ₜ E.cell (eCell i)),
      (∀ (i : G.ι) (a : G.FacetIdx i),
        E.partner ⟨eCell i, eFacet i a⟩ =
          ⟨eCell (G.partner ⟨i, a⟩).1,
            eFacet (G.partner ⟨i, a⟩).1 (G.partner ⟨i, a⟩).2⟩) ∧
      (∀ (i : G.ι) (a : G.FacetIdx i) (x : G.cell i),
        x.1 ∈ G.facet i a ↔ (h i x).1 ∈ E.facet (eCell i) (eFacet i a)) ∧
      ∀ (i : G.ι) (a : G.FacetIdx i) (x : G.cell i)
        (y : G.cell (G.partner ⟨i, a⟩).1),
        x.1 ∈ G.facet i a → y.1 = G.glue ⟨i, a⟩ x.1 →
          (h (G.partner ⟨i, a⟩).1 y).1 = E.glue ⟨eCell i, eFacet i a⟩ (h i x).1

/-- Can every topological polyhedral 3-manifold be equipped with a Euclidean structure on each of
its 3-dimensional cells (making them Euclidean polyhedra) so that the manifold becomes a Euclidean
polyhedral manifold? -/
theorem main :
    ∀ G : PolyhedralGluing3, G.IsTopological → HasEuclideanRealization G := by
  sorry

end OMA.S_mo_143187
