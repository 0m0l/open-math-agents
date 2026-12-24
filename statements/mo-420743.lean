import Mathlib.Analysis.InnerProductSpace.PiL2

namespace OMA.S_mo_420743

/-- A subset `F` of a finite vertex set `V` in `R^n` is a facet of the convex polytope with
vertices `V` if `F` is cut out from `V` by a supporting hyperplane and its affine span has
codimension `1` in `R^n`. -/
def IsPolytopeFacet {n : ℕ} (V F : Finset (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ (u : EuclideanSpace ℝ (Fin n)) (d : ℝ),
    ‖u‖ = 1 ∧
    (∀ v ∈ V, inner ℝ u v ≤ d) ∧
    (∀ v, v ∈ F ↔ v ∈ V ∧ inner ℝ u v = d) ∧
    Module.finrank ℝ (affineSpan ℝ (F : Set (EuclideanSpace ℝ (Fin n)))).direction + 1 = n

/-- Recursive definition of a convex uniform `n`-polytope given by its finite vertex set `V` in
`R^n`: a singleton for `n = 0`, a two-point segment for `n = 1`, and for `n = k + 2` a nonempty
full-dimensional vertex set on which Euclidean affine isometries act transitively, all of whose
facets are congruent to uniform `(k + 1)`-polytopes, and (at `n = 2`, to enforce polygon regularity
and exclude non-square rectangles) all of whose facets share a common positive side length. -/
def IsUniformPolytope : ∀ (n : ℕ), Finset (EuclideanSpace ℝ (Fin n)) → Prop
  | 0, V => V.card = 1
  | 1, V => V.card = 2
  | k + 2, V =>
    V.Nonempty ∧
    Module.finrank ℝ
      (affineSpan ℝ (V : Set (EuclideanSpace ℝ (Fin (k + 2))))).direction = k + 2 ∧
    (∀ v ∈ V, ∀ w ∈ V,
      ∃ e : EuclideanSpace ℝ (Fin (k + 2)) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin (k + 2)),
        (∀ x, x ∈ V ↔ e x ∈ V) ∧ e v = w) ∧
    (∀ F : Finset (EuclideanSpace ℝ (Fin (k + 2))), IsPolytopeFacet V F →
      ∃ (f : EuclideanSpace ℝ (Fin (k + 1)) →ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin (k + 2)))
        (F' : Finset (EuclideanSpace ℝ (Fin (k + 1)))),
        (F : Set (EuclideanSpace ℝ (Fin (k + 2)))) =
          f '' (F' : Set (EuclideanSpace ℝ (Fin (k + 1)))) ∧
        IsUniformPolytope (k + 1) F') ∧
    (k = 0 → ∃ a : ℝ, 0 < a ∧ ∀ F : Finset (EuclideanSpace ℝ (Fin (k + 2))),
      IsPolytopeFacet V F → ∀ x ∈ F, ∀ y ∈ F, x ≠ y → dist x y = a)

/-- A point `c` in `R^n` is a circumcenter of `V` if every vertex of `V` lies at a common positive
Euclidean distance from `c`. -/
def IsCircumcenter {n : ℕ} (V : Finset (EuclideanSpace ℝ (Fin n)))
    (c : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ R : ℝ, 0 < R ∧ ∀ v ∈ V, dist v c = R

/-- A finite vertex set `V` in `R^n` is a hemipolytope if it has a circumcenter lying on the affine
span of at least one of its facets. -/
def IsHemipolytope {n : ℕ} (V : Finset (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ c : EuclideanSpace ℝ (Fin n), IsCircumcenter V c ∧
    ∃ F : Finset (EuclideanSpace ℝ (Fin n)), IsPolytopeFacet V F ∧
      c ∈ affineSpan ℝ (F : Set (EuclideanSpace ℝ (Fin n)))

/-- Minkowski bilinear form of signature `(-, +, ..., +)` on `R x R^n`. -/
noncomputable def minkowskiInner {n : ℕ}
    (x y : ℝ × EuclideanSpace ℝ (Fin n)) : ℝ :=
  -x.1 * y.1 + inner ℝ x.2 y.2

/-- A linear operator `g` on `R x R^n` belongs to the orthochronous Lorentz group `O^+(1, n)`
(the full isometry group of hyperbolic `n`-space, including reflections) if it preserves
`minkowskiInner` and maps the future sheet to itself. -/
def IsHyperbolicIsometry (n : ℕ)
    (g : (ℝ × EuclideanSpace ℝ (Fin n)) →ₗ[ℝ] (ℝ × EuclideanSpace ℝ (Fin n))) : Prop :=
  (∀ x y : ℝ × EuclideanSpace ℝ (Fin n), minkowskiInner (g x) (g y) = minkowskiInner x y) ∧
  0 < (g (1, 0)).1

/-- The Beltrami-Klein open unit ball model of hyperbolic `n`-space. -/
def kleinBall (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1

/-- Projective action of an orthochronous Lorentz operator `g` on the Beltrami-Klein model. -/
noncomputable def kleinAct {n : ℕ}
    (g : (ℝ × EuclideanSpace ℝ (Fin n)) →ₗ[ℝ] (ℝ × EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  ((g (1, x)).1)⁻¹ • (g (1, x)).2

/-- A unit vector `u` and scalar `d` form a `c`-centered facet support pair of `V` if the
hyperplane `<u, x - c> = d` supports `V` and cuts out a facet of `V`. -/
def IsFacetSupport {n : ℕ} (V : Finset (EuclideanSpace ℝ (Fin n)))
    (c u : EuclideanSpace ℝ (Fin n)) (d : ℝ) : Prop :=
  ∃ F : Finset (EuclideanSpace ℝ (Fin n)),
    ‖u‖ = 1 ∧
    (∀ v ∈ V, inner ℝ u (v - c) ≤ d) ∧
    (∀ v, v ∈ F ↔ v ∈ V ∧ inner ℝ u (v - c) = d) ∧
    Module.finrank ℝ (affineSpan ℝ (F : Set (EuclideanSpace ℝ (Fin n)))).direction + 1 = n

/-- Projective hyperbolic realization of `(V, c)` in `kleinBall n` at radial scale `s > 0`,
encompassing compact (`s * R < 1`), ideal paracompact (`s * R = 1`), and hyperideal noncompact
(`1 < s * R`, with `s * d < 1` on all facets) realizations. -/
def hypTile {n : ℕ} (V : Finset (EuclideanSpace ℝ (Fin n)))
    (c : EuclideanSpace ℝ (Fin n)) (s : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ kleinBall n | ∀ u d, IsFacetSupport V c u d → inner ℝ u x ≤ s * d}

/-- Open interior of `hypTile V c s` in `kleinBall n`. -/
def hypTileInterior {n : ℕ} (V : Finset (EuclideanSpace ℝ (Fin n)))
    (c : EuclideanSpace ℝ (Fin n)) (s : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ kleinBall n | ∀ u d, IsFacetSupport V c u d → inner ℝ u x < s * d}

/-- Facet of `hypTile V c s` supported by the hyperbolic hyperplane `<u, x> = s * d`. -/
def hypFacet {n : ℕ} (V : Finset (EuclideanSpace ℝ (Fin n)))
    (c : EuclideanSpace ℝ (Fin n)) (s : ℝ)
    (u : EuclideanSpace ℝ (Fin n)) (d : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ hypTile V c s | inner ℝ u x = s * d}

/-- A finite vertex set `V` in `R^n` tiles hyperbolic `n`-space on its own (allowing compact,
paracompact, and noncompact tilings) if for some circumcenter `c` and scale `s > 0` at which every
facet hyperplane intersects `kleinBall n` in a nonempty facet of `hypTile V c s`, there is a
locally finite facet-to-facet family of `O^+(1, n)`-congruent copies of `hypTile V c s` covering
`kleinBall n` with pairwise disjoint interiors. -/
def TilesHyperbolicSpace (n : ℕ) (V : Finset (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ (c : EuclideanSpace ℝ (Fin n)) (s : ℝ) (ι : Type)
    (g : ι → (ℝ × EuclideanSpace ℝ (Fin n)) →ₗ[ℝ] (ℝ × EuclideanSpace ℝ (Fin n))),
    IsCircumcenter V c ∧
    0 < s ∧
    (∀ u d, IsFacetSupport V c u d → s * d < 1 ∧ (hypFacet V c s u d).Nonempty) ∧
    (∀ i : ι, IsHyperbolicIsometry n (g i)) ∧
    (∀ x ∈ kleinBall n, ∃ i : ι, x ∈ kleinAct (g i) '' hypTile V c s) ∧
    (∀ x ∈ kleinBall n, ∃ r : ℝ, 0 < r ∧
      ({i : ι | (Metric.ball x r ∩ (kleinAct (g i) '' hypTile V c s)).Nonempty}).Finite) ∧
    (∀ i j : ι, i ≠ j →
      Disjoint (kleinAct (g i) '' hypTileInterior V c s)
        (kleinAct (g j) '' hypTileInterior V c s)) ∧
    (∀ (i : ι) (u : EuclideanSpace ℝ (Fin n)) (d : ℝ), IsFacetSupport V c u d →
      ∃ (j : ι) (u' : EuclideanSpace ℝ (Fin n)) (d' : ℝ),
        j ≠ i ∧ IsFacetSupport V c u' d' ∧
        kleinAct (g i) '' hypFacet V c s u d = kleinAct (g j) '' hypFacet V c s u' d')

/-- Can every uniform polytope which is not a hemipolytope tile hyperbolic space on its own
(allowing compact, paracompact, and noncompact tilings)? -/
theorem main :
    ∀ (n : ℕ), 2 ≤ n →
      ∀ (V : Finset (EuclideanSpace ℝ (Fin n))),
        IsUniformPolytope n V → ¬ IsHemipolytope V → TilesHyperbolicSpace n V := by
  sorry

end OMA.S_mo_420743
