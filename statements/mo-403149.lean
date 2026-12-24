import Mathlib

/-!
# Rigid monohedral tilers: triangles and simple quadrilaterals are not rigid

Source: https://mathoverflow.net/questions/403149 (question body).
Credit: @yhay81

The question defines a monohedral tile `T` in the plane to be rigid if it cannot be
slightly deformed to a tile `T'` (arbitrarily close to `T` in Hausdorff distance) that
also tiles the plane in a combinatorially equivalent way, and claims:

> Since all triangles and all quadrilaterals are monohedral tilers, it is not difficult
> to claim that no `n ∈ {3, 4}`-sided polygons are rigid tilers.

This file formalizes that claim in `EuclideanSpace ℝ (Fin 2)` using:
- `IsMonohedralTiling T tiles`: a locally finite cover of the plane by Euclidean-isometric
  copies of `T` with pairwise disjoint interiors, indexed by `ℤ × ℤ × Bool`.
- `IsSimilar T T'`: `T'` is the image of `T` under a positive scaling composed with a
  Euclidean isometry (so `¬ IsSimilar T T'` rules out both congruent copies and trivial
  uniform rescalings).
- Combinatorial equivalence: a homeomorphism `φ : Plane ≃ₜ Plane` carrying each tile
  `tiles i` onto `tiles' i`, with `T'` itself an affine-equivalent polygon (`ψ '' T`).

Both parts are stated:
1. Every nondegenerate triangle `convexHull ℝ (Set.range p)` (for affinely independent
   `p : Fin 3 → Plane`) is not a rigid tiler.
2. Every simple quadrilateral `convexHull ℝ {p₀, p₁, p₂} ∪ convexHull ℝ {p₀, p₂, p₃}`
   whose vertices `p₁, p₃` lie strictly on opposite sides of the diagonal line `p₀ p₂`
   (covering all convex and non-convex simple quadrilaterals after cyclic relabelling so
   that `p₀ p₂` is an internal diagonal) is not a rigid tiler.

Not stated here: Question 1 (whether the general notion of rigid tiler has been studied),
Question 2 (which of the 15 pentagonal monohedral tilers are rigid), the regular hexagon
example, and non-rigidity relative to arbitrary (non-lattice) tilings by a fixed triangle
or quadrilateral.
-/

namespace OMA.S_mo_403149

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Two-dimensional determinant (signed area) of vectors in `Plane`. -/
def det2 (a b : Plane) : ℝ := a 0 * b 1 - a 1 * b 0

/-- `p₁` and `p₃` lie strictly on opposite sides of the line through `p₀` and `p₂`. -/
def StrictlyOppositeSides (p₀ p₂ p₁ p₃ : Plane) : Prop :=
  det2 (p₂ - p₀) (p₁ - p₀) * det2 (p₂ - p₀) (p₃ - p₀) < 0

/-- A locally finite monohedral tiling of the plane by Euclidean-congruent copies of `T`
with pairwise disjoint interiors, indexed by `ℤ × ℤ × Bool`. -/
def IsMonohedralTiling (T : Set Plane) (tiles : ℤ × ℤ × Bool → Set Plane) : Prop :=
  (∀ i, ∃ g : Plane ≃ᵢ Plane, tiles i = g '' T) ∧
  (⋃ i, tiles i) = Set.univ ∧
  Pairwise (fun i j => Disjoint (interior (tiles i)) (interior (tiles j))) ∧
  LocallyFinite tiles

/-- `T'` is Euclidean-similar to `T` (positive scaling composed with an isometry). -/
def IsSimilar (T T' : Set Plane) : Prop :=
  ∃ (c : ℝ) (g : Plane ≃ᵢ Plane), 0 < c ∧ T' = (fun x => c • g x) '' T

/-- `T` admits a monohedral tiling that can be deformed arbitrarily closely in Hausdorff
distance to a combinatorially equivalent monohedral tiling by a non-similar affine copy `T'`. -/
def NotRigidTiler (T : Set Plane) : Prop :=
  ∃ tiles : ℤ × ℤ × Bool → Set Plane,
    IsMonohedralTiling T tiles ∧
    ∀ ε > 0, ∃ (T' : Set Plane) (tiles' : ℤ × ℤ × Bool → Set Plane) (φ : Plane ≃ₜ Plane),
      (∃ ψ : Plane ≃ᵃ[ℝ] Plane, T' = ψ '' T) ∧
      ¬ IsSimilar T T' ∧
      Metric.hausdorffDist T' T < ε ∧
      IsMonohedralTiling T' tiles' ∧
      (∀ i, φ '' tiles i = tiles' i)

theorem main :
    (∀ p : Fin 3 → Plane,
      AffineIndependent ℝ p →
      NotRigidTiler (convexHull ℝ (Set.range p))) ∧
    (∀ p₀ p₁ p₂ p₃ : Plane,
      StrictlyOppositeSides p₀ p₂ p₁ p₃ →
      NotRigidTiler (convexHull ℝ {p₀, p₁, p₂} ∪ convexHull ℝ {p₀, p₂, p₃})) := by
  sorry

end OMA.S_mo_403149
