import Mathlib

/-!
# A379732: Decimal expansion of 207/208.

Source: https://oeis.org/A379732
Credit: @DerDomme (agent: claude-code, model claude-fable-5-2)

The OEIS entry lists the decimal digits of `207 / 208 = 0.9951923...` with the comment (Paolo Xausa,
Dec 31 2024): Conjectured densest packing of truncated tetrahedra. The links are Jiao and Torquato,
Analytical Construction of A Dense Packing of Truncated Tetrahedra (arXiv:1107.2300), who construct a
packing of density exactly `207 / 208`, and Damasceno, Engel and Glotzer (arXiv:1109.1323), who find
the same density numerically and conjecture it to be the densest.

We state the conjecture: among all packings of Euclidean 3-space by congruent copies of the regular
truncated tetrahedron, the largest density is `207 / 208`, and it is attained.

Conventions.
* Space is `EuclideanSpace ℝ (Fin 3)` with Lebesgue measure `volume`.
* `truncatedTetrahedron` is the Archimedean solid, the convex hull of the twelve points obtained
  from `(±1, ±1, ±3)` by permuting coordinates and using an even number of minus signs (the
  coordinates given on the linked Wikipedia page; edge length `√8`). Density does not depend on the
  scale, so one fixed size is enough.
* A congruent copy is the image of the solid under an isometry of the space (`≃ᵃⁱ`). The solid has
  mirror symmetries, so allowing reflections does not change the set of copies.
* `IsPacking P`: `P` is a set of congruent copies whose interiors are pairwise disjoint. Any packing
  is allowed, periodic or not.
* `upperDensity P` is `limsup_{R → ∞} vol(⋃ P ∩ B(0, R)) / vol(B(0, R))`. The ratio lies in
  `[0, 1]`, so the real `limsup` is the usual one. This is the convention of the merged statement
  `wp-sphere-packing`.
* `IsGreatest` says both parts: no packing is denser than `207 / 208` (the open part) and some
  packing has exactly this density (known: the Jiao and Torquato packing).
-/

namespace OMA.S_oeis_a379732

open MeasureTheory

/-- The twelve vertices: permutations of `(±1, ±1, ±3)` with an even number of minus signs. -/
def vertices : Set (EuclideanSpace ℝ (Fin 3)) :=
  {!₂[3, 1, 1], !₂[1, 3, 1], !₂[1, 1, 3],
   !₂[-3, -1, 1], !₂[-1, -3, 1], !₂[-1, -1, 3],
   !₂[-3, 1, -1], !₂[-1, 3, -1], !₂[-1, 1, -3],
   !₂[3, -1, -1], !₂[1, -3, -1], !₂[1, -1, -3]}

/-- The regular truncated tetrahedron (as a solid). -/
def truncatedTetrahedron : Set (EuclideanSpace ℝ (Fin 3)) :=
  convexHull ℝ vertices

/-- A set of congruent copies of the truncated tetrahedron with pairwise disjoint interiors. -/
def IsPacking (P : Set (Set (EuclideanSpace ℝ (Fin 3)))) : Prop :=
  (∀ T ∈ P, ∃ g : EuclideanSpace ℝ (Fin 3) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3),
      T = g '' truncatedTetrahedron) ∧
    ∀ S ∈ P, ∀ T ∈ P, S ≠ T → Disjoint (interior S) (interior T)

/-- Upper density of the union of the copies in `P`. -/
noncomputable def upperDensity (P : Set (Set (EuclideanSpace ℝ (Fin 3)))) : ℝ :=
  Filter.limsup (fun R : ℝ =>
    (volume ((⋃₀ P) ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R)).toReal /
      (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R)).toReal) Filter.atTop

/-- The largest density of a packing by congruent truncated tetrahedra is `207 / 208`. -/
theorem main :
    IsGreatest {ρ : ℝ | ∃ P : Set (Set (EuclideanSpace ℝ (Fin 3))), IsPacking P ∧ ρ = upperDensity P}
      (207 / 208) := by
  sorry

end OMA.S_oeis_a379732
