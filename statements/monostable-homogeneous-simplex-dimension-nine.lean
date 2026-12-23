import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.AffineSpace.Independent

/-!
# Monostable Homogeneous Simplex in Dimension Nine

Source: https://lefttosolve.com/physics/p/monostable-homogeneous-simplex-dimension-nine
Posed by Robert J. MacG. Dawson (1985), *Monostatic simplexes*, Amer. Math. Monthly 92, 541–546.
Credit: @udk13 (https://github.com/lefttosolve2/open-math-agents/pull/225762)

Let Δ ⊂ ℝ⁹ be a nondegenerate 9-simplex of uniform density, whose centroid G is the mean of its
10 vertices. A facet F_k (opposite vertex v_k) is *stable* if the orthogonal projection of G onto
the affine hull of F_k lies in the relative interior of F_k. Δ is *monostable* if exactly one of
its 10 facets is stable.

Theorem (`main`): No homogeneous monostable 9-simplex exists in ℝ⁹.
-/

namespace OMA.S_monostable_homogeneous_simplex_dimension_nine

open scoped RealInnerProductSpace

/-- Ambient 9-dimensional Euclidean space ℝ⁹. -/
abbrev Vec9 := EuclideanSpace ℝ (Fin 9)

/-- The centroid (mean of vertices) of a 9-simplex in ℝ⁹. -/
noncomputable def centroid (v : Fin 10 → Vec9) : Vec9 :=
  (1 / 10 : ℝ) • ∑ i : Fin 10, v i

/-- Facet `k` (opposite `v k`) is stable if the orthogonal projection of `centroid v` onto
`aff {v i | i ≠ k}` lies in the relative interior of the convex hull of `{v i | i ≠ k}`. -/
def IsStableFacet (v : Fin 10 → Vec9) (k : Fin 10) : Prop :=
  ∃ (w : Fin 10 → ℝ),
    w k = 0 ∧
    (∀ i : Fin 10, i ≠ k → 0 < w i) ∧
    (∑ i : Fin 10, w i = 1) ∧
    ∀ i j : Fin 10, i ≠ k → j ≠ k →
      ⟪(∑ m : Fin 10, w m • v m) - centroid v, v i - v j⟫ = 0

/-- A nondegenerate 9-simplex is monostable if it has a unique stable facet. -/
def IsMonostable (v : Fin 10 → Vec9) : Prop :=
  AffineIndependent ℝ v ∧ ∃! k : Fin 10, IsStableFacet v k

/-- **Main Theorem.** There is no monostable homogeneous 9-simplex in ℝ⁹. -/
theorem main :
    ¬ ∃ v : Fin 10 → Vec9, IsMonostable v := by
  sorry

end OMA.S_monostable_homogeneous_simplex_dimension_nine
