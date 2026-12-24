import Mathlib

/-!
# How densely can parallel regular tetrahedra be packed?

Sources: https://arxiv.org/abs/1208.0420, https://arxiv.org/abs/1510.02331
Problem page: https://lefttosolve.com/chemistry/p/parallel-tetrahedra-densest-packing-18-49
Credit: @nlhoahiep

Let `T ⊆ ℝ³` be a regular tetrahedron. A translative packing is a set `X ⊆ ℝ³` such that the translates `T + x`,
`x ∈ X`, have pairwise disjoint interiors. Its density is the `limsup` as `ρ → ∞` of the fraction of the ball of radius
`ρ` about the origin covered by `⋃_{x ∈ X} (T + x)`; `δ(T)` is the largest density. Question: is `δ(T) = 18/49`?
Since the best lattice packing has density `18/49`, this asks that no translative packing has density above `18/49`.

Formalisation: `T` is the regular tetrahedron with vertices `(1,1,1), (1,-1,-1), (-1,1,-1), (-1,-1,1)`; the density
does not depend on the choice of the regular tetrahedron (it is invariant under similarities).
-/

namespace OMA.S_parallel_tetrahedra_densest_packing_18_49

open MeasureTheory
open scoped ENNReal

/-- `ℝ³`. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The density of a set `U ⊆ ℝ³`: the `limsup` as `ρ → ∞` of the fraction of the ball of radius `ρ` about the origin
covered by `U`. -/
noncomputable def density (U : Set E3) : ℝ≥0∞ :=
  Filter.limsup (fun ρ : ℝ => volume (Metric.ball (0 : E3) ρ ∩ U) / volume (Metric.ball (0 : E3) ρ)) Filter.atTop

/-- The regular tetrahedron with vertices `(1,1,1), (1,-1,-1), (-1,1,-1), (-1,-1,1)`. -/
noncomputable def tetrahedron : Set E3 :=
  convexHull ℝ {!₂[1, 1, 1], !₂[1, -1, -1], !₂[-1, 1, -1], !₂[-1, -1, 1]}

/-- A translative packing: the translates `T + x`, `x ∈ X`, have pairwise disjoint interiors. -/
def IsTranslativePacking (X : Set E3) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, x ≠ y →
    Disjoint (interior ((fun p => p + x) '' tetrahedron)) (interior ((fun p => p + y) '' tetrahedron))

/-- Every translative packing of regular tetrahedra has density at most `18/49`. -/
theorem main : ∀ X : Set E3, IsTranslativePacking X →
    density (⋃ x ∈ X, (fun p => p + x) '' tetrahedron) ≤ ENNReal.ofReal (18 / 49) := by
  sorry

end OMA.S_parallel_tetrahedra_densest_packing_18_49
