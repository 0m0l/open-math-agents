import Mathlib

/-!
Source: https://mathoverflow.net/questions/338041

The question asks whether every embedded spacelike hypersurface in a four-dimensional
spacetime contains a compact marginally trapped two-surface. The answer is negative.
The counterexample is the time-zero slice of Minkowski spacetime with metric
`-dt² + dx₁² + dx₂² + dx₃²`. We identify this slice with Euclidean three-space
via `x ↦ (0, x)`. It is an embedded spacelike hypersurface.

At each point of a surface in this slice, choose local coordinates with orthonormal tangent
vectors `u, v` at the point. Let `a, b` be the ambient second derivatives of the two
coordinate curves there. The time component of the spacetime mean curvature vector is zero
because the slice is totally geodesic. Its spatial component is the projection of `a + b`
onto the normal line, up to the conventional normalization by dimension. The future null
normals are proportional to `(1, ±n)` for a Euclidean unit normal `n`. Thus either null
expansion vanishes exactly when `a + b` belongs to the span of `u, v`.
The theorem rules out even a surface with just the vanishing expansion, without requiring
any sign on the other expansion. The open chart domains specify surfaces without boundary.
-/

namespace OMA.S_mo_338041

open Set
open scoped RealInnerProductSpace

abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- The two coordinate curves in a surface chart centered at the parameter origin. -/
def firstCurve (X : ℝ × ℝ → Space) (t : ℝ) : Space := X (t, 0)
def secondCurve (X : ℝ × ℝ → Space) (t : ℝ) : Space := X (0, t)

/-- A regular embedded surface in the time-zero slice with vanishing null expansion.
Here each chart has orthonormal coordinate tangents at its center. -/
def HasVanishingNullExpansion (s : Set Space) : Prop :=
  ∀ p ∈ s, ∃ (U : Set (ℝ × ℝ)) (V : Set Space) (X : ℝ × ℝ → Space),
    IsOpen U ∧ (0, 0) ∈ U ∧ IsOpen V ∧ p ∈ V ∧ X (0, 0) = p ∧
    Topology.IsEmbedding (fun z : U => X z) ∧ X '' U = s ∩ V ∧
    ContDiffOn ℝ 2 X U ∧
    (∀ z ∈ U, Function.Injective (fderiv ℝ X z)) ∧
    let u := deriv (firstCurve X) 0
    let v := deriv (secondCurve X) 0
    ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ⟪u, v⟫ = 0 ∧
      ∃ a b : ℝ, deriv (deriv (firstCurve X)) 0 + deriv (deriv (secondCurve X)) 0 =
        a • u + b • v

/-- The time-zero hypersurface in Minkowski spacetime contains no nonempty compact
embedded marginal surface. -/
theorem main : ¬ ∃ s : Set Space, s.Nonempty ∧ IsCompact s ∧ HasVanishingNullExpansion s := by
  sorry

end OMA.S_mo_338041
