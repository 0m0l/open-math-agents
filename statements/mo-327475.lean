import Mathlib

/-!
# Inverse-metric and determinant bounds from quadratic-form equivalence

Source: https://mathoverflow.net/q/327475 (question comments on deriving the
inverse-metric bound from the bilinear-form estimate
`Q⁻¹ δ_{ij} ≤ g_{ij} ≤ Q δ_{ij}` in the context of Sobolev norms in geodesic
normal coordinates).

Given a real symmetric `n × n` matrix `g` and a constant `Q > 0` such that
`Q⁻¹ |v|² ≤ vᵀ g v ≤ Q |v|²` for every `v : Fin n → ℝ`, we prove that:
1. `g.det` is a unit (so `g` is invertible),
2. `g⁻¹` is symmetric,
3. `Q⁻ⁿ ≤ g.det ≤ Qⁿ` (giving the volume-density bound `Q⁻ⁿᐟ² ≤ √(det g) ≤ Qⁿᐟ²`),
4. `Q⁻¹ |w|² ≤ wᵀ g⁻¹ w ≤ Q |w|²` for every `w : Fin n → ℝ`.

What is not stated: the full equivalence of geometric and Euclidean Sobolev
norms `W_p^m(M)` on manifolds of bounded geometry via geodesic normal
coordinates, partitions of unity, and derivative/Christoffel-symbol bounds.

Credit: @yhay81
-/

namespace OMA.S_mo_327475

theorem main :
    ∀ (n : ℕ) (g : Matrix (Fin n) (Fin n) ℝ) (Q : ℝ),
      0 < Q →
      g.IsSymm →
      (∀ v : Fin n → ℝ,
        Q⁻¹ * dotProduct v v ≤ dotProduct v (g.mulVec v) ∧
        dotProduct v (g.mulVec v) ≤ Q * dotProduct v v) →
      IsUnit g.det ∧
      g⁻¹.IsSymm ∧
      (Q⁻¹) ^ n ≤ g.det ∧
      g.det ≤ Q ^ n ∧
      (∀ w : Fin n → ℝ,
        Q⁻¹ * dotProduct w w ≤ dotProduct w (g⁻¹.mulVec w) ∧
        dotProduct w (g⁻¹.mulVec w) ≤ Q * dotProduct w w) := by
  sorry

end OMA.S_mo_327475
