import Mathlib

/-!
# Volume growth of balls in complex hyperbolic space
Source: https://mathoverflow.net/questions/249231

The asker wants to know whether the volume `V_r` of the ball of radius `r` in complex hyperbolic
space satisfies `V_r ≍ λ^r`, and what `λ` is. We treat complex hyperbolic space `CH^n` (`n ≥ 1`)
in the Bergman ball model: the open unit ball of `ℂ^n` with the Bergman distance
`cosh d(z,w) = |1 - ⟨z,w⟩| / sqrt((1-|z|²)(1-|w|²))` (holomorphic sectional curvature `-4`,
so sectional curvature in `[-4,-1]`) and Riemannian volume `(1-|z|²)^(-(n+1)) dz` (up to a
constant factor, which does not matter for `≍`). Balls are centred at the origin, which is no
loss of generality by homogeneity.

Claim: for `r ≥ 1` the volume of the ball is between `C⁻¹ e^{2nr}` and `C e^{2nr}`, so
`λ = e^{2n}` works, and it is the only `λ > 0` that works.
-/

namespace OMA.S_mo_249231

/-- The Bergman distance on the open unit ball of `ℂ^n` (holomorphic sectional curvature `-4`). -/
noncomputable def bergDist (n : ℕ) (z w : EuclideanSpace ℂ (Fin n)) : ℝ :=
  Real.arcosh (‖1 - inner ℂ z w‖ / Real.sqrt ((1 - ‖z‖ ^ 2) * (1 - ‖w‖ ^ 2)))

/-- The Bergman volume of the ball of radius `r` about the origin in complex hyperbolic space. -/
noncomputable def bergVol (n : ℕ) (r : ℝ) : ℝ :=
  ∫ z in {z : EuclideanSpace ℂ (Fin n) | ‖z‖ < 1 ∧ bergDist n z 0 < r},
    (1 - ‖z‖ ^ 2) ^ (-((n : ℤ) + 1))

theorem main : ∀ n : ℕ, 1 ≤ n →
    (∃ C : ℝ, 1 ≤ C ∧ ∀ r : ℝ, 1 ≤ r →
      C⁻¹ * Real.exp (2 * n * r) ≤ bergVol n r ∧ bergVol n r ≤ C * Real.exp (2 * n * r)) ∧
    (∀ l : ℝ, 0 < l → (∃ C : ℝ, 1 ≤ C ∧ ∀ r : ℝ, 1 ≤ r →
      C⁻¹ * l ^ r ≤ bergVol n r ∧ bergVol n r ≤ C * l ^ r) → l = Real.exp (2 * n)) := by
  sorry

end OMA.S_mo_249231
