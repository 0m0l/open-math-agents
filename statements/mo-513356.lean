import Mathlib

/-!
# Unique continuation across a timelike hyperplane for the wave equation with smooth potential

Source: https://mathoverflow.net/questions/513356/unique-continuation-properties-in-general-relativity
Author: Bazin (CC BY-SA 4.0)

Question: On `ℝ⁴` with coordinates `(t, x, y, z)`, let
  `P = ∂_t² - ∂_x² - ∂_y² - ∂_z²`.
Let `V : ℝ⁴ → ℝ` be smooth and bounded together with all of its derivatives. Let `u : ℝ⁴ → ℝ` be
smooth, vanish on `{x ≤ 0}`, and satisfy `P u + V u = 0` on `ℝ⁴`. Does this imply `u ≡ 0`?

Conventions:
* `ℝ⁴` is modeled as `E4 := EuclideanSpace ℝ (Fin 4)` with coordinate `0` representing `t` and
  coordinates `1, 2, 3` representing `x, y, z`.
* "Bounded together with all of its derivatives" is stated uniformly via `iteratedFDeriv ℝ k V p`:
  for every `k : ℕ`, there exists `M : ℝ` such that `‖iteratedFDeriv ℝ k V p‖ ≤ M` for all `p`.
* `waveOp u p = ∂₀² u(p) - ∂₁² u(p) - ∂₂² u(p) - ∂₃² u(p)`.
* The theorem body stays `sorry`; a person reviews the translation before merging.
-/

namespace OMA.S_mo_513356

open scoped ContDiff

/-- Spacetime `ℝ⁴` with coordinates `(t, x, y, z)` indexed by `0, 1, 2, 3`. -/
abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- Coordinate partial derivative `∂_i f(p)`. -/
noncomputable def pderiv (i : Fin 4) (f : E4 → ℝ) (p : E4) : ℝ :=
  fderiv ℝ f p (EuclideanSpace.single i 1)

/-- The d'Alembert wave operator `P = ∂_t² - ∂_x² - ∂_y² - ∂_z²`. -/
noncomputable def waveOp (u : E4 → ℝ) (p : E4) : ℝ :=
  pderiv 0 (pderiv 0 u) p -
  pderiv 1 (pderiv 1 u) p -
  pderiv 2 (pderiv 2 u) p -
  pderiv 3 (pderiv 3 u) p

theorem main :
    ∀ (V u : E4 → ℝ),
      ContDiff ℝ ∞ V →
      (∀ k : ℕ, ∃ M : ℝ, ∀ p : E4, ‖iteratedFDeriv ℝ k V p‖ ≤ M) →
      ContDiff ℝ ∞ u →
      (∀ p : E4, p 1 ≤ 0 → u p = 0) →
      (∀ p : E4, waveOp u p + V p * u p = 0) →
      ∀ p : E4, u p = 0 := by
  sorry

end OMA.S_mo_513356
