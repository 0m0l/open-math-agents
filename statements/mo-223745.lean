import Mathlib

/-!
# The pairing of a mean-zero test function with the heat flow is not monotone
Source: https://mathoverflow.net/questions/223745

The asker studies the Cauchy problem for the heat equation on the plane with a non-negative initial
datum `u0` in `C_c^∞(ℝ²)`, written through the heat kernel as in formula (1),
`u(x,t) = (1/(4πt)) ∫ exp(-|x-y|²/(4t)) u0(y) dy`, together with a test function `a` in
`C_c^∞(ℝ²)` satisfying (3): `∫ a = 0` and `∫ a u0 = C = ∫ a²` with `C > 0`. While trying to
control the function `f(t)` of the question, the asker suspects the chain of inequalities
`0 ≤ ∫ a u(·,t₂) ≤ ∫ a u(·,t₁) ≤ ∫ a u0` for all `0 < t₁ < t₂`, but cannot prove it.

We show that this suspicion is false: there are `u0` and `a` satisfying every hypothesis of the
question such that, for suitable times `0 < t₁ < t₂`, the pairing `∫ a u(·,t₁)` is strictly
negative (so the inequality `0 ≤ ∫ a u` fails) and strictly smaller than `∫ a u(·,t₂)` (so the
pairing is not non-increasing in time either).

The mechanism: since `∫ a = 0`, the large-time expansion of the heat kernel gives
`∫ a u(·,t) = -(∫ u0)(∫ |x|² a(x) dx)/(16 π t²) + O(t⁻³)` when `a` is even, and `a` can be chosen
with `∫ |x|² a > 0` while still `∫ a u0 > 0`.
-/

namespace OMA.S_mo_223745

open MeasureTheory
open scoped ContDiff

/-- The Euclidean plane `ℝ²`. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The standard solution of the heat equation `u_t = Δu` on `ℝ²` with initial datum `u0`,
given by the heat-kernel formula (1) of the question. -/
noncomputable def heatSol (u0 : Plane → ℝ) (x : Plane) (t : ℝ) : ℝ :=
  (1 / (4 * Real.pi * t)) * ∫ y, Real.exp (-(‖x - y‖ ^ 2) / (4 * t)) * u0 y

theorem main :
    ∃ u0 a : Plane → ℝ,
      ContDiff ℝ ∞ u0 ∧ HasCompactSupport u0 ∧ (∀ x, 0 ≤ u0 x) ∧
      ContDiff ℝ ∞ a ∧ HasCompactSupport a ∧
      (∫ x, a x = 0) ∧ (0 < ∫ x, a x ^ 2) ∧ (∫ x, a x * u0 x = ∫ x, a x ^ 2) ∧
      ∃ t₁ t₂ : ℝ, 0 < t₁ ∧ t₁ < t₂ ∧
        (∫ x, a x * heatSol u0 x t₁ < 0) ∧
        (∫ x, a x * heatSol u0 x t₁ < ∫ x, a x * heatSol u0 x t₂) := by
  sorry

end OMA.S_mo_223745
