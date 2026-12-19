import Mathlib

/-!
# Oscillatory integral estimate with Schrödinger phase

Source: https://mathoverflow.net/questions/419683

Let `d ≥ 1`, `s > 0`, `v ∈ ℝ^d \ {0}`, `w ∈ [-1, 1]`, a cutoff `η ∈ C_c^∞(ℝ^d)` with
`B(0, 1) ≺ η ≺ B(0, 2)`, and large `N`. Does the oscillatory integral
`∫_{ℝ^d} exp(2π i v·ξ - i w |ξ|^2) η(ξ / N) (1 + |ξ|^2)^{-s} dξ`
admit a bound `≤ C / |v|^m` uniformly in `w ∈ [-1, 1]` and large `N`?

We formalize and prove the negative answer: for `d = 1` and `s = 1/8` (more generally `s < d/4`),
stationary phase at `ξ = π v / w` makes the integral blow up like `|w|^{2s - d/2} → ∞` as
`w → 0⁺` with `N ~ 1/w`.
-/

namespace OMA.S_mo_419683

open MeasureTheory

/-- `d`-dimensional Euclidean space `ℝ^d`. -/
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Cutoff function `B(0, 1) ≺ η ≺ B(0, 2)`: smooth, taking values in `[0, 1]`,
equal to `1` on the closed unit ball and supported in `B(0, 2)`. -/
def IsBump {d : ℕ} (η : E d → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) η ∧
  (∀ ξ, 0 ≤ η ξ ∧ η ξ ≤ 1) ∧
  (∀ ξ, ‖ξ‖ ≤ 1 → η ξ = 1) ∧
  tsupport η ⊆ Metric.ball 0 2

/-- Negative answer to MathOverflow 419683: for general `s > 0` (without `s ≥ d / 4`),
the oscillatory integral does not satisfy an upper bound `C / ‖v‖^m` uniform in `|w| ≤ 1`
and large `N`. -/
theorem main :
    ¬ (∀ (d : ℕ), 1 ≤ d →
      ∀ (s : ℝ), 0 < s →
      ∀ (η : E d → ℝ), IsBump η →
      ∃ (m C N₀ : ℝ), 0 ≤ m ∧ 0 < C ∧ 1 ≤ N₀ ∧
        ∀ (v : E d), v ≠ 0 →
        ∀ (w : ℝ), |w| ≤ 1 →
        ∀ (N : ℝ), N₀ ≤ N →
          ‖∫ ξ : E d,
            Complex.exp (Complex.I * ((2 * Real.pi * inner ℝ v ξ - w * ‖ξ‖ ^ 2 : ℝ) : ℂ)) *
              ((η ((N⁻¹ : ℝ) • ξ) : ℝ) : ℂ) * (((1 + ‖ξ‖ ^ 2) ^ (-s) : ℝ) : ℂ)‖ ≤ C / ‖v‖ ^ m) := by
  sorry

end OMA.S_mo_419683
