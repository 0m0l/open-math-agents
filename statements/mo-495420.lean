import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.Normed.Group.Basic

/-!
# Potential-function quadratic sandwich and elliptic Sobolev regularity bootstrap

Source: https://mathoverflow.net/questions/495420
Credit: @yhay81

In Karpukhin-Stern's variational construction for harmonic maps into a compact submanifold
`N ⊂ ℝ^L` (`N ⊆ closedBall 0 r₀` with `0 ≤ r₀ < R₀` and `0 < δ₀ < R₀`), a smooth potential
`W : ℝ^L → ℝ` satisfies:
- `W(a) = d_N(a)^2` when `d_N(a) < δ₀ / 2`,
- `W(a) = ‖a‖^2` when `R₀ < ‖a‖`,
- `δ₀^2 / 4 ≤ W(a) ≤ R₀^2` on the intermediate region `d_N(a) ≥ δ₀ / 2` and `‖a‖ ≤ R₀`.

We formalize both:
1. **Quadratic sandwich:** there exist explicit constants `0 < c₁ ≤ C₁` such that
   `c₁ * d_N(a)^2 ≤ W(a) ≤ C₁ * d_N(a)^2` for all `a ∈ E` (where `d_N(a) = Metric.infDist a N`).
2. **Elliptic Sobolev bootstrap (Answer score 1):** for any nested regularity scale
   `H : ℕ → Prop` (`H (k + 1) → H k`), if `u` starts in `H 0` and every `u ∈ H k` implies
   `F(u) ∈ H k` and `Δ u = F(u) ∈ H k → u ∈ H (k + 2)`, then `u ∈ H k` for all `k : ℕ`.
-/

namespace OMA.S_mo_495420

/-- Karpukhin-Stern quadratic sandwich `c₁ d_N(a)^2 ≤ W(a) ≤ C₁ d_N(a)^2` and the elliptic
Sobolev regularity bootstrap induction. -/
theorem main :
    (∀ (E : Type) [NormedAddCommGroup E] (N : Set E) (W : E → ℝ) (δ₀ r₀ R₀ : ℝ),
      N.Nonempty →
      0 < δ₀ →
      0 ≤ r₀ →
      r₀ < R₀ →
      (∀ y ∈ N, ‖y‖ ≤ r₀) →
      (∀ a : E, Metric.infDist a N < δ₀ / 2 → W a = (Metric.infDist a N) ^ 2) →
      (∀ a : E, R₀ < ‖a‖ → W a = ‖a‖ ^ 2) →
      (∀ a : E, δ₀ / 2 ≤ Metric.infDist a N → ‖a‖ ≤ R₀ → δ₀ ^ 2 / 4 ≤ W a ∧ W a ≤ R₀ ^ 2) →
      ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ c₁ ≤ C₁ ∧
        ∀ a : E, c₁ * (Metric.infDist a N) ^ 2 ≤ W a ∧ W a ≤ C₁ * (Metric.infDist a N) ^ 2) ∧
    (∀ (H : ℕ → Prop),
      (∀ k, H (k + 1) → H k) →
      H 0 →
      (∀ k, H k → H (k + 2)) →
      ∀ k, H k) := by
  sorry

end OMA.S_mo_495420
