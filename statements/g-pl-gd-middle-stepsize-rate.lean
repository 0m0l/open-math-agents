import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Gradient descent in the middle stepsize regime

Source: https://arxiv.org/abs/2612.26582 (Theorem 3.1 and the remaining gap)
Problem: https://lefttosolve.com/cs/p/g-pl-gd-middle-stepsize-rate
Credit: @thatoneguy006

The yes/no question asks whether the strongly convex factor suffices
throughout the middle regime. Quadratics already give the reverse bound.
The objective is differentiable, bounded below and has L-Lipschitz gradient.
-/

namespace OMA.S_g_pl_gd_middle_stepsize_rate

theorem main : ∀ (d : ℕ) (L μ γ : ℝ), 0 < μ → μ < L → 1 < γ * L → γ * L < 2 - μ / L →
    ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, Differentiable ℝ f → BddBelow (Set.range f) →
    (∀ x y, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖) →
    (∀ x, f x - (⨅ y, f y) ≤ ‖gradient f x‖ ^ 2 / (2 * μ)) →
    ∀ x, f (x - γ • gradient f x) - (⨅ y, f y) ≤
      max ((1 - γ * μ) ^ 2) ((γ * L - 1) ^ 2) * (f x - (⨅ y, f y)) := by
  sorry

end OMA.S_g_pl_gd_middle_stepsize_rate
