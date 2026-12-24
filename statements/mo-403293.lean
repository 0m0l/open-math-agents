import Mathlib

namespace OMA.S_mo_403293

open Set Real

/-- Classical boundary problem with a periodic angular lift. No regularity
is imposed at the singular centre, and only continuity at the outer circle.
The reduced equation needs only first derivatives. -/
def MO403293Solution (γ ε : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (fun p : ℝ × ℝ => u p.1 p.2) (Ioc 0 1 ×ˢ univ) ∧
  (∀ r ∈ Icc (0 : ℝ) 1, ∀ ψ, 0 ≤ u r ψ) ∧
  (∀ r ∈ Icc (0 : ℝ) 1, Function.Periodic (u r) (2 * π)) ∧
  (∀ ψ, u 1 ψ = 0) ∧
  ∀ r ∈ Ioo (0 : ℝ) 1, ∀ ψ,
    DifferentiableAt ℝ (fun s => u s ψ) r ∧
    DifferentiableAt ℝ (u r) ψ ∧
    (0 < ε → DifferentiableAt ℝ (deriv (u r)) ψ) ∧
    cos ψ * deriv (fun s => u s ψ) r +
      γ / r * sin ψ * deriv (u r) ψ + ε * deriv (deriv (u r)) ψ = -1

/-- No nonnegative classical solution exists for any positive perturbation,
however small, or for the reduced equation. This precludes a family as ε ↓ 0. -/
theorem main : ∀ γ : ℝ, 0 < γ → ∀ ε : ℝ, 0 ≤ ε →
    ¬ ∃ u : ℝ → ℝ → ℝ, MO403293Solution γ ε u := by sorry

end OMA.S_mo_403293
