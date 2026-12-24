import Mathlib

namespace OMA.S_mo_327199

theorem main :
    ∀ f : ℝ → ℝ, Differentiable ℝ f → (∀ x, f x ≠ 0) →
      ((∀ g : ℝ → ℝ, Differentiable ℝ g → (∀ x, g x ≠ 0) →
        ∀ x, deriv (fun t => f t * g t) x / (2 * (f x * g x)) = deriv g x / (2 * g x)) ↔
      ∃ c : ℝ, c ≠ 0 ∧ ∀ x, f x = c) := by
  sorry

end OMA.S_mo_327199
