import Mathlib

namespace OMA.S_mo_70444

/-- For a gamma law with non-integer shape parameter `α` and rate `lam`, its Laplace
transform `s ↦ (lam / (lam + s)) ^ α` cannot coincide (for all `s > 0`) with a finite
product `∏ i, c i / (c i + s)` of exponential Laplace transforms with positive rates
`c i`. Hence a non-integer gamma cannot be written as a finite sum of independent
exponential random variables. -/
theorem main :
    ∀ (lam α : ℝ), 0 < lam → 0 < α → (¬ ∃ n : ℕ, α = n) →
      ∀ n : ℕ, ∀ c : Fin n → ℝ, (∀ i, 0 < c i) →
        ¬ (∀ s : ℝ, 0 < s → (lam / (lam + s)) ^ α = ∏ i : Fin n, c i / (c i + s)) := by
  sorry

end OMA.S_mo_70444
