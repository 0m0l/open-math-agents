import Mathlib

/-! Source: https://mathoverflow.net/questions/387119 -/

namespace OMA.S_mo_387119

open Filter Topology Complex

/-- A nonzero entire function can have the zero Dirichlet asymptotic expansion on every horizontal line without agreeing with that series on any right half-plane. -/
theorem main : ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
  (∀ t : ℝ, ∀ n : ℕ, Tendsto (fun x : ℝ =>
    ‖F ((x : ℂ) + (t : ℂ) * I)‖ * (n : ℝ) ^ x) atTop (𝓝 0)) ∧
  (∀ σ : ℝ, ∃ z : ℂ, σ < z.re ∧ F z ≠ 0) := by sorry

end OMA.S_mo_387119
