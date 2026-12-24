import Mathlib

namespace OMA.S_mo_244263

/-- Dirichlet's approximation theorem over the Gaussian number field `ℚ(i)` (with ring of
integers `ℤ[i]`): for every `ω : ℂ` and every positive integer `N`, there exist Gaussian
integers `p, q ∈ ℤ[i]` with `q ≠ 0`, `‖q‖ ≤ √2 * N`, `‖q * ω - p‖ < √2 / N`, and
`‖ω - p / q‖ < 2 / ‖q‖ ^ 2`. -/
theorem main :
    ∀ (ω : ℂ) (N : ℕ), 1 ≤ N →
      ∃ (p_re p_im q_re q_im : ℤ),
        let p : ℂ := (p_re : ℂ) + (p_im : ℂ) * Complex.I
        let q : ℂ := (q_re : ℂ) + (q_im : ℂ) * Complex.I
        q ≠ 0 ∧
        ‖q‖ ≤ Real.sqrt 2 * (N : ℝ) ∧
        ‖q * ω - p‖ < Real.sqrt 2 / (N : ℝ) ∧
        ‖ω - p / q‖ < 2 / ‖q‖ ^ 2 := by
  sorry

end OMA.S_mo_244263
