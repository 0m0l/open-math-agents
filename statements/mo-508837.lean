import Mathlib

/-!
# Some series related to ζ(2n) II

This states Conjecture 1. The binomial coefficient with a real lower argument
uses its gamma-function extension near ε = 0.
Source: https://mathoverflow.net/questions/508837/some-series-related-to-zeta2n-ii
Credit: @rantech-za
-/

namespace OMA.S_mo_508837

noncomputable def g (k ε : ℝ) : ℝ :=
  1 / ((k + ε) ^ 2 * (k - ε) ^ 2 *
    (Real.Gamma (2 * k + 1) /
      (Real.Gamma (k + ε + 1) * Real.Gamma (k - ε + 1))))

theorem main : ∀ n : ℕ, 2 ≤ n →
    ∃ s : ℚ,
      HasSum (fun k : ℕ => iteratedDeriv (2 * n - 4) (g ((k : ℝ) + 1)) 0)
        ((s : ℝ) * (riemannZeta (2 * (n : ℂ))).re) := by
  sorry

end OMA.S_mo_508837
