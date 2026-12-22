import Mathlib

/-!
# Exponential sum of primes

Source: https://mathoverflow.net/questions/227809
Credit: @qpavyros

The average runs over the positive integers from 1 through N.
-/

namespace OMA.S_mo_227809

theorem main : ∀ α : ℝ, Irrational α →
    Filter.Tendsto
      (fun N : ℕ =>
        (∑ n ∈ Finset.Icc 1 N,
          (ArithmeticFunction.vonMangoldt n : ℂ) *
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (α : ℂ) * (n : ℂ))) /
          (N : ℂ))
      Filter.atTop (nhds (0 : ℂ)) := by
  sorry

end OMA.S_mo_227809
