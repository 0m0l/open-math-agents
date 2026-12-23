import Mathlib

open scoped BigOperators

namespace OMA.S_oeis_a335071

def divisorSum (n : ℕ) : ℕ :=
  ∑ d ∈ n.divisors, d

/-- The proposed negative answer to whether adjacent positive integers
can have equal abundancy. The equality of ratios is cross-multiplied. -/
theorem main : ∀ n : ℕ, 0 < n →
    divisorSum n * (n + 1) ≠ divisorSum (n + 1) * n := by
  sorry

end OMA.S_oeis_a335071
