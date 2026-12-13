import Mathlib

open scoped BigOperators

namespace OMA.S_arxiv_2312_15656

/-- Source: https://arxiv.org/html/2312.15656v1#S2.Thmlem6, Lemma 2.6.
The printed discrete Grönwall bound is false for unrestricted positive time steps:
the forcing sum in the conclusion is missing the factor τ. -/
theorem main : ∀ (τ : ℝ) (y α β : ℕ → ℝ), 0 < τ →
    (∀ n : ℕ, 1 ≤ n → 0 ≤ y n ∧ 0 ≤ α n ∧ 0 ≤ β n) →
    (∀ n : ℕ, (y (n + 1) - y n) / τ ≤ α n * y n + β n) →
    ∀ m : ℕ, 1 ≤ m →
      y m ≤ Real.exp (τ * ∑ n ∈ Finset.range m, α n) *
        (y 0 + ∑ k ∈ Finset.range m, β k) := by
  sorry

end OMA.S_arxiv_2312_15656
