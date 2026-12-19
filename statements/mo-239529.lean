import Mathlib

/-!
# Convexity of truncated expectation

E. Lee asks whether the expected number of successes in independent Bernoulli
trials, capped at their common total mean, is convex in the success probabilities.

Source: https://mathoverflow.net/questions/239529
Credit: @avatarneil
-/

namespace OMA.S_mo_239529

/-- If precisely the trials in S succeed, the capped count is min |S| k.
Independence gives the product of the individual outcome probabilities. -/
noncomputable def truncatedExpectation {n : ℕ} (k : ℕ) (x : Fin n → ℝ) : ℝ :=
  ∑ S : Finset (Fin n), (min S.card k : ℕ) *
    ∏ i : Fin n, if i ∈ S then x i else 1 - x i

theorem main : ∀ n k : ℕ, 0 < k → k ≤ n →
    ConvexOn ℝ {x : Fin n → ℝ | (∀ i, x i ∈ Set.Icc 0 1) ∧ ∑ i, x i = k}
      (truncatedExpectation k) := by
  sorry

end OMA.S_mo_239529
