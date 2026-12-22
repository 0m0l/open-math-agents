import Mathlib

open scoped BigOperators

namespace OMA.S_oeis_a019952

noncomputable def target : ℝ := Real.sqrt (25 + 10 * Real.sqrt 5) / 5

/-- Digit n of A019952, whose index 1 gives the integer part. -/
noncomputable def digit (n : ℕ) : ℕ :=
  ⌊(10 : ℝ) ^ (n - 1) * target⌋₊ % 10

/-- The product conjecture with its displayed factors, and its stated
condition that the numerator and denominator add to the entry of A019952. -/
theorem main : ∃ a b : ℕ → ℕ,
    a 0 = 2 ∧ b 0 = 3 ∧ a 1 = 8 ∧ b 1 = 7 ∧
    a 2 = 12 ∧ b 2 = 13 ∧ a 3 = 18 ∧ b 3 = 17 ∧
    a 4 = 22 ∧ b 4 = 23 ∧ a 5 = 32 ∧ b 5 = 33 ∧
    (∀ n, Even (a n) ∧ Nat.dist (a n) (b n) = 1) ∧
    (∀ n ≥ 1, a n + b n = digit n) ∧
    Filter.Tendsto (fun N : ℕ => ∏ n ∈ Finset.range N, (a n : ℝ) / (b n : ℝ))
      Filter.atTop (nhds target) := by
  sorry

end OMA.S_oeis_a019952
