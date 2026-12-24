import OMAReductions.R_mse_1426354_R1

-- Reduction mse-1426354.R1.H2.R1 of step mse-1426354.R1.H2
-- Credit: @green1052

/-!
# Step R1.H2: the finite range and the abundant numbers

`OMA.R_mse_1426354_R1.H2` says that `σ n ≤ upperBound n` for every `n ≥ 1` with `n ≤ 5040` or
`2 * n < σ n`. The two cases of the hypothesis are independent, so it splits into

* `H1`: the finite range `1 ≤ n ≤ 5040`, where `upperBound n` is the Lagarias expression
  `H n + exp (H n) * log (H n)`. A finite check.
* `H2`: the abundant numbers `2 * n < σ n`, the open core (beyond `5040` this is a bound of
  Lagarias–Robin strength).

`main` is the case split on the disjunction.
-/

namespace OMA.R_mse_1426354_R1_H2_R1

open OMA.S_mse_1426354

/-- The finite range: for `1 ≤ n ≤ 5040`, `σ n ≤ upperBound n`. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 5040 → (ArithmeticFunction.sigma 1 n : ℝ) ≤ upperBound n

/-- The abundant numbers: for `1 ≤ n` with `2 * n < σ n`, `σ n ≤ upperBound n`. -/
def H2 : Prop := ∀ n : ℕ, 1 ≤ n → 2 * n < ArithmeticFunction.sigma 1 n →
  (ArithmeticFunction.sigma 1 n : ℝ) ≤ upperBound n

theorem main : H1 → H2 → OMA.R_mse_1426354_R1.H2 := by
  intro h1 h2 n hn hcase
  rcases hcase with h | h
  · exact h1 n hn h
  · exact h2 n hn h

end OMA.R_mse_1426354_R1_H2_R1
