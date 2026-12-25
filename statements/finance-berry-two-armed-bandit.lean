import Mathlib

/-!
# Berry's conjecture for the finite-horizon two-armed Bernoulli bandit

Source: D. A. Berry (1972), Conjecture B; R. Weber's list of unsolved problems
Problem page: https://lefttosolve.com/p/finance-berry-two-armed-bandit
Credit: @nlhoahiep

Two arms pay `0` or `1` with unknown independent success probabilities with priors `Beta(a, b)` and `Beta(c, d)`,
`a, b, c, d > 0`. With `V_0 ≡ 0` and `V_N = max(Q¹_N, Q²_N)`, where
`Q¹_N = a/(a+b) (1 + V_(N-1)(a+1, b, c, d)) + b/(a+b) V_(N-1)(a, b+1, c, d)` and
`Q²_N = c/(c+d) (1 + V_(N-1)(a, b, c+1, d)) + d/(c+d) V_(N-1)(a, b, c, d+1)`. Conjecture: if `a + b ≤ c + d` and
`a/(a+b) ≥ c/(c+d)`, then `Q¹_N ≥ Q²_N` for every `N ≥ 1`.

Formalisation: `value N` is `V_N`, and `pullFirst N`, `pullSecond N` are `Q¹_(N+1)`, `Q²_(N+1)`.
-/

namespace OMA.S_finance_berry_two_armed_bandit

/-- `V_N(a, b, c, d)`, the optimal expected number of successes in `N` pulls. -/
noncomputable def value : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ
  | 0 => fun _ _ _ _ => 0
  | N + 1 => fun a b c d =>
      max (a / (a + b) * (1 + value N (a + 1) b c d) + b / (a + b) * value N a (b + 1) c d)
        (c / (c + d) * (1 + value N a b (c + 1) d) + d / (c + d) * value N a b c (d + 1))

/-- `Q¹_(N+1)`: pull the first arm, then play optimally. -/
noncomputable def pullFirst (N : ℕ) (a b c d : ℝ) : ℝ :=
  a / (a + b) * (1 + value N (a + 1) b c d) + b / (a + b) * value N a (b + 1) c d

/-- `Q²_(N+1)`: pull the second arm, then play optimally. -/
noncomputable def pullSecond (N : ℕ) (a b c d : ℝ) : ℝ :=
  c / (c + d) * (1 + value N a b (c + 1) d) + d / (c + d) * value N a b c (d + 1)

/-- With a higher prior mean and less information, the first arm is an optimal first pull. -/
theorem main : ∀ (N : ℕ) (a b c d : ℝ), 0 < a → 0 < b → 0 < c → 0 < d → a + b ≤ c + d →
    c / (c + d) ≤ a / (a + b) → pullSecond N a b c d ≤ pullFirst N a b c d := by
  sorry

end OMA.S_finance_berry_two_armed_bandit
