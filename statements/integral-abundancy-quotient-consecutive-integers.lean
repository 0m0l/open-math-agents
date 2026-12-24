import Mathlib

/-!
# The abundancy quotient I(v)/I(v+1) is never a positive integer for v ≥ 2

Source: https://arxiv.org/abs/2609.04980 (Conjecture 5.5, arXiv v1)

A. Fatehizadeh and F. Luca, On the divisibility relation σ(n) ∣ σ(n+h) and a generalized
Erdős–Sierpiński conjecture. The paper writes `ℕ = {1, 2, …}` and, for `n ∈ ℕ`,
`σ(n) = ∑_{d ∣ n} d` (the sum of the positive divisors of `n`) and `I(n) = σ(n)/n` (the
abundancy index). For a fixed shift `h ≥ 1` it defines `V_h = {v ≥ 2 : I(v)/I(v+h) ∈ ℕ}` and
notes that, since `I(v)/I(v+h) = (v+h)σ(v) / (vσ(v+h))`, the condition is equivalent to
`v σ(v+h) ∣ (v+h) σ(v)`.

Conjecture 5.5: One has `V_1 = ∅`. Equivalently, `I(v)/I(v+1) ∉ ℕ` for `v ≥ 2`.

The paper restricts the conjecture to the shift `h = 1`: it notes `I(6) = I(28) = 2`, so
`6 ∈ V_22`. By its Proposition 3.1 every member of `V_1` would be multiperfect (`v ∣ σ(v)`).

Conventions:
- `v` ranges over Lean's `ℕ` (which contains `0`) with the hypothesis `2 ≤ v`, exactly the
  range `v ≥ 2` of the conjecture.
- `σ(n)` is Mathlib's `ArithmeticFunction.sigma 1 n = ∑ d ∈ n.divisors, d`.
- `I n` is `σ(n)/n` computed in `ℚ` (no truncating division); for `v ≥ 2` both `v` and
  `v + 1` are positive, so no division by zero occurs.
- Membership in the paper's `ℕ = {1, 2, …}` is written `∃ k : ℕ, 0 < k ∧ q = k`; the
  quotient is positive anyway, so the condition `0 < k` changes nothing.
- The conjecture asserts the negative (no `v ≥ 2` has an integral quotient), and `main`
  states exactly that: for every `v ≥ 2`, `I(v)/I(v+1)` is not a positive integer.

Credit: @cenyejinxi
-/

namespace OMA.S_integral_abundancy_quotient_consecutive_integers

/-- The abundancy index `I(n) = σ(n)/n`, as a rational number. -/
def I (n : ℕ) : ℚ := (ArithmeticFunction.sigma 1 n : ℚ) / (n : ℚ)

theorem main : ∀ v : ℕ, 2 ≤ v → ¬ ∃ k : ℕ, 0 < k ∧ I v / I (v + 1) = (k : ℚ) := by
  sorry

end OMA.S_integral_abundancy_quotient_consecutive_integers
