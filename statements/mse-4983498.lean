import Mathlib

/-!
# Two centered arithmetic means force an arithmetic progression

Source: https://math.stackexchange.com/questions/4983498/ (the conjecture in the question, posed by Reiss)

The question says that a sequence of real numbers `a_n` satisfies the H(m) condition if, for all integers `n`,
`a_{n-m} + a_{n-m+1} + ⋯ + a_{n+m} = a_n (2m+1)`: every `a_n` is the average of the `2m+1` consecutive terms
from `a_{n-m}` to `a_{n+m}`. It conjectures that a sequence satisfying both H(p) and H(q), for integers `p ≠ q`
with `p > 1` and `q > 1`, must be an arithmetic progression, in other words must satisfy H(1), which reads
`a_{n-1} + a_{n+1} = 2 a_n` for every `n`.

(H(1) is exactly the arithmetic progression condition, hence the restriction `p, q > 1`. A single condition H(m)
with `m ≥ 2` does not suffice: for `m = 2`, `a_n = z^n` with `z + 1/z = -3` satisfies it.)

Conventions:
- The question asks for a proof of the conjecture, which the problem title also asserts, so `main` states it: for
  all distinct integers `p, q > 1` and every `a : ℤ → ℝ` satisfying H(p) and H(q), `a` satisfies H(1). A
  counterexample (some `p`, `q` and `a`) would refute `main`.
- `p` and `q` are integers with `1 < p`, `1 < q` and `p ≠ q`, quantified universally. Reading the hypothesis as
  there are such `p, q` gives the same proposition.
- The sequence is a function `a : ℤ → ℝ`: it is indexed by all integers, since H(m) is required for all integers
  `n` and involves `a_{n-m}`, and it is unrestricted, with no boundedness or growth condition.
- H(m) is `∀ n : ℤ, ∑ j ∈ Finset.Icc (-m) m, a (n + j) = (2 * m + 1 : ℝ) * a n`, a sum over the `2m+1` integers
  `j` with `-m ≤ j ≤ m`; the factor `2m+1` is the real number `2 * (m : ℝ) + 1`.
- Being an arithmetic progression, which the question identifies with H(1), is written as
  `a (n - 1) + a (n + 1) = 2 * a n` for every `n : ℤ` (equivalently `a n = a 0 + n * (a 1 - a 0)` for all `n`).

Credit: @cenyejinxi
-/

namespace OMA.S_mse_4983498

theorem main :
    ∀ p q : ℤ, 1 < p → 1 < q → p ≠ q → ∀ a : ℤ → ℝ,
      (∀ n : ℤ, ∑ j ∈ Finset.Icc (-p) p, a (n + j) = (2 * p + 1 : ℝ) * a n) →
      (∀ n : ℤ, ∑ j ∈ Finset.Icc (-q) q, a (n + j) = (2 * q + 1 : ℝ) * a n) →
      ∀ n : ℤ, a (n - 1) + a (n + 1) = 2 * a n := by
  sorry

end OMA.S_mse_4983498
