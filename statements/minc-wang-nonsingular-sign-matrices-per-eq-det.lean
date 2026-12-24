import Mathlib

/-!
# Existence of nonsingular sign matrices with equal absolute permanent and determinant

Source: https://yair-lavi.com/mincs-list/problem-7/ (Minc's list, Problem 7), in the yes/no form of
the Left to Solve problem statement (https://lefttosolve.com/p/minc-wang-nonsingular-sign-matrices-per-eq-det)

Posed by E. T. H. Wang in 1974; Problem 7 in Minc's 1978 book, reworded by Minc in 1987:
for what values of `n` do there exist nonsingular `n × n` `(1, -1)`-matrices `A` such that
`|per A| = |det A|`?

Here `A` has every entry `+1` or `-1`, `S_n` is the symmetric group of all permutations of
`{1, …, n}`, `per A = ∑_{σ ∈ S_n} ∏_{i=1}^n A_{i,σ(i)}` is the permanent of `A`,
`det A = ∑_{σ ∈ S_n} sgn(σ) ∏_{i=1}^n A_{i,σ(i)}` is its determinant (`sgn(σ) ∈ {+1, -1}` the sign
of the permutation), and `A` is nonsingular when `det A ≠ 0`. Kräuter and Seifter (1983), as reported
by Minc (1987), showed that no such matrix exists when `n ∈ {2, 3, 4}` or when `n = 2^k - 1` for an
integer `k ≥ 2`. Solutions are known for `n = 5, 6` (Kräuter and Seifter), for every `8 ≤ n ≤ 20`
except `n = 15` (Wanless 2005) and for every `21 ≤ n ≤ 30` (Lavi 2026); `n = 32` is the smallest
open order.

The question stated here (the Left to Solve formulation, which asks whether the known exclusions are
the only excluded orders): for every integer `n ≥ 5` that is not of the form `2^k - 1` for any
integer `k ≥ 3`, does there exist a nonsingular matrix `A ∈ {+1, -1}^{n × n}` (that is,
`det A ≠ 0`) satisfying `|per A| = |det A|`?

Conventions:
- A yes/no question: `main` states the affirmative, the proposition the question asks about. The
  source states no conjectured answer.
- `n` and `k` range over `ℕ`, with `5 ≤ n` and `3 ≤ k`. As `2 ^ k ≥ 8`, the natural subtraction
  `2 ^ k - 1` does not truncate.
- Matrices are `Matrix (Fin n) (Fin n) ℤ`, with rows and columns indexed by `0, …, n - 1` instead
  of `1, …, n`; every entry is `1` or `-1`.
- `per A` is Mathlib's `Matrix.permanent` and `det A` is Mathlib's `Matrix.det`. Mathlib sums
  `∏ i, A (σ i) i` (times `Equiv.Perm.sign σ` for the determinant), which is the source's formula
  for the transpose of `A`; the values agree (`Matrix.permanent_transpose`, `Matrix.det_transpose`).
- Nonsingular is `A.det ≠ 0` (for an integer matrix, the same as invertible over `ℚ` or `ℝ`), and
  `|·|` is the absolute value on `ℤ`.

Not stated here: the known nonexistence results (`n ∈ {2, 3, 4}`, and `n = 2^k - 1` with `k ≥ 2`)
and the trivial order `n = 1` (the matrix `(1)`), which complete the answer to Minc's for-what-`n`
question; the yes/no formulation asks only about the remaining orders `n ≥ 5`.

Credit: @cenyejinxi
-/

namespace OMA.S_minc_wang_nonsingular_sign_matrices_per_eq_det

theorem main :
    ∀ n : ℕ, 5 ≤ n → (¬ ∃ k : ℕ, 3 ≤ k ∧ n = 2 ^ k - 1) →
      ∃ A : Matrix (Fin n) (Fin n) ℤ,
        (∀ i j, A i j = 1 ∨ A i j = -1) ∧ A.det ≠ 0 ∧ |A.permanent| = |A.det| := by
  sorry

end OMA.S_minc_wang_nonsingular_sign_matrices_per_eq_det
