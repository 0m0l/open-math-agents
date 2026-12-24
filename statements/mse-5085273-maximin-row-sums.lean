import Mathlib

/-!
# Subadditivity of maximum minimum row sums in symmetric matrices

Source: https://math.stackexchange.com/questions/5085273/an-elementary-inequality-involving-minimum-and-maximum (the question)

Suppose `m`, `n` are positive integers and `(a_ij)`, `0 ≤ i, j ≤ m + n`, is a real symmetric matrix
with `a_ii = 0` for `0 ≤ i ≤ m + n`. For a positive integer `k ≤ m + n` define
`w_k = max_{E ⊂ {0, 1, …, m + n}, |E| = k + 1} min_{j ∈ E} ∑_{i ∈ E} a_ij`.
Is it true that `w_{m+n} ≤ w_m + w_n` always holds?
The author proves the case `n = 1` (almost obvious) and the case `m = n = 2` (by brute force),
and conjectures that the inequality holds.

Conventions:
- The yes/no question is stated as the proposition it asks about, the affirmative answer, which
  the author conjectures: `main` claims the inequality for all `m`, `n` and all such matrices.
- `m n : ℕ` with `0 < m` and `0 < n` (positive integers, as in the source).
- The index set `{0, 1, …, m + n}` is `Fin (m + n + 1)`, and the matrix is
  `a : Matrix (Fin (m + n + 1)) (Fin (m + n + 1)) ℝ`. Real symmetric is Mathlib's `Matrix.IsSymm`
  (`aᵀ = a`); zero diagonal is `∀ i, a i i = 0`.
- `E ⊂ {0, …, m + n}` in the source must allow `E` to be the whole index set (for `w_{m+n}`,
  `|E| = m + n + 1`), so `E` ranges over all subsets, `E : Finset (Fin (m + n + 1))` with
  `E.card = k + 1`. The same matrix `a` of size `m + n + 1` is used for `w_m`, `w_n` and `w_{m+n}`.
- The inner sum is `∑ i ∈ E, a i j`, exactly as written in the source (the sum over `E` of column
  `j`, equal to the row sum by symmetry); the diagonal term `a j j = 0` is included.
- `w a k` is defined below for every size `N` and every `k : ℕ` as `⨆` over the subsets `E` with
  `E.card = k + 1` of `⨅` over the elements `j` of `E`. `main` only uses `k = m`, `n` and `m + n`,
  positive integers at most `m + n`, as in the source. For these both index types are finite and
  nonempty (`k + 1 ≤ m + n + 1`, and `E.card = k + 1 ≥ 1`), so `⨆` and `⨅` are the maximum and the
  minimum the source writes; the junk value `0` of `⨆` and `⨅` on an empty family never arises.

Not stated here: the motivation (the limit in formula (1.15) of Siciak's paper Some applications
of the method of extremal points, which by the author's computation exists iff `w_m / m`
converges) and the special cases the author proves (`n = 1`, `m = n = 2`).

Credit: @cenyejinxi
-/

namespace OMA.S_mse_5085273_maximin_row_sums

/-- `w a k = max_{E ⊆ {0, …, N - 1}, |E| = k + 1} min_{j ∈ E} ∑_{i ∈ E} a i j`: the maximum, over
the sets `E` of exactly `k + 1` indices, of the least column sum of the principal submatrix of `a`
on `E`. -/
noncomputable def w {N : ℕ} (a : Matrix (Fin N) (Fin N) ℝ) (k : ℕ) : ℝ :=
  ⨆ E : {E : Finset (Fin N) // E.card = k + 1}, ⨅ j : E.1, ∑ i ∈ E.1, a i j

theorem main :
    ∀ m n : ℕ, 0 < m → 0 < n →
      ∀ a : Matrix (Fin (m + n + 1)) (Fin (m + n + 1)) ℝ, a.IsSymm → (∀ i, a i i = 0) →
        w a (m + n) ≤ w a m + w a n := by
  sorry

end OMA.S_mse_5085273_maximin_row_sums
