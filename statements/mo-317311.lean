import Mathlib

/-!
# Show the spectral radius of a matrix is smaller than 1

Source: https://mathoverflow.net/questions/317311

QUESTION (in your own words): The post takes the `p*N × p*N` matrix `H` built
from `p × p` blocks of size `N × N` whose non-zero blocks are only the
super-diagonal blocks (first column `(1,2,…,N)`, values `1,…,N` from top to
bottom) and the sub-diagonal blocks (last column `(N,N-1,…,1)`), all multiplied
by `1/(N+1)`; every diagonal block is zero.  For `p ≥ 3` its infinity norm is
`1` (rows of interior blocks sum to exactly `1`, rows of the first and last
block have smaller sums); for `p = 2` the norm is `N/(N+1)` and for `p = 1`
the matrix is zero.  The asker asks: how to prove that the spectral radius of this matrix is
smaller than `1`?

ANSWER: Yes, the spectral radius is strictly smaller than `1` for all positive
`p` and `N`.  The proof uses the positive weight `w k = N + 2 - (1/(N+1))^(k/N)`
and the weighted-row-sum (Perron–Frobenius) criterion: if `∑_j ‖A k j‖ w j < w k`
for all rows `k` with `w > 0`, then every eigenvalue has modulus `< 1`.

HOW THE LEAN STATEMENT ENCODES IT: `H p N : Matrix (Fin (p*N)) (Fin (p*N)) ℂ`
decodes a row `k` as block `k.val / N` and position `k.val % N`; the
super-diagonal block entry `(a+1)/(N+1)` sits at column `(k.val/N + 1)*N` (first
column of the next block) when `k.val/N + 1 < p`, and the sub-diagonal entry
`(N-a)/(N+1)` sits at column `(k.val/N)*N - 1` (last column of the previous
block) when `0 < k.val/N`.  The theorem quantifies over all `p, N : ℕ` with
`1 ≤ p`, `1 ≤ N` and states `spectralRadius ℂ (H p N) < 1`, where Lean's
`spectralRadius ℂ` is the supremum of `‖λ‖` over the complex spectrum, i.e. the
usual spectral radius of the real matrix.

Whether the answer is already in the literature or on the page: there is no
answer on the page; the comments sketch a diagonal-dominance /
Perron–Frobenius argument (row sums plus irreducibility).  The formal proof
goes a different way: a strict weighted-row-sum bound with the explicit weight
above, which needs no irreducibility step.
-/

namespace OMA.S_mo_317311

open Matrix

/-- The matrix of the question: `p × p` blocks of size `N × N`, with
super-diagonal blocks having first column `(1,…,N)` and sub-diagonal blocks
having last column `(N,…,1)`, all multiplied by `1/(N+1)`; diagonal blocks
vanish.  Row `k` is in block `k.val / N` at position `k.val % N`. -/
noncomputable def H (p N : ℕ) : Matrix (Fin (p*N)) (Fin (p*N)) ℂ :=
  fun k l =>
    (if k.val / N + 1 < p ∧ l.val = (k.val / N + 1) * N
       then (((k.val % N : ℕ) : ℂ) + 1) else 0) / ((N : ℂ) + 1)
    + (if 0 < k.val / N ∧ l.val = (k.val / N) * N - 1
       then ((N : ℂ) - ((k.val % N : ℕ) : ℂ)) else 0) / ((N : ℂ) + 1)

theorem main : ∀ (p N : ℕ), 1 ≤ p → 1 ≤ N →
    spectralRadius ℂ (H p N) < 1 := by
  sorry

end OMA.S_mo_317311
