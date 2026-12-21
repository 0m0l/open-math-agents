import Mathlib

/-!
# OEIS A305319: characteristic polynomials of a skew band matrix and irreducibility

Source: https://oeis.org/A305319
Credit: @synrize

A305319 (Gheorghe Coserea, 2018) is the triangle read by rows of the coefficients, in order of
decreasing exponents, of the characteristic polynomial `P_n(t)` of the `n x n` matrix
`M_n(i,j) = [(i+j > n) or (i+j) = n-1]`, `1 <= i, j <= n`.  Its data line starts

  1, 1, -1, 1, -1, -1, 1, -3, 1, 1, 1, -2, -4, 1, 1, ...

(the offset is 0, so row `n = 0` is the single coefficient `1` of `P_0 = 1`).  The entry records as
its only comment: Related to conjecture from entry A047211.

A047211 lists the numbers congruent to `2` or `4` modulo `5`, and records the conjecture (tested up
to `n = 177`) that these are exactly the `n` for which the characteristic polynomial of the matrix
with ones on the skew diagonal and below it and on the skew line two positions above it is
irreducible over the rationals.  With `1 <= i, j <= n` the skew diagonal is `i + j = n + 1`, the
entries below it satisfy `i + j > n + 1`, and the skew line two positions above it is
`i + j = n - 1`; so that matrix is `1` exactly when `i + j > n` (skew diagonal and below it) or
`i + j = n - 1` (the skew line two positions above it), which is the matrix `M_n` of A305319.
Hence the conjecture recorded by A305319 is:

  `P_n(t)` is irreducible over `ℚ` if and only if `n = 2` or `4` mod `5`.

Reading of the source (conventions made explicit):
* `M_n` is indexed by `Fin n`, i.e. by `0, ..., n-1`; for `0`-based `i, j` the `1`-based
  condition `i+j > n or i+j = n-1` becomes `i+j >= n-1 or i+j+3 = n`, which is the formula used
  in `M` below;
* `P_n = det(t I - M_n)` is the characteristic polynomial of A305319, formalised as `P` below;
* the claim is stated for `n >= 2`.  At `n = 1` the matrix is the `1 x 1` matrix `(1)`, so
  `P_1 = t - 1` is irreducible over `ℚ`, while `1 = 1 mod 5`; so `n = 1` is a genuine exception,
  and correspondingly the data line of A047211 starts with `2`.  The conjecture of A047211 is
  read with this range, and A047211's data line begins `2, 4, 7, 9, 12, 14, ...`, the numbers
  congruent to `2` or `4` modulo `5`.

Data check: with `M` and `P` as defined below, the coefficients of `P_n` (in decreasing exponents)
reproduce the triangle of A305319 for `n = 1, ..., 12`; for instance
`P_3 = t^3 - 3t^2 + t + 1` and
`P_7 = t^7 - 5t^6 - 4t^5 + 15t^4 + 5t^3 - 11t^2 - t + 1` (the entry's example), and the
recurrence `P_n = (2t + 3(-1)^n) P_(n-1) - (t^2 - 4) P_(n-2) - (2t + 3(-1)^n) P_(n-3) - P_(n-4)`
of the formula section holds for `n = 5, ..., 12`.  (At `n = 12` the example table of the entry
prints the coefficient `29` where the flattened data line and the definition give `129`.)
Direct factorization over `ℚ` confirms the equivalence for all `2 <= n <= 60`.
-/

namespace OMA.S_oeis_a305319

/-- The matrix `M_n` of A305319, with `0`-based indices `i, j : Fin n`: the entry at `(i, j)` is
`1` iff `i + j >= n - 1` (the skew diagonal and below it) or `i + j + 3 = n` (the skew line two
positions above it). -/
def M (n : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  fun i j => if n - 1 ≤ i.val + j.val ∨ i.val + j.val + 3 = n then 1 else 0

/-- `P_n`, the characteristic polynomial of the matrix `M_n` of A305319:
`P_n(t) = det(t I - M_n)`. -/
noncomputable def P (n : ℕ) : Polynomial ℚ := (M n).charpoly

/-- The conjecture of A305319 (which is the conjecture of A047211 for this matrix): `P_n` is
irreducible over `ℚ` if and only if `n` is `2` or `4` modulo `5`, for `n >= 2`. -/
theorem main : ∀ n : ℕ, 2 ≤ n → (Irreducible (P n) ↔ n % 5 = 2 ∨ n % 5 = 4) := by
  sorry

end OMA.S_oeis_a305319
