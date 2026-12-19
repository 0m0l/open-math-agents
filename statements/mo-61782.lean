import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Real.Basic

/-!
# what is the largest gap between rank and approximate rank

Source: https://mathoverflow.net/questions/61782 (Penghui Yao, 15 April 2011).
Credit: @yhay81

The `ε`-approximation rank of a real matrix `M` is the minimum rank of a real matrix `A`
that differs from `M` by at most `ε` in each entry. The question asks, for `±1` matrices
(sign matrices of functions `X × Y → {1, -1}`), how large the gap between the rank and the
approximation rank can be.

A comment on the question settles the smallest case: if a `±1` matrix `M` has rank `2`, then
for every `ε < 1` its `ε`-approximation rank is `2`. The argument given there: `M` has a
`2 × 2` submatrix of rank `2`, and every `2 × 2` matrix that differs from it by less than `1`
in each entry still has rank `2`. That claim is stated here, with `0 ≤ ε` so that the set of
admissible matrices `A` is nonempty: every admissible `A` has rank at least `2`, and some
admissible `A` has rank exactly `2`, so the minimum is `2`.

Not stated here: the general question about the largest possible gap between rank and
approximation rank, which the source leaves open.
-/

namespace OMA.S_mo_61782

/-- A `±1` matrix of rank `2` has `ε`-approximation rank `2` for every `0 ≤ ε < 1`. -/
theorem main :
    ∀ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ), (∀ i j, M i j = 1 ∨ M i j = -1) →
      M.rank = 2 → ∀ ε : ℝ, 0 ≤ ε → ε < 1 →
        (∀ A : Matrix (Fin m) (Fin n) ℝ, (∀ i j, |A i j - M i j| ≤ ε) → 2 ≤ A.rank) ∧
          ∃ A : Matrix (Fin m) (Fin n) ℝ, (∀ i j, |A i j - M i j| ≤ ε) ∧ A.rank = 2 := by
  sorry

end OMA.S_mo_61782
