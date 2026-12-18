import Mathlib

/-!
# Factoring a positive semidefinite matrix into binary matrices

Source: https://mathoverflow.net/questions/299771
Credit: @yhay81

The question observes `Y = A X`, where `X` is a standard Gaussian vector with i.i.d. entries
and `A` is a matrix with entries `0` or `1` (the `j`-th entry of row `i` says whether `X_j`
is part of `Y_i`), and asks whether `A` can be recovered from the covariance
`E[Y Yᵀ] = A Aᵀ`. In the comments the asker states that the bipartite graph is unique up to
relabelling the `X` variables, and that the sizes of `X` and `Y` are known. That uniqueness
claim is stated here: two `0/1` matrices of the same size with the same `A Aᵀ` differ only by
a permutation of the columns.

Not stated here: the algorithmic part of the question (whether `A` can be found efficiently,
or approximately from an empirical covariance) and the informal sparsity assumption.
-/

namespace OMA.S_mo_299771

theorem main :
    ∀ (k n : ℕ) (A B : Matrix (Fin k) (Fin n) ℕ),
      (∀ i j, A i j ≤ 1) → (∀ i j, B i j ≤ 1) →
        A * A.transpose = B * B.transpose →
          ∃ σ : Equiv.Perm (Fin n), ∀ i j, B i j = A i (σ j) := by
  sorry

end OMA.S_mo_299771
