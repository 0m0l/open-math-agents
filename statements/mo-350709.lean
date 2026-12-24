import Mathlib

/-!
# Statement for `mo-350709`: Eigenvector-eigenvalue identity for projected diagonal matrices

Source: https://mathoverflow.net/questions/350709

Let `n ≥ 2`, `A = Matrix.diagonal lam` (`lam : Fin n → ℝ`), `w : Fin n → ℝ` a unit vector
(`dotProduct w w = 1`), `P = 1 - Matrix.vecMulVec w w` the orthogonal projection onto the
hyperplane `w^⊥`, and `B = P * A * P`. Let `mu : Fin (n - 1) → ℝ` and
`v : Fin (n - 1) → Fin n → ℝ` be an orthonormal eigenbasis of `B` on `w^⊥`
(so `dotProduct w (v j) = 0`, `dotProduct (v j) (v k) = if j = k then 1 else 0`, and
`B.mulVec (v j) = mu j • v j`).

Then the squared inner products `⟨e_i, v_j⟩^2 = (v j i)^2` satisfy the exact universal
polynomial identity in terms of the eigenvalues `lam` of `A` and `mu` of `B`:
`(v j i)^2 * (∏ r ≠ i, (lam i - lam r)) * (∏ k ≠ j, (mu j - mu k))`
`  = (∏ k ≠ j, (lam i - mu k)) * (∏ r ≠ i, (mu j - lam r))`.

In particular, whenever `lam` and `mu` are simple (injective), `⟨e_i, v_j⟩^2` is completely
and explicitly determined by the eigenvalues `lam` and `mu` alone.
-/

open Matrix Finset

namespace OMA.S_mo_350709

theorem main :
    ∀ (n : ℕ), 2 ≤ n →
    ∀ (lam : Fin n → ℝ) (w : Fin n → ℝ),
      dotProduct w w = 1 →
    ∀ (mu : Fin (n - 1) → ℝ) (v : Fin (n - 1) → Fin n → ℝ),
      (∀ j : Fin (n - 1), dotProduct w (v j) = 0) →
      (∀ j k : Fin (n - 1), dotProduct (v j) (v k) = if j = k then 1 else 0) →
      (∀ j : Fin (n - 1),
        ((1 - Matrix.vecMulVec w w) * Matrix.diagonal lam * (1 - Matrix.vecMulVec w w)).mulVec
          (v j) = mu j • v j) →
      ∀ (i : Fin n) (j : Fin (n - 1)),
        (v j i) ^ 2 *
            (∏ r ∈ Finset.univ.erase i, (lam i - lam r)) *
            (∏ k ∈ Finset.univ.erase j, (mu j - mu k)) =
          (∏ k ∈ Finset.univ.erase j, (lam i - mu k)) *
            (∏ r ∈ Finset.univ.erase i, (mu j - lam r)) := by
  sorry

end OMA.S_mo_350709
