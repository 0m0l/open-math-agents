import Mathlib

/-!
# Classification of irreducible (g,K)-modules for other g than sl2

Source: https://math.stackexchange.com/questions/1817572
Credit: @yhay81

The question asks about classifying irreducible admissible `(𝔤, K)`-modules for
low-rank real semisimple Lie groups beyond `SL(2, ℝ)`, mentioning `Sp(2, ℝ)`
(parenthetically "symplectic group of rank 2"). The comment on the question
points out that `Sp(2, ℝ)` is the same as `SL(2, ℝ)` (under the matrix-size
convention where `Sp(2n, ℝ)` consists of `2n × 2n` symplectic matrices, whereas
the rank-`2` symplectic group is `Sp(4, ℝ)`).

This statement formalizes that `2 × 2` identification using Mathlib's
`Matrix.symplecticGroup (Fin 1) ℝ` and `Matrix.SpecialLinearGroup (Fin 2) ℝ`:
for every matrix `A : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ`, we have
`A ∈ Matrix.symplecticGroup (Fin 1) ℝ ↔ A.det = 1`, and moreover reindexing
along `finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2` yields a multiplicative group
isomorphism `Matrix.symplecticGroup (Fin 1) ℝ ≃* Matrix.SpecialLinearGroup (Fin 2) ℝ`.

Not stated here: the classification of irreducible `(𝔤, K)`-modules for
`SL(2, ℝ)` or `Sp(4, ℝ)`, Harish-Chandra's admissibility/subquotient theorems,
or the reference request.
-/

namespace OMA.S_mse_1817572

theorem main :
    (∀ A : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ,
      A ∈ Matrix.symplecticGroup (Fin 1) ℝ ↔ A.det = 1) ∧
    ∃ e : Matrix.symplecticGroup (Fin 1) ℝ ≃* Matrix.SpecialLinearGroup (Fin 2) ℝ,
      ∀ (g : Matrix.symplecticGroup (Fin 1) ℝ) (i j : Fin 1 ⊕ Fin 1),
        (e g : Matrix (Fin 2) (Fin 2) ℝ) (finSumFinEquiv i) (finSumFinEquiv j) =
          (g : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) i j := by
  sorry

end OMA.S_mse_1817572
