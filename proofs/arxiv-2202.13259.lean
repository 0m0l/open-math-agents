import OMAStatements.S_arxiv_2202_13259
import Mathlib

open scoped Matrix Kronecker

theorem OMA.solution : type_of% @OMA.S_arxiv_2202_13259.main := by
  intro V W _ _ _ _ _ _ k ⟨U₁, hU₁, h₁⟩ ⟨U₂, hU₂, h₂⟩
  refine ⟨fun i => Matrix.kroneckerMap (· * ·) (U₁ i) (U₂ i), fun i => ?_, fun i j hij a b => ?_⟩
  · exact Matrix.kronecker_mem_unitary (hU₁ i) (hU₂ i)
  · have e : (Matrix.kroneckerMap (· * ·) (U₁ i) (U₂ i))ᴴ * Matrix.kroneckerMap (· * ·) (U₁ j) (U₂ j)
        = Matrix.kroneckerMap (· * ·) ((U₁ i)ᴴ * U₁ j) ((U₂ i)ᴴ * U₂ j) := by
      rw [Matrix.conjTranspose_kronecker, Matrix.mul_kronecker_mul]
    simp only [e, Matrix.kroneckerMap_apply, norm_mul, h₁ i j hij, h₂ i j hij, Fintype.card_prod, Nat.cast_mul]
    rw [Real.sqrt_mul (Nat.cast_nonneg _), one_div_mul_one_div]
