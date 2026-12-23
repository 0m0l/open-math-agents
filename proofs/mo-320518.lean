import OMAStatements.S_mo_320518
import Mathlib
-- Credit: @pankajarm

open scoped Matrix

theorem OMA.solution : type_of% @OMA.S_mo_320518.main := by
  intro R _ n A J hA B
  have hJJ : J * J = -1 := Matrix.J_squared (Fin n) R
  have hJt : Jᵀ = -J := Matrix.J_transpose (Fin n) R
  have hBA : B * A = 1 := by
    show -J * Aᵀ * J * A = 1
    calc -J * Aᵀ * J * A = -J * (Aᵀ * J * A) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hA, Matrix.neg_mul, hJJ, neg_neg]
  have hAB : A * B = 1 := mul_eq_one_comm.mp hBA
  have hdet : IsUnit A.det := Matrix.isUnit_det_of_left_inverse hBA
  have hAJAt : A * J * Aᵀ = J := by
    have h1 : A * (-J * Aᵀ * J) = 1 := hAB
    have h2 : A * J * Aᵀ * J = -1 := by
      calc A * J * Aᵀ * J = -(A * (-J * Aᵀ * J)) := by
              simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
        _ = -1 := by rw [h1]
    calc A * J * Aᵀ = A * J * Aᵀ * (J * -J) := by
            rw [Matrix.mul_neg, hJJ, neg_neg, Matrix.mul_one]
      _ = (A * J * Aᵀ * J) * -J := by simp only [Matrix.mul_assoc]
      _ = J := by rw [h2, Matrix.neg_mul, Matrix.one_mul, neg_neg]
  refine ⟨hdet, hBA, hAB, hAJAt, ?_⟩
  show (-J * Aᵀ * J)ᵀ * J * (-J * Aᵀ * J) = J
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_neg, Matrix.transpose_transpose, hJt]
  calc _ = J * (A * (J * J * J) * Aᵀ) * J := by
        simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
    _ = J := by
        rw [hJJ, Matrix.neg_mul, Matrix.one_mul, Matrix.mul_neg, Matrix.neg_mul, hAJAt,
          Matrix.mul_neg, neg_mul, hJJ, neg_mul, one_mul, neg_neg]
