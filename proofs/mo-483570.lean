import OMAStatements.S_mo_483570
import Mathlib

open OMA.S_mo_483570 in
theorem OMA.solution : type_of% @OMA.S_mo_483570.main := by
  intro R V n d _ _ _ _ _ _ u v c A
  refine ⟨fun i j => Matrix.mul_apply, ?_, ?_⟩
  · simp [Matrix.trace, Matrix.mul_apply]
  · simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, A, curvature]
    simp only [Finset.sum_mul]
    simp only [Finset.mul_sum, smul_mul_smul_comm]
