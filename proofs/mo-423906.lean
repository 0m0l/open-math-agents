import OMAStatements.S_mo_423906
import Mathlib

/-!
The diagonal entry j of Xᵀ X is ∑ i, X i j * X i j, so the trace is the sum of the squares of
the entries, which is nonnegative.
-/

theorem OMA.solution : type_of% @OMA.S_mo_423906.main := by
  intro n d X
  have h : (X.transpose * X).trace = ∑ j, ∑ i, (X i j) ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]
  refine ⟨h, ?_⟩
  rw [h]
  exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => sq_nonneg (X i j)
