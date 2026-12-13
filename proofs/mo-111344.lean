import OMAStatements.S_mo_111344
import Mathlib

/-!
The determinant is multiplicative and invariant under transposition, so
det (Aᵀ A) = det A * det A = (det A)^2, and a square is nonzero iff its base is.
-/

theorem OMA.solution : type_of% @OMA.S_mo_111344.main := by
  intro n A
  have h : (A.transpose * A).det = A.det ^ 2 := by
    rw [Matrix.det_mul, Matrix.det_transpose, sq]
  exact ⟨h, by rw [h]; exact pow_ne_zero_iff two_ne_zero⟩
