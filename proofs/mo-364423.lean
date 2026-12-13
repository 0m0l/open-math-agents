import OMAStatements.S_mo_364423
import Mathlib

/-!
(A x) . (A y) = ((A x) A) . y, and (A x) A = x Aᵀ A = x, since Aᵀ A = 1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_364423.main := by
  intro n A hA x y
  rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul, hA,
    Matrix.vecMul_one]
