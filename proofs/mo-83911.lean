import OMAStatements.S_mo_83911
import Mathlib

-- For a 2 by 2 matrix M, adj M = tr(M) I - M, so adj is an involution, adj diag(1,0) = diag(0,1),
-- and (X - M)(X - adj M) = X^2 - tr(M) X + det(M), which is the characteristic polynomial.
-- Credit: @t1c1
-- Author: Thomas Ciszek

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_83911.main := by
  intro K _ _
  refine ⟨fun M => by rw [Matrix.adjugate_adjugate _ (by simp)]; simp,
    ⟨!![1, 0; 0, 0], fun h => by simpa [Matrix.adjugate_fin_two_of] using congrFun₂ h 0 0⟩, fun M => ?_⟩
  have hsum : M + M.adjugate = M.trace • 1 := by
    rw [Matrix.adjugate_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.trace_fin_two, add_comm]
  have key : (X - C M) * (X - C M.adjugate) = X ^ 2 - C (M + M.adjugate) * X + C (M * M.adjugate) := by
    rw [sub_mul, mul_sub, mul_sub, X_mul_C, C_add, C_mul, add_mul, pow_two]
    abel
  rw [key, hsum, Matrix.mul_adjugate, Matrix.charpoly_fin_two]
  simp [Algebra.algebraMap_eq_smul_one]
