import OMAStatements.S_mo_387097
import Mathlib

/-!
The trace of AᵀA is the sum of the squares of the entries of A:
4 + 4 + 3/16 + 2 = 10 + 3/16, while the right-hand side is 1 + 4 + 8 = 13.
-/

theorem OMA.solution : type_of% @OMA.S_mo_387097.main := by
  intro A h
  have h3 := Real.mul_self_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  norm_num [A, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_succ] at h
  nlinarith [h3]
