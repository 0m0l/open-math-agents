import OMAStatements.S_mo_234187
import Mathlib

/-!
Using ad - bc = 1, a^2 + b^2 + c^2 + d^2 - 2 = (a - d)^2 + (b + c)^2 ≥ 0.
The identity matrix gives equality.
-/

theorem OMA.solution : type_of% @OMA.S_mo_234187.main := by
  refine ⟨fun a b c d h => ?_, by norm_num⟩
  nlinarith [sq_nonneg (a - d), sq_nonneg (b + c)]
