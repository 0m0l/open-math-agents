import OMAStatements.S_mo_275026
import Mathlib

/-!
The integral of z from u to 1 is (1 - u^2)/2, so the expression equals
1/2 + u - 3u^2/2, and 2/3 minus it is (3/2)(u - 1/3)^2, which is nonnegative.
At u = 1/3 the value is exactly 2/3.
-/

theorem OMA.solution : type_of% @OMA.S_mo_275026.main := by
  constructor
  · intro u _ _
    rw [integral_id]
    nlinarith [sq_nonneg (u - 1/3)]
  · rw [integral_id]
    norm_num
