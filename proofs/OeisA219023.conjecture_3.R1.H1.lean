import OMAReductions.R_OeisA219023_conjecture_3_R1
import Mathlib

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_OeisA219023_conjecture_3_R1.H1 := by
  intro n _ _
  refine (?_ : ∃ p ∈ [7, 11, 13, 23, 29, 41, 61, 67, 227, 239, 271, 461, 577, 587, 599, 613, 773, 829, 911, 941, 991, 1061, 1367, 1481, 1621, 1669, 1709, 1753, 1789], _).imp fun _ => (·.2)
  interval_cases n <;> norm_num
