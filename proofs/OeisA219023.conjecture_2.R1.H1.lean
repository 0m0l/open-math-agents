import OMAReductions.R_OeisA219023_conjecture_2_R1
import Mathlib

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_OeisA219023_conjecture_2_R1.H1 := by
  intro n _ _
  refine (?_ : ∃ p ∈ [3881, 4091, 4337, 4861, 4909, 5107, 5279, 5351, 5393, 5399, 5801, 6121, 6373, 6427, 6449, 6571, 6577, 6581, 6709], _).imp fun _ => (·.2)
  interval_cases n <;> norm_num
