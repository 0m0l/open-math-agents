import OMAReductions.R_OeisA219023_conjecture_4_R1_H2_R1
import Mathlib

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_OeisA219023_conjecture_4_R1_H2_R1.H1 := by
  intro n _ _
  refine (?_ : ∃ p ∈ [21121, 23117, 24179, 24889, 25703, 25741, 30113, 32141, 33871, 34759, 35419, 36109], _).imp fun _ => (·.2)
  interval_cases n <;> norm_num
