import OMAReductions.R_erdos_634_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_erdos_634_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n _ _ h
  have := h (n / n.gcd (30 ^ 7)).minFac
  interval_cases n <;> norm_num at this <;> norm_num
