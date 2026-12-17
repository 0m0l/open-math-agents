import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1
import Mathlib
open Polynomial BigOperators
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1.H3 := by
  intro n hn h10
  interval_cases n <;> norm_num [Finset.sum_range_succ, ascPochhammer_succ_eval, Nat.factorial_succ]
