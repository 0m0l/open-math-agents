import OMAReductions.R_oeis_a059958_R1_H2_R1_H1_R1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a059958_R1_H2_R1_H1_R1.H4 := by
  change _ ∧ _
  repeat' apply And.intro
  all_goals decide +kernel
