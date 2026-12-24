import OMAReductions.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R3_H2_R1
import Mathlib

-- Credit: @theSoenke
open private q0 from OMAReductions.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R3_H2_R1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R3_H2_R1.H3 := by
  unfold OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R3_H2_R1.H3
  and_intros
  all_goals decide +kernel
