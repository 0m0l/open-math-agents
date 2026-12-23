import OMAReductions.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R3_H2_R1_H1_R1
import Mathlib

-- Credit: @theSoenke

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R3_H2_R1_H1_R1.H4 := by
  and_intros <;> decide +kernel
