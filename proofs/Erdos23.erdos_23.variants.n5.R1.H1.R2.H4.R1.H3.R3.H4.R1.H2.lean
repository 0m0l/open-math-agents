import OMAReductions.R_Erdos23_erdos_23_variants_n5_R1_H1_R2_H4_R1_H3_R3_H4_R1
import Mathlib

-- Credit: @theSoenke

open OMA.R_Erdos23_erdos_23_variants_n5_R1_H1_R2_H4_R1_H3_R3_H4_R1 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos23_erdos_23_variants_n5_R1_H1_R2_H4_R1_H3_R3_H4_R1.H2 :=
  by refine' ⟨_, _, _, _, _, _, _, _, _, _, (ndB_sound 42799 _ 0 (· ≥ 0) _).1, all_chunk _ _ 0 2520 _ _, _, _, _, _, _, _⟩ <;> decide +kernel
