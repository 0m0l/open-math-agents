import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R1.H1 :=
  fun n p j hp hc =>
    (Nat.le_div_iff_mul_le (pow_pos hp j)).mpr (by nlinarith [Nat.div_add_mod n (p ^ j)])
