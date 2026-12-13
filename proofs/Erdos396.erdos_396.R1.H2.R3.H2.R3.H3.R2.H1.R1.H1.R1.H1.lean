import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R2_H1_R1_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R2_H1_R1_H1_R1.H1 :=
  fun n p i h _ ⟨c, k⟩ => by
    rw [show n = i + p * c by omega, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]

-- retrigger check post-merge
