import OMAReductions.R_Erdos393_erdos_393_variants_infinitely_often_one_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos393_erdos_393_variants_infinitely_often_one_R1_H2_R1.H2 := by
  intro a b hab hc
  apply Nat.Coprime.mul_right
  · exact (Nat.coprime_sub_self_left hab.le).2 hc.symm
  · exact (Nat.coprime_self_sub_left hab.le).2 hc
