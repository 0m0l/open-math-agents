import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R2_H2_R1.H2 := by
  intro B p d hd h
  by_contra hB
  push_neg at hB
  have h1 : p * (p + d) < 2 * p ^ 2 := by nlinarith
  have h2 : p ^ 2 ≤ B ^ 2 := Nat.pow_le_pow_left hB 2
  omega
