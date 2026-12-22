import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1_H2_R1
-- adapted from proofs/Erdos396.erdos_396.R1.H2.R1.H2.R2.H2.R2.H1.R3.H2.R1.H1.lean by @weed1231
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1_H2_R1.H1 :=
  fun p n j hp _ h => Nat.le_log_of_pow_le hp.one_lt (by have := Nat.mod_le n (p ^ j); omega)
