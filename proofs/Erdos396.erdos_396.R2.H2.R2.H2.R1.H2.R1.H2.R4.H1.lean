import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R4

-- Step Erdos396.erdos_396.R2.H2.R2.H2.R1.H2.R1.H2.R4.H1: hypothesis H1 of reduction Erdos396.erdos_396.R2.H2.R2.H2.R1.H2.R1.H2.R4
-- Credit: @derek1403

/-!
The reduction file already proves this hypothesis as `small_prime_estimate`
(the uniform low-prime sieve estimate); the step applies that theorem.
-/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R4.H1 :=
  OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R4.small_prime_estimate
