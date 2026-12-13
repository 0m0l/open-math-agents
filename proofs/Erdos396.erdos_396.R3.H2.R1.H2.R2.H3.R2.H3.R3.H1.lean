import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R2_H3_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R2_H3_R3.H1 := by
  intro k t p hp ht hpk
  have h1 : p ∣ (k + 1).factorial := hp.dvd_factorial.mpr hpk
  have h2 : p ^ (k + 1) ∣ (k + 1).factorial ^ (k + 1) := pow_dvd_pow_of_dvd h1 _
  exact Dvd.dvd.mul_left h2 t
