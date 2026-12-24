import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R2_H3_R3

-- Step Erdos396.erdos_396.R3.H2.R1.H2.R2.H3.R2.H3.R3.H1
-- Credit: @qwe75983
--
-- `p ≤ k + 1` with `p` prime gives `p ∣ (k + 1)!`, hence `p ^ (k + 1) ∣ ((k + 1)!) ^ (k + 1)`,
-- which divides `t * ((k + 1)!) ^ (k + 1)`.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R2_H3_R3.H1 := by
  intro k t p hp _ht hpk
  have hdvd : p ∣ (k + 1).factorial := (hp.dvd_factorial).mpr hpk
  exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hdvd (k + 1)) t
