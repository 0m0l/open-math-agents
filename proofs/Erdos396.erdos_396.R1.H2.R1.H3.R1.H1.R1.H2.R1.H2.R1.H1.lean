import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1

/-!
# Step `Erdos396.erdos_396.R1.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H1`

If `0 < X % p`, then `X % p ≠ 0`, so `p` cannot divide `X`.
-/

theorem OMA.solution :
    OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro X p hpos hdvd
  have hz : X % p = 0 := Nat.mod_eq_zero_of_dvd hdvd
  omega
