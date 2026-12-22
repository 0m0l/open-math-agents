-- Step Erdos1052.erdos_1052.R2.H2.R3.H1.R3.H1.R2.H1.R2.H3
-- Credit: @filandra (clone of merged proof of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R2.H2.R1.H1)

import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R2_H1_R2

/-! The two-adic valuation of one plus an odd prime is determined at thresholds one and two by its residue modulo four. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R2_H1_R2.H3 := by
  intro p hp hp3
  have h := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have h1 := Nat.prime_two.pow_dvd_iff_le_factorization (n := 1+p) (k := 1) (by omega)
  have h2 := Nat.prime_two.pow_dvd_iff_le_factorization (n := 1+p) (k := 2) (by omega)
  norm_num [Nat.dvd_iff_mod_eq_zero] at h1 h2
  omega
