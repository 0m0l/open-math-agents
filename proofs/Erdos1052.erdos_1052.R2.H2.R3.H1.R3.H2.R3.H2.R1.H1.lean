import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R3_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R3.H1.R3.H2.R3.H2.R1.H1: injectivity of the two-adic exponent on Mersenne vertices.
-- Credit: @weed1231

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R3_H2_R1.H1 := by
  intro S hM x hx y hy hxy
  have a := Nat.ordProj_mul_ordCompl_eq_self (1 + x) 2
  have b := Nat.ordProj_mul_ordCompl_eq_self (1 + y) 2
  rw [hM x hx, mul_one] at a
  rw [hM y hy, mul_one] at b
  simp only at hxy
  rw [hxy] at a
  omega
