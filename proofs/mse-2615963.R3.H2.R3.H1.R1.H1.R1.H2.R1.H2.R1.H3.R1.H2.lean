import OMAReductions.R_mse_2615963_R3_H2_R3_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1

-- Credit: @bigdegenenergy

theorem OMA.solution : OMA.R_mse_2615963_R3_H2_R3_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro a g p q e t ha hp hq hta hstrong hqg hpe
  have ht : 0 < t := Nat.pos_of_dvd_of_pos hta ha
  have hab : 0 < a / t := Nat.div_pos (Nat.le_of_dvd ha hta) ht
  have hpos : 1 ≤ p * q * (a / t) := Nat.mul_pos (Nat.mul_pos hp hq) hab
  have ht1 : Nat.ModEq (t - 1) 1 t := Nat.modEq_of_dvd' (by omega) (dvd_refl _)
  have hc : Nat.ModEq (t - 1) 1 (p * q * (a / t)) :=
    Nat.modEq_of_dvd' hpos (dvd_trans (dvd_mul_left _ _) hstrong)
  have htprod : t * (p * q * (a / t)) = a * p * q := by
    rw [show t * (p * q * (a / t)) = t * (a / t) * p * q by ring,
      Nat.mul_div_cancel' hta]
  have hn : Nat.ModEq (t - 1) 1 (a * p * q) := by
    simpa only [one_mul, htprod] using ht1.mul hc
  have haq : 0 < a * q := Nat.mul_pos ha hq
  have heq : a * q = p * e + 1 := by omega
  have hleft : a * a * q * q + a = (a * p * q) * e + (a * q + a) := by
    calc
      _ = (a * q) * (a * q) + a := by ring
      _ = (a * q) * (p * e + 1) + a := by nth_rw 2 [heq]
      _ = _ := by ring
  have hright : (a + g) * q = e + (a * q + a) := by
    rw [add_mul, mul_comm g q, hqg]
    ring
  rw [hleft, hright]
  simpa only [one_mul] using ((hn.symm.mul_right e).add_right (a * q + a))
