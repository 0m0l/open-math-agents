import OMAReductions.R_Erdos402_erdos_402_R2_H2_R1_H3_R1

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R2_H2_R1_H3_R1.H1 := by
  intro p a b hp ha _ hpa hx hy he
  have hd : p ∣ a.gcd b * (a / a.gcd b + b / a.gcd b) := by
    rw [Nat.mul_add, Nat.mul_div_cancel' (Nat.gcd_dvd_left a b),
      Nat.mul_div_cancel' (Nat.gcd_dvd_right a b), ← ZMod.natCast_eq_zero_iff,
      Nat.cast_add, he, neg_add_cancel]
  have hs := (hp.dvd_mul.mp hd).resolve_left
    (fun h => hpa (dvd_trans h (Nat.gcd_dvd_left a b)))
  have hpos : 0 < a / a.gcd b :=
    Nat.div_pos (Nat.gcd_le_left b ha) (Nat.gcd_pos_of_pos_left b ha)
  have hlo := Nat.le_of_dvd (Nat.add_pos_left hpos _) hs
  have hrem := Nat.dvd_sub hs (dvd_refl p)
  by_contra hne
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt (lt_of_le_of_ne hlo (Ne.symm hne))) hrem
  omega
