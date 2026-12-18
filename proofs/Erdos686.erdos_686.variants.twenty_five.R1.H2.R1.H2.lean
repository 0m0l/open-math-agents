import OMAReductions.R_Erdos686_erdos_686_variants_twenty_five_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos686_erdos_686_variants_twenty_five_R1_H2_R1.H2 := by
  intro k a b M hka hab hsub hch
  have ha_eq : a.choose (k + 1) * (k + 1) = a.choose k * (a - k) := Nat.choose_succ_right_eq a k
  have hb_eq : b.choose (k + 1) * (k + 1) = b.choose k * (b - k) := Nat.choose_succ_right_eq b k
  have hpos_ch : 0 < a.choose k := Nat.choose_pos (by omega)
  have hle_ch : a.choose k ≤ b.choose k := Nat.choose_le_choose k (by omega)
  have hlt_sub : a - k < b - k := by omega
  constructor
  · have h1 : a.choose (k + 1) * (k + 1) < b.choose (k + 1) * (k + 1) := by
      rw [ha_eq, hb_eq]
      exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hlt_sub hpos_ch)
        (Nat.mul_le_mul_right (b - k) hle_ch)
    exact Nat.lt_of_mul_lt_mul_right h1
  · have h2 : b.choose (k + 1) * (k + 1) < (M ^ 2 * a.choose (k + 1)) * (k + 1) := by
      calc
        b.choose (k + 1) * (k + 1) = b.choose k * (b - k) := hb_eq
        _ < (M * a.choose k) * (M * (a - k)) := Nat.mul_lt_mul'' hch hsub
        _ = M ^ 2 * (a.choose k * (a - k)) := by ring
        _ = M ^ 2 * (a.choose (k + 1) * (k + 1)) := by rw [ha_eq]
        _ = (M ^ 2 * a.choose (k + 1)) * (k + 1) := by ring
    exact Nat.lt_of_mul_lt_mul_right h2
