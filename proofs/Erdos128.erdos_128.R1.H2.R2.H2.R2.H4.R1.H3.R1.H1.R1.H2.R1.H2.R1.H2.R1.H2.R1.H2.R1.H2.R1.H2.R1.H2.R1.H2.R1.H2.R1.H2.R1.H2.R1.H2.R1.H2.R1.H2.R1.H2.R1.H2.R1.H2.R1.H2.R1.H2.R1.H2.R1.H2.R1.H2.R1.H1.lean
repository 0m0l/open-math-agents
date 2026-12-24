import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro w z a b c hw h
  have hz : z ≤ w * ((z-1)/w+1) := by
    have hmod := Nat.mod_lt (z-1) hw
    have heq := Nat.mod_add_div (z-1) w
    rw [Nat.mul_add, Nat.mul_one]
    omega
  calc
    c*z + w*a ≤ c*(w*((z-1)/w+1)) + w*a :=
      Nat.add_le_add_right (Nat.mul_le_mul_left c hz) _
    _ = w*(a + c*((z-1)/w+1)) := by ring
    _ ≤ w*b := Nat.mul_le_mul_left w h
