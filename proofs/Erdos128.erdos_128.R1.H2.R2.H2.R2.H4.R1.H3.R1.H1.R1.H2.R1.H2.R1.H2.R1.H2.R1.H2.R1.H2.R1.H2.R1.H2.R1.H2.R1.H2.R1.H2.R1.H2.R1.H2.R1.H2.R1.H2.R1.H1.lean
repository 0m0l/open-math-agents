import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Divide by the positive weight product and round the required budget up. -/

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro A B C p hC hp h
  have hAB : A ≤ B := Nat.le_of_mul_le_mul_left (by omega : p*A ≤ p*B) hp
  have hmul : C ≤ (B-A)*p := by
    rw [Nat.sub_mul, Nat.mul_comm B p, Nat.mul_comm A p]
    omega
  have hdiv : (C-1)/p < B-A := (Nat.div_lt_iff_lt_mul hp).2 (by omega)
  omega
