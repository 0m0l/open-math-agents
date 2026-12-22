import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R1_H3_R2_H3_R1

/-! Proof of Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H1.R1.H3.R2.H3.R1.H2. -/
-- Credit: @justinehler

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R1_H3_R2_H3_R1.H2 := by
  intro a ha _
  have hpow : 2 ^ a = 2 * 2 ^ (a - 1) := by
    have hsplit : a = (a - 1) + 1 := by omega
    conv_lhs => rw [hsplit]
    rw [pow_succ']
  refine ⟨Nat.factorization_eq_zero_of_not_dvd ?_, ⟨2 ^ (a - 1), by omega⟩⟩
  omega
