import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R3_H1_R1_H4_R2

/-
# Proof of `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H2.R1.H1.R3.H1.R1.H4.R2.H1`

Every unitary perfect number satisfies `6 ≤ n`, proved by eliminating `1 ≤ n < 6`.
-/

-- Credit: @faddat

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R3_H1_R1_H4_R2.H1 := by
  intro n ⟨hsum, hpos⟩
  by_contra hlt
  have hlt' : n < 6 := not_le.mp hlt
  interval_cases n <;> revert hsum <;> decide
