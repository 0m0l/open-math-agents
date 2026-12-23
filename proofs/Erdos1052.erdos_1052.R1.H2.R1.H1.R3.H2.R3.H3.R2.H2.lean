import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R3_H3_R2

/-! Shorten the proof using the unitary-divisor product formula in the merged reduction Erdos1052.erdos_1052.R1. -/
-- Credit: @quenzburn
-- Credit: formula from reductions/Erdos1052.erdos_1052.R1.lean.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R3_H3_R2.H2 := fun _ h => ⟨h.2, OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h⟩
