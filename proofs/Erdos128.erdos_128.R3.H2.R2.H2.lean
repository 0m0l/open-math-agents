import OMAReductions.R_Erdos128_erdos_128_R3_H2_R2

-- Step Erdos128.erdos_128.R3.H2.R2.H2: hypothesis H2 of reduction Erdos128.erdos_128.R3.H2.R2
-- Credit: @antigravity

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R3_H2_R2.H2 := by
  intro _ _ _ G _ S
  exact OMA.R_Erdos128_erdos_128_R3.two_mul_induce_edgeSet_ncard G S
