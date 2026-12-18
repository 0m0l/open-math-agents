import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R3_H1_R2_H1_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H1.R2.H4.R3.H1.R2.H1.R1.H1
-- adapted from proofs/Erdos1052.erdos_1052.R14.H1.R1.H1.lean by @dogaozden

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R3_H1_R2_H1_R1.H1 := by
  intro n
  constructor
  · rintro ⟨hs, hpos⟩
    refine ⟨hpos, ?_⟩
    rw [← OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.sum_udiv_eq_prod hpos.ne',
      OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.sum_udiv_eq_sum_proper_add hpos.ne', hs]
    omega
  · rintro ⟨hpos, hprod⟩
    refine ⟨?_, hpos⟩
    have hsum := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.sum_udiv_eq_sum_proper_add hpos.ne'
    rw [OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.sum_udiv_eq_prod hpos.ne', hprod] at hsum
    omega
