import OMAReductions.R_Erdos104_erdos_104_R1_H1_R1_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos104_erdos_104_R1_H1_R1_H1_R1.H2 := by
  intro P s
  rw [← Set.ncard_coe_finset]
  congr 1
  ext p
  simp
