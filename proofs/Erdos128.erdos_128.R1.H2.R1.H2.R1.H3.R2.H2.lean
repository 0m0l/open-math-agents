import OMAReductions.R_Erdos128_erdos_128_R1_H2_R1_H2_R1_H3_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R1_H2_R1_H3_R2.H2 := by
  intro V _ _ G _ v
  classical
  rw [← Set.ncard_coe_finset]
  congr 1
  ext w
  simp [SimpleGraph.mem_neighborSet]
