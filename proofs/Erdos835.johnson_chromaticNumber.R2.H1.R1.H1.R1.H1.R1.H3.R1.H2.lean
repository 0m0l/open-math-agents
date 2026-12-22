import OMAReductions.R_Erdos835_johnson_chromaticNumber_R2_H1_R1_H1_R1_H1_R1_H3_R1
import Mathlib.Logic.Equiv.Fintype

-- Credit: @mjkang-estrella

theorem OMA.solution :
    OMA.R_Erdos835_johnson_chromaticNumber_R2_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro B hB
  exact Equiv.Perm.exists_map_finset_eq B {0, 1, 2, 3, 4} (hB.trans (by decide))
