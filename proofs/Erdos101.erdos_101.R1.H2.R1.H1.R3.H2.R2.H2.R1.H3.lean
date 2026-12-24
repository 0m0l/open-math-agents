import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R3_H2_R2_H2_R1
import Mathlib

open EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R3_H2_R2_H2_R1.H3 := by
  intro S _ A hA
  classical
  rw [Nat.mul_comm]
  refine Finset.sum_const_nat fun L hL => ?_
  rw [← (hA L hL).2, ← Set.ncard_coe_finset]
  congr
  ext
  simp [and_comm]
