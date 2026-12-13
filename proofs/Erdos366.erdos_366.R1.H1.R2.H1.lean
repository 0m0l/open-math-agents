import OMAReductions.R_Erdos366_erdos_366_R1_H1_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos366_erdos_366_R1_H1_R2.H1 := by
  intro a b c d _ _ _ _ hEq
  constructor
  · calc
      (b * c * d) ^ 3 = (b ^ 3 * c ^ 2) * (c * d ^ 3) := by ring
      _ = (b ^ 3 * c ^ 2) * (b ^ 3 * a ^ 2 + 1) := by rw [hEq]
      _ = (b ^ 3 * c * a) ^ 2 + b ^ 3 * c ^ 2 := by ring
  · ring
