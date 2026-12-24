import OMAReductions.R_Erdos704_erdos_704_parts_ii_R1_H2_R2

-- Step Erdos704.erdos_704.parts.ii.R1.H2.R2.H1: hypothesis H1 of reduction Erdos704.erdos_704.parts.ii.R1.H2.R2
-- Credit: @Asynonymous
-- H1 := ∀ n r : ℕ, ∃ k,   ((unitDistanceGraph n).induce {x | ∀ i, 0 ≤ x i ∧ x i < (r:ℝ)}).Colorable k

theorem OMA.solution : OMA.R_Erdos704_erdos_704_parts_ii_R1_H2_R2.H1 :=
  OMA.R_Erdos704_erdos_704_parts_ii_R1_H2_R2.cube_finite

