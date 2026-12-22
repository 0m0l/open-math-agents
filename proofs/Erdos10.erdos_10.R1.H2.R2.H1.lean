import OMAReductions.R_Erdos10_erdos_10_R1_H2_R2

-- Step Erdos10.erdos_10.R1.H2.R2.H1: hypothesis H1 of reduction Erdos10.erdos_10.R1.H2.R2
-- Credit: @ehsanmok

theorem OMA.solution : OMA.R_Erdos10_erdos_10_R1_H2_R2.H1 := by
  refine ⟨1001, fun n hN h1000 _ => ?_⟩
  omega
