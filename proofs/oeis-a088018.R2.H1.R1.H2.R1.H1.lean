import OMAReductions.R_oeis_a088018_R2_H1_R1_H2_R1

-- These twins lie in the intersection of all the required intervals.
theorem OMA.solution : OMA.R_oeis_a088018_R2_H1_R1_H2_R1.H1 := by
  intro n hlo hhi _
  exact ⟨100517, by omega, by omega, by norm_num, by norm_num⟩
