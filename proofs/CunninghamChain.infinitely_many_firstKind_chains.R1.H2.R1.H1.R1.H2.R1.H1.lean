import OMAReductions.R_CunninghamChain_infinitely_many_firstKind_chains_R1_H2_R1_H1_R1_H2_R1

theorem OMA.solution : OMA.R_CunninghamChain_infinitely_many_firstKind_chains_R1_H2_R1_H1_R1_H2_R1.H1 := by
  rintro L - rfl
  refine ⟨1, le_rfl, fun i hi => ?_⟩
  obtain rfl : i = 0 := by omega
  norm_num
