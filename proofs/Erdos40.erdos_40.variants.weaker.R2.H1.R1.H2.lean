import OMAReductions.R_Erdos40_erdos_40_variants_weaker_R2_H1_R1

theorem OMA.solution : OMA.R_Erdos40_erdos_40_variants_weaker_R2_H1_R1.H2 := by
  intro B N
  rw [← Set.ncard_coe_finset]
  congr 1
  ext n
  simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_Icc]
  tauto
