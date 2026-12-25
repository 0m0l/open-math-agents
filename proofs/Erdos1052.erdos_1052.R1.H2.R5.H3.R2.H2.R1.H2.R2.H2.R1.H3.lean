import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R2_H2_R1_H2_R2_H2_R1

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R2_H2_R1_H2_R2_H2_R1.H3 := by
  intro K
  refine ((Set.finite_Iic K).biUnion fun k _ =>
    OMA.R_Erdos1052_erdos_1052_R1.finite_card_primeFactors k).subset ?_
  rintro n ⟨hu, hk⟩
  exact Set.mem_biUnion (x := n.primeFactors.card) (Set.mem_Iic.mpr hk) ⟨hu, rfl⟩
