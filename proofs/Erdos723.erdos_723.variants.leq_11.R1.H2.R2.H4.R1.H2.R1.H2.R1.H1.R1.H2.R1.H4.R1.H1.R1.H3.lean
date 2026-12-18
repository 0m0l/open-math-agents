import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1

/-! The eleven-position layout admits exactly the four listed triples of pairwise disjoint columns. -/
-- Credit: @DTitovAI

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem OMA.solution : OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1.H3 := by
  unfold OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1.H3
  decide +kernel
