import OMAReductions.R_Erdos19_erdos_19_variants_large_n_R1_H1_R1_H2_R1

/-! A coloring of the family contradicts its assumed uncolorability. -/

theorem OMA.solution : OMA.R_Erdos19_erdos_19_variants_large_n_R1_H1_R1_H2_R1.H2 := by
  intro R
  apply Filter.Eventually.of_forall
  intro n K L _ _ _ _ hbad _ _ _ _ _ hcolor
  exact hbad hcolor
