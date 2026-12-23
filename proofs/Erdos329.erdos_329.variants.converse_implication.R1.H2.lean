import OMAReductions.R_Erdos329_erdos_329_variants_converse_implication_R1

-- Step Erdos329.erdos_329.variants.converse_implication.R1.H2: sSup S is at most c < 1 by csSup_le.

theorem OMA.solution : OMA.R_Erdos329_erdos_329_variants_converse_implication_R1.H2 := by
  intro S c hne hc hle h
  have := csSup_le hne hle
  linarith
