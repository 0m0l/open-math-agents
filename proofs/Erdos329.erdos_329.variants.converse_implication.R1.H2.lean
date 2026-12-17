import OMAReductions.R_Erdos329_erdos_329_variants_converse_implication_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos329_erdos_329_variants_converse_implication_R1.H2 := by
  intro S c hne hc hle
  have : sSup S ≤ c := csSup_le hne hle
  intro h
  linarith
