import OMAReductions.R_Erdos40_erdos_40_variants_weaker_R2_H2_R1
import Mathlib

/-! This is the lemma `card_prefixSet`, already proved in the merged parent reduction
`reductions/Erdos40.erdos_40.variants.weaker.R2.lean`. -/

theorem OMA.solution : OMA.R_Erdos40_erdos_40_variants_weaker_R2_H2_R1.H2 :=
  fun A N => OMA.R_Erdos40_erdos_40_variants_weaker_R2.card_prefixSet A N
