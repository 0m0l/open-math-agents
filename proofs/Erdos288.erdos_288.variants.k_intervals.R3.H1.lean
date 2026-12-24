import OMAReductions.R_Erdos288_erdos_288_variants_k_intervals_R3

-- Step Erdos288.erdos_288.variants.k_intervals.R3.H1: hypothesis H1 of reduction Erdos288.erdos_288.variants.k_intervals.R3
-- Credit: @Survex
-- H1 := symmetric singleton case; proved by the lemma in the reduction file

theorem OMA.solution : OMA.R_Erdos288_erdos_288_variants_k_intervals_R3.H1 :=
  OMA.R_Erdos288_erdos_288_variants_k_intervals_R3.symmetric_singletons
