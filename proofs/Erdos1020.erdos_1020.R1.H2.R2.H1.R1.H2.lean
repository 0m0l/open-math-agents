import OMAReductions.R_Erdos1020_erdos_1020_R1_H2_R2_H1_R1

-- Credit: @mjkang-estrella
-- The initial block has the same cardinality as B. Mathlib extends
-- the bijection of these two finite sets to an ambient permutation.
theorem OMA.solution : OMA.R_Erdos1020_erdos_1020_R1_H2_R2_H1_R1.H2 := by
  intro n r hr B hB
  apply Equiv.Perm.exists_map_finset_eq
  rw [hB, Fin.card_filter_val_lt, min_eq_right hr]
