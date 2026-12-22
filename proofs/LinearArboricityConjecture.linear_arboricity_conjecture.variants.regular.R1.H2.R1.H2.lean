import OMAReductions.R_LinearArboricityConjecture_linear_arboricity_conjecture_variants_regular_R1_H2_R1
import Mathlib

/-! The degree is the cardinality of the neighbour finset, which is `toFinset` of the neighbour set;
`Set.ncard_eq_toFinset_card'` identifies the two counts. -/

theorem OMA.solution :
    OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_variants_regular_R1_H2_R1.H2 := by
  intro V G v _
  rw [Set.ncard_eq_toFinset_card']
  rfl
