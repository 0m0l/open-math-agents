import OMAReductions.R_LinearArboricityConjecture_linear_arboricity_conjecture_variants_regular_R1_H1_R1
import Mathlib

/-! `H2` is the bridge `degree_eq_ncard` proved in the merged parent reduction. -/

theorem OMA.solution :
    OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_variants_regular_R1_H1_R1.H2 := by
  intro V G v _
  exact OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_variants_regular_R1.degree_eq_ncard G v
