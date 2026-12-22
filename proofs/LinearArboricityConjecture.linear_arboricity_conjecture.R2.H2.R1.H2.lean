import OMAReductions.R_LinearArboricityConjecture_linear_arboricity_conjecture_R2_H2_R1
import Mathlib

/-! This is the lemma `ncard_eq_degree`, already proved in the merged parent reduction
`reductions/LinearArboricityConjecture.linear_arboricity_conjecture.R2.lean`. -/

theorem OMA.solution :
    OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R2_H2_R1.H2 :=
  fun G v _ => OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R2.ncard_eq_degree G v
