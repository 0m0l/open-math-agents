import OMAReductions.R_oeis_a320574_R1_H1_R1_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a320574_R1_H1_R1_H1_R1.H1 := by
  unfold OMA.R_oeis_a320574_R1_H1_R1_H1_R1.H1
  intro n _ _ hn
  subst hn
  decide +kernel
