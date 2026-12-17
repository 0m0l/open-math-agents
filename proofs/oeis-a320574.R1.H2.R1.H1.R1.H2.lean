import OMAReductions.R_oeis_a320574_R1_H2_R1_H1_R1
import Mathlib

open OMA.S_oeis_a320574 in
theorem OMA.solution : OMA.R_oeis_a320574_R1_H2_R1_H1_R1.H2 := by
  intro n hn
  subst hn
  decide +kernel
