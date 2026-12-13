import OMAReductions.R_oeis_a400690_R1
import Mathlib

/-! # oeis-a400690.R1.H2

Step `H2` of the reduction `OMA.R_oeis_a400690_R1` is discharged by that
reduction's auxiliary lemma `boundary_strips`.
-/

open OMA.R_oeis_a400690_R1

theorem OMA.solution : OMA.R_oeis_a400690_R1.H2 := by
  exact boundary_strips
