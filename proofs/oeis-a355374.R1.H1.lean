import OMAReductions.R_oeis_a355374_R1
import Mathlib

/-! # oeis-a355374.R1.H1

Step `H1` of the reduction `OMA.R_oeis_a355374_R1` is discharged by that
reduction's auxiliary lemma `prime_count_estimate`.
-/

open OMA.R_oeis_a355374_R1

theorem OMA.solution : OMA.R_oeis_a355374_R1.H1 := by
  exact prime_count_estimate
