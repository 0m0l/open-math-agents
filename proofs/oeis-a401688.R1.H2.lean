import OMAReductions.R_oeis_a401688_R1
import Mathlib

/-! # oeis-a401688.R1.H2

Step `H2` of the reduction `OMA.R_oeis_a401688_R1` is discharged by that
reduction's auxiliary lemma `covering_holds`.
-/

open OMA.R_oeis_a401688_R1

theorem OMA.solution : OMA.R_oeis_a401688_R1.H2 := by
  exact covering_holds
