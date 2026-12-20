import OMAReductions.R_oeis_a401688_R1

/-! # oeis-a401688.R1.H2

Step `H2` of the reduction `OMA.R_oeis_a401688_R1` is discharged by that
reduction's auxiliary lemma `covering_holds`.
-/


theorem OMA.solution : OMA.R_oeis_a401688_R1.H2 :=
  OMA.R_oeis_a401688_R1.covering_holds
