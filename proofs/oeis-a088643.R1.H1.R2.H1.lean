import OMAReductions.R_oeis_a088643_R1_H1_R2
import Mathlib

/-!
# oeis-a088643.R1.H1.R2.H1

The reduction file itself proves this hypothesis as `contracted_row`.
-/

theorem OMA.solution : OMA.R_oeis_a088643_R1_H1_R2.H1 :=
  OMA.R_oeis_a088643_R1_H1_R2.contracted_row
