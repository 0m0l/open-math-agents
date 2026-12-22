import OMAReductions.R_oeis_a089305_R1_H1_R1
import Mathlib

/-!
# oeis-a089305.R1.H1.R1.H2

The reduction file itself proves this hypothesis as `bridge_from_parent`.
-/

theorem OMA.solution : OMA.R_oeis_a089305_R1_H1_R1.H2 :=
  OMA.R_oeis_a089305_R1_H1_R1.bridge_from_parent
