import OMAReductions.R_oeis_a364969_R1_H2_R1
import Mathlib

/-! The reduction file itself proves this hypothesis as `descent_step`. -/

theorem OMA.solution : OMA.R_oeis_a364969_R1_H2_R1.H2 :=
  OMA.R_oeis_a364969_R1_H2_R1.descent_step
