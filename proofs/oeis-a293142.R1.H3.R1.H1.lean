import OMAReductions.R_oeis_a293142_R1_H3_R1
import Mathlib

set_option maxRecDepth 20000 in
theorem OMA.solution : OMA.R_oeis_a293142_R1_H3_R1.H1 := by
  unfold OMA.R_oeis_a293142_R1_H3_R1.H1 OMA.S_oeis_a293142.S OMA.S_oeis_a293142.IsCircPrime
  decide
