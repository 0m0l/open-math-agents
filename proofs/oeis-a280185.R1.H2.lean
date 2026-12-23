import OMAReductions.R_oeis_a280185_R1
import Mathlib

set_option maxRecDepth 20000 in
theorem OMA.solution : OMA.R_oeis_a280185_R1.H2 := by
  unfold OMA.R_oeis_a280185_R1.H2 OMA.S_oeis_a280185.a
  norm_num [Nat.fib]
