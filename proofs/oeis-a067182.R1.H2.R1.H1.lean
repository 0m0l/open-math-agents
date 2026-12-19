import OMAReductions.R_oeis_a067182_R1_H2_R1
import Mathlib.Tactic.IntervalCases

/-! The boundary case: `r` runs over the finite interval `[256, 300)`. -/

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a067182_R1_H2_R1.H1 := by
  intro r hr hge hlt
  interval_cases r <;> decide +kernel
