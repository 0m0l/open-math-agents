import OMAReductions.R_oeis_a223088_R1
import Mathlib

-- Step oeis-a223088.R1.H1: the orbit never returns to its start for 2 <= n <= 300.
-- Credit: @crapimge

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
theorem OMA.solution : OMA.R_oeis_a223088_R1.H1 := by
  intro n hn300 hn2
  interval_cases n <;> decide
