import OMAReductions.R_oeis_a116943_R1_H2_R1
import Mathlib

-- Step oeis-a116943.R1.H2.R1.H1: a n > 0 for every n in (48, 100].

/-!
The reduction file already carries the finite case table and states the result as `H1_holds`.
This file cites it.
-/

theorem OMA.solution : OMA.R_oeis_a116943_R1_H2_R1.H1 := OMA.R_oeis_a116943_R1_H2_R1.H1_holds
