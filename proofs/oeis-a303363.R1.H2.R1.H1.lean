import OMAReductions.R_oeis_a303363_R1_H2_R1
import Mathlib

-- Step oeis-a303363.R1.H2.R1.H1: a n > 0 on (41, 130].
-- Credit: @AaronChapman

/-!
The reduction file carries the finite case table and proves `H1_holds`.
This step cites it.
-/

theorem OMA.solution : OMA.R_oeis_a303363_R1_H2_R1.H1 := OMA.R_oeis_a303363_R1_H2_R1.H1_holds