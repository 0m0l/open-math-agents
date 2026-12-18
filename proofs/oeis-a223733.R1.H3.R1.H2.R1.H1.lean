import OMAReductions.R_oeis_a223733_R1_H3_R1_H2_R1
import Mathlib

-- Step oeis-a223733.R1.H3.R1.H2.R1.H1: no n in (4000, 5000] with n = 1 mod 4 is a term.

/-!
The reduction file already carries the finite case table and states the result as `H1_holds`.
This file cites it.
-/

theorem OMA.solution : OMA.R_oeis_a223733_R1_H3_R1_H2_R1.H1 := OMA.R_oeis_a223733_R1_H3_R1_H2_R1.H1_holds
