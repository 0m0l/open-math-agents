import OMAReductions.R_oeis_a060324_R1_H2_R1
import Mathlib

-- Step oeis-a060324.R1.H2.R1.H1: a prime q with n (q + 1) - 1 prime exists for every n in (2000, 2200].

/-!
The reduction file already carries the finite case table and states the result as `H1_holds`.
This file cites it.
-/

theorem OMA.solution : OMA.R_oeis_a060324_R1_H2_R1.H1 := OMA.R_oeis_a060324_R1_H2_R1.H1_holds
