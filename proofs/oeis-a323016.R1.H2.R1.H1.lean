import OMAReductions.R_oeis_a323016_R1_H2_R1
import Mathlib

-- Step oeis-a323016.R1.H2.R1.H1: for every n in (200, 350], 24 n + 4 is a sum of four squares of primes that are at least 5.

/-!
The reduction file already carries the finite case table and states the result as `H1_holds`.
This file cites it.
-/

theorem OMA.solution : OMA.R_oeis_a323016_R1_H2_R1.H1 := OMA.R_oeis_a323016_R1_H2_R1.H1_holds
