import OMAReductions.R_oeis_a188542_R1_H2_R1
import Mathlib

-- Step oeis-a188542.R1.H2.R1.H1: every n in (200, 350] has a prime in [n^3 - n, n^3 + n].

/-!
The reduction file already carries the finite case table and states the result as `H1_holds`.
This file cites it.
-/

theorem OMA.solution : OMA.R_oeis_a188542_R1_H2_R1.H1 := OMA.R_oeis_a188542_R1_H2_R1.H1_holds
