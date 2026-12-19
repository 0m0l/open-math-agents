import OMAReductions.R_oeis_a154257_R1_H2_R1
import Mathlib

-- Step oeis-a154257.R1.H2.R1.H1: every n in (300, 450] is an odd prime plus two Fibonacci numbers, at least one of them odd.

/-!
The reduction file already carries the finite case table and states the result as `H1_holds`.
This file cites it.
-/

theorem OMA.solution : OMA.R_oeis_a154257_R1_H2_R1.H1 := OMA.R_oeis_a154257_R1_H2_R1.H1_holds
