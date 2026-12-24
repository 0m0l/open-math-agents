import OMAReductions.R_oeis_a087811_R1_H2_R1
import Mathlib

-- Step oeis-a087811.R1.H2.R1.H1: every n in (200, 350] has a prime in (n(n-1), n^2) and a prime in (n^2, n(n+1)).

/-!
The reduction file already carries the finite case table and states the result as `H1_holds`.
This file cites it.
-/

theorem OMA.solution : OMA.R_oeis_a087811_R1_H2_R1.H1 := OMA.R_oeis_a087811_R1_H2_R1.H1_holds
