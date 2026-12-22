import OMAReductions.R_oeis_a325142_R1_H2_R1
import Mathlib

-- Step oeis-a325142.R1.H2.R1.H1: every n with 300 < n <= 500 has a k with n - k and n + k both prime.

/-!
The reduction file already carries the witness table (twenty-case blocks `exists_block_*`, joined by
`exists_of_range`) and states the result as `H1_holds`. This file cites it.
-/

theorem OMA.solution : OMA.R_oeis_a325142_R1_H2_R1.H1 := OMA.R_oeis_a325142_R1_H2_R1.H1_holds
