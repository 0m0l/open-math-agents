import OMAReductions.R_oeis_a066888_R1_H2_R1
import Mathlib

-- Step oeis-a066888.R1.H2.R1.H1: Every n with 40 < n ≤ 80 has a prime in (T n, T (n+1)].

/-!
The reduction file already proves this step as the public theorem H1_holds.
This file cites it.
-/

theorem OMA.solution : OMA.R_oeis_a066888_R1_H2_R1.H1 := OMA.R_oeis_a066888_R1_H2_R1.H1_holds
