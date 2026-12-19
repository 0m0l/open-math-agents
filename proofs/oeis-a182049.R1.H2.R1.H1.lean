import OMAReductions.R_oeis_a182049_R1_H2_R1
import Mathlib

-- Step oeis-a182049.R1.H2.R1.H1: Every factorial of an integer from 42 through 80 is decimal-pandigital.

/-!
The reduction file already proves this step as the public theorem H1_holds.
This file cites it.
-/

theorem OMA.solution : OMA.R_oeis_a182049_R1_H2_R1.H1 := OMA.R_oeis_a182049_R1_H2_R1.H1_holds
