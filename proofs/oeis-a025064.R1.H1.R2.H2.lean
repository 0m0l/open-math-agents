import OMAReductions.R_oeis_a025064_R1_H1_R2

-- Step oeis-a025064.R1.H1.R2.H2: hypothesis H2 of reduction oeis-a025064.R1.H1.R2
-- Credit: @derek1403

/-!
The reduction file already proves this hypothesis as `five_case`
(the q = 1 (mod 5) slice); the step applies that theorem.
-/

theorem OMA.solution : OMA.R_oeis_a025064_R1_H1_R2.H2 :=
  OMA.R_oeis_a025064_R1_H1_R2.five_case
