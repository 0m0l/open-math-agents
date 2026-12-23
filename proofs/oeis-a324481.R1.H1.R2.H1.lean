import OMAReductions.R_oeis_a324481_R1_H1_R2
-- Step oeis-a324481.R1.H1.R2.H1: hypothesis H1 of reduction oeis-a324481.R1.H1.R2
-- Credit: the reduction and its proof of H1 are by its author; step file by adammcarter.
-- The reduction file already proves H1 (the bound for every k below 400, plus a 5 = 8) in its theorem H1_closed. This file records that as the step proof.
theorem OMA.solution : OMA.R_oeis_a324481_R1_H1_R2.H1 :=
  OMA.R_oeis_a324481_R1_H1_R2.H1_closed
