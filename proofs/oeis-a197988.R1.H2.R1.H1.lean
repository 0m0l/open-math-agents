import OMAReductions.R_oeis_a197988_R1_H2_R1

-- Step oeis-a197988.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a197988.R1.H2.R1
-- Credit: @AuraFamerCode
-- S_3 has six elements: the identity and three transpositions (all conjugate to swap 0 1)
-- and two 3-cycles (not involutions). A finite case check settles it.

theorem OMA.solution : OMA.R_oeis_a197988_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a197988_R1_H2_R1.H1
  decide
