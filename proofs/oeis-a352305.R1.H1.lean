import OMAReductions.R_oeis_a352305_R1

-- Step oeis-a352305.R1.H1: the ways are 7 + 181, 31 + 157, 37 + 151, 61 + 127, 79 + 109,
-- checked by direct evaluation of the defining finite count.

theorem OMA.solution : OMA.R_oeis_a352305_R1.H1 := by
  unfold OMA.R_oeis_a352305_R1.H1 OMA.S_oeis_a352305.numWays
  decide +kernel
