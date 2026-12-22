import OMAReductions.R_oeis_a208675_R1
import Mathlib

-- Step oeis-a208675.R1.H1: hypothesis H1 of reduction oeis-a208675.R1
-- Credit: @lennyRug
-- H1 := a 2 = 5

theorem OMA.solution : OMA.R_oeis_a208675_R1.H1 := by
  unfold OMA.R_oeis_a208675_R1.H1
  decide +kernel
