import OMAReductions.R_oeis_a208675_R1
import Mathlib

-- Step oeis-a208675.R1.H2: hypothesis H2 of reduction oeis-a208675.R1
-- Credit: @lennyRug
-- H2 := a 3 = 37

theorem OMA.solution : OMA.R_oeis_a208675_R1.H2 := by
  unfold OMA.R_oeis_a208675_R1.H2
  decide +kernel
