import OMAReductions.R_oeis_a362018_R1
import Mathlib

-- Step oeis-a362018.R1.H1
-- Credit: @faddat

theorem OMA.solution : OMA.R_oeis_a362018_R1.H1 := by
  unfold OMA.R_oeis_a362018_R1.H1 OMA.S_oeis_a362018.IsTerm
  norm_num
  decide
