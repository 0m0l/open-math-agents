import OMAReductions.R_oeis_a025482_R1

-- Step oeis-a025482.R1.H1: hypothesis H1 of reduction oeis-a025482.R1
-- Credit: @ShawnLi7777
-- H1 := a 257 = 17

set_option maxRecDepth 20000 in
theorem OMA.solution : OMA.R_oeis_a025482_R1.H1 := by
  show OMA.S_oeis_a025482.a 257 = 17
  norm_num [OMA.S_oeis_a025482.a.eq_1, OMA.S_oeis_a025482.a.eq_2]

