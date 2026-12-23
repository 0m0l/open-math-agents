import OMAReductions.R_oeis_a320574_R1_H2_R1_H1_R1

-- Step oeis-a320574.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a320574.R1.H2.R1.H1.R1
-- Credit: @aren209

theorem OMA.solution : OMA.R_oeis_a320574_R1_H2_R1_H1_R1.H1 := by
  intro n hn
  subst hn
  decide +kernel
