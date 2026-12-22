import OMAReductions.R_oeis_a319506_R1

-- Step oeis-a319506.R1.H3: hypothesis H3 of reduction oeis-a319506.R1
-- Credit: @cubejod

theorem OMA.solution : OMA.R_oeis_a319506_R1.H3 := by
  intro k p q hk hp hq heq
  subst heq
  rw [OMA.R_oeis_a319506_R1.T_two_mul] at hp
  rw [OMA.R_oeis_a319506_R1.T_two_mul_add_two] at hq
  nlinarith
