import OMAReductions.R_oeis_a375351_R1

-- Step oeis-a375351.R1.H1: hypothesis H1 of reduction oeis-a375351.R1
-- Credit: @Survex
-- H1: finite prime certificates for 0 < n ≤ 112. They are verified by the
-- kernel-checked table `first_cases` of the reduction file.

theorem OMA.solution : OMA.R_oeis_a375351_R1.H1 := by
  intro n hn hb
  exact OMA.R_oeis_a375351_R1.first_cases n hn hb
