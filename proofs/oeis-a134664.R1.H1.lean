import OMAReductions.R_oeis_a134664_R1

-- Step oeis-a134664.R1.H1: hypothesis H1 of reduction oeis-a134664.R1
-- Credit: @meishijin10086
-- H1 := ∀ m n, countThreeStackSortable m * countThreeStackSortable n ≤     countThreeStackSortable (m+n)

theorem OMA.solution : OMA.R_oeis_a134664_R1.H1 := by
  exact OMA.R_oeis_a134664_R1.H1_holds
