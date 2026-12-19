import OMAReductions.R_oeis_a045999_R1

-- Step oeis-a045999.R1.H1: hypothesis H1 of reduction oeis-a045999.R1
-- Credit: @damred
-- H1 := (word 0).length = 1

theorem OMA.solution : OMA.R_oeis_a045999_R1.H1 := by
  show (OMA.S_oeis_a045999.word 0).length = 1
  rfl
