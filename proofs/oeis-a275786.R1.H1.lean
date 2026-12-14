import OMAReductions.R_oeis_a275786_R1

-- Step oeis-a275786.R1.H1: hypothesis H1 of reduction oeis-a275786.R1
-- Credit: @StarExplorerWorldDestroyer
-- H1 := ((Finset.Icc 1 25).image a).card = (Finset.Icc 1 25).card

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a275786_R1.H1 := by
  (try unfold OMA.R_oeis_a275786_R1.H1)
  first
    | (decide +kernel; done)
    | ((try simp only [OMA.R_oeis_a275786_R1.H1, OMA.S_oeis_a275786.T, OMA.S_oeis_a275786.a]); decide +kernel; done)
    | (delta OMA.R_oeis_a275786_R1.H1 OMA.S_oeis_a275786.T OMA.S_oeis_a275786.a; decide +kernel; done)
