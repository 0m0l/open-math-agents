import OMAReductions.R_oeis_a096291_R1

-- Credit: @qwe75983
/-!
The products of the nonzero digits of 8^8 and 9^9 are 24696 and 387072,
respectively. Both products have digit sum 27.
-/

theorem OMA.solution : OMA.R_oeis_a096291_R1.H1 := by
  change OMA.S_oeis_a096291.a 8 = OMA.S_oeis_a096291.a 9
  exact Eq.trans (show OMA.S_oeis_a096291.a 8 = 27 by decide +kernel)
    (show 27 = OMA.S_oeis_a096291.a 9 by decide +kernel)
