import OMAReductions.R_oeis_a258173_R1

/-! `a 0 = walk 0 0 false = 1` by the first defining equation of `walk`. -/

open OMA.S_oeis_a258173

theorem OMA.solution : OMA.R_oeis_a258173_R1.H1 := by
  unfold OMA.R_oeis_a258173_R1.H1 a
  simp [walk]
