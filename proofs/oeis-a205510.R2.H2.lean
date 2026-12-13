import OMAReductions.R_oeis_a205510_R2
import Mathlib

theorem OMA.solution : OMA.R_oeis_a205510_R2.H2 := by
  intro m _ _
  exact OMA.R_oeis_a205510_R2.hamming_four m
