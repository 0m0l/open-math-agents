import OMAReductions.R_oeis_a243451_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a243451_R1.H1 := by
  constructor
  · intro a b hab
    dsimp only at hab
    nlinarith
  · intro m
    ring
