import OMAReductions.R_oeis_a319476_R1
import Mathlib

open OMA.S_oeis_a319476 in
theorem OMA.solution : OMA.R_oeis_a319476_R1.H1 := by
  intro n h1 h2
  interval_cases n
  · unfold a b
    simp [dists]
  · unfold a b dists
    decide +kernel
