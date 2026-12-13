import OMAReductions.R_oeis_a362450_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a362450_R1.H1 := by
  intro n hn
  unfold OMA.S_oeis_a362450.T
  interval_cases n <;> decide +kernel
