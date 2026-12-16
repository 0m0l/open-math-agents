import OMAReductions.R_oeis_a319476_R1

-- Credit: @IgorShishkin12

open OMA.S_oeis_a319476

theorem OMA.solution : OMA.R_oeis_a319476_R1.H1 := by
  intro n h1 h2
  interval_cases n
  · decide
  · decide
