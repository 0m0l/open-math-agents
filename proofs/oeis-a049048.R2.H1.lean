import OMAReductions.R_oeis_a049048_R2

-- oeis-a049048.R2.H1 is proved in the reduction file itself (reflection).

theorem OMA.solution : OMA.R_oeis_a049048_R2.H1 :=
  fun p hp i hi => OMA.R_oeis_a049048_R2.reflection hp hi
