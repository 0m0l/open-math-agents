import OMAReductions.R_oeis_a257312_R1

theorem OMA.solution : OMA.R_oeis_a257312_R1.H2 :=
  fun q q' hq hq' hq2 hq2' hinf => OMA.R_oeis_a257312_R1.propagate q q' hq hq' hq2 hq2' hinf
