import OMAReductions.R_oeis_a152522_R1_H1_R1_H3_R1

-- The finite check is H1_holds of the reduction itself (same pattern as the merged proof
-- proofs/oeis-a152522.R1.H1.R1.H1.R1.H1.lean).
theorem OMA.solution : OMA.R_oeis_a152522_R1_H1_R1_H3_R1.H1 :=
  OMA.R_oeis_a152522_R1_H1_R1_H3_R1.H1_holds
