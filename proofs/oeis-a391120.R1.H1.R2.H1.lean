import OMAReductions.R_oeis_a391120_R1_H1_R2

-- Credit: @manolosake
-- The kernel first tests the common three-digit suffix, then checks
-- the ten possible thousands digits only for the 35 remaining suffixes.
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a391120_R1_H1_R2.H1 := by
  unfold OMA.R_oeis_a391120_R1_H1_R2.H1
  decide +kernel
