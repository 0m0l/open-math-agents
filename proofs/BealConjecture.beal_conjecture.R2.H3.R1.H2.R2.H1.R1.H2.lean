import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R2_H1_R1

/-! # Finite obstruction for the Edwards square coordinate. -/

-- Credit: @papr1ka2
-- The sign and exponent class are common to all six residue tests.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R2_H1_R1.H2 := by
  unfold OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R2_H1_R1.H2
  decide +kernel
