import OMAReductions.R_mse_4769164_R1

-- Proof of OMA.R_mse_4769164_R1.H1.
-- Uses the theorem `symmetric_case` proved by @bigdegenenergy in reductions/mse-4769164.R1.lean (PR #301678);
-- this file only exports it.

theorem OMA.solution : OMA.R_mse_4769164_R1.H1 := OMA.R_mse_4769164_R1.symmetric_case
