import OMAReductions.R_mse_453864_R2

-- Proof of OMA.R_mse_453864_R2.H1.
-- Uses the theorem `bounded` proved by @bigdegenenergy in reductions/mse-453864.R2.lean (PR #301676);
-- this file only exports it.

theorem OMA.solution : OMA.R_mse_453864_R2.H1 := OMA.R_mse_453864_R2.bounded
