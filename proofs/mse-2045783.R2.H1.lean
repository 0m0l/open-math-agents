import OMAReductions.R_mse_2045783_R2

-- Proof of OMA.R_mse_2045783_R2.H1.
-- Uses the theorem `even_case` proved by @bigdegenenergy in reductions/mse-2045783.R2.lean (PR #301495);
-- this file only exports it.

theorem OMA.solution : OMA.R_mse_2045783_R2.H1 := OMA.R_mse_2045783_R2.even_case
