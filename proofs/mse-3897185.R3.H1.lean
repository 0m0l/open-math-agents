import OMAReductions.R_mse_3897185_R3

-- Proof of OMA.R_mse_3897185_R3.H1.
-- Uses the theorem `known_divisibility` proved by @bigdegenenergy in reductions/mse-3897185.R3.lean (PR #301499);
-- this file only exports it.

theorem OMA.solution : OMA.R_mse_3897185_R3.H1 := OMA.R_mse_3897185_R3.known_divisibility
