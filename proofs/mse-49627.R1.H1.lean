import OMAReductions.R_mse_49627_R1

-- Proof of OMA.R_mse_49627_R1.H1.
-- Uses the theorem `bounded_gap_prime` proved by @bigdegenenergy in reductions/mse-49627.R1.lean (PR #301683);
-- this file only exports it.

theorem OMA.solution : OMA.R_mse_49627_R1.H1 := OMA.R_mse_49627_R1.bounded_gap_prime
