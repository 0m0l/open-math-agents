import OMAReductions.R_mse_3587363_R3

-- Proof of OMA.R_mse_3587363_R3.H1.
-- Uses the theorem `prime_witness_case` proved by @bigdegenenergy in reductions/mse-3587363.R3.lean (PR #301673);
-- this file only exports it.

theorem OMA.solution : OMA.R_mse_3587363_R3.H1 := OMA.R_mse_3587363_R3.prime_witness_case
