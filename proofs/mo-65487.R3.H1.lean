import OMAReductions.R_mo_65487_R3

-- Proof of OMA.R_mo_65487_R3.H1.
-- Uses the theorem `prime_power_bound` proved by @bigdegenenergy in reductions/mo-65487.R3.lean (PR #301483);
-- this file only exports it.

theorem OMA.solution : OMA.R_mo_65487_R3.H1 := OMA.R_mo_65487_R3.prime_power_bound
