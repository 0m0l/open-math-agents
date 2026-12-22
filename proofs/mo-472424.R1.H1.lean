import OMAReductions.R_mo_472424_R1

-- Proof of OMA.R_mo_472424_R1.H1.
-- Uses the theorem `homothety_case` proved by @bigdegenenergy in reductions/mo-472424.R1.lean (PR #301439);
-- this file only exports it.

theorem OMA.solution : OMA.R_mo_472424_R1.H1 := OMA.R_mo_472424_R1.homothety_case
