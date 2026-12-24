import OMAReductions.R_mo_501888_R2

-- Proof of OMA.R_mo_501888_R2.H1.
-- Uses the theorem `special_case` proved by @bigdegenenergy in reductions/mo-501888.R2.lean (PR #301409);
-- this file only exports it.

theorem OMA.solution : OMA.R_mo_501888_R2.H1 := OMA.R_mo_501888_R2.special_case
