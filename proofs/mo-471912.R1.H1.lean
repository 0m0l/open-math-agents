import OMAReductions.R_mo_471912_R1

-- Proof of OMA.R_mo_471912_R1.H1.
-- Uses the theorem `free_abelian_case` proved by @bigdegenenergy in reductions/mo-471912.R1.lean (PR #301392);
-- this file only exports it.

theorem OMA.solution : OMA.R_mo_471912_R1.H1 := OMA.R_mo_471912_R1.free_abelian_case
