import OMAReductions.R_mo_425917_R2

-- Proof of OMA.R_mo_425917_R2.H1.
-- Uses the theorem `uniform_case` proved by @bigdegenenergy in reductions/mo-425917.R2.lean (PR #301187);
-- this file only exports it.

theorem OMA.solution : OMA.R_mo_425917_R2.H1 := OMA.R_mo_425917_R2.uniform_case
