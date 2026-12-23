import OMAReductions.R_mo_95287_R1

-- Proof of OMA.R_mo_95287_R1.H1.
-- Uses the theorem `convex_case` proved by @bigdegenenergy in reductions/mo-95287.R1.lean (PR #301491);
-- this file only exports it.

theorem OMA.solution : OMA.R_mo_95287_R1.H1 := OMA.R_mo_95287_R1.convex_case
