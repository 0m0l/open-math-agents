import OMAReductions.R_mo_490165_R1

-- Proof of OMA.R_mo_490165_R1.H1.
-- Uses the theorem `abelianCentralizer` proved by @bigdegenenergy in reductions/mo-490165.R1.lean (PR #301748);
-- this file only exports it.

theorem OMA.solution : OMA.R_mo_490165_R1.H1 := OMA.R_mo_490165_R1.abelianCentralizer
