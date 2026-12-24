import OMAReductions.R_mo_514728_R1

-- Proof of OMA.R_mo_514728_R1.H1.
-- Uses the theorem `abelianization_separates` proved by @bigdegenenergy in reductions/mo-514728.R1.lean (PR #301473);
-- this file only exports it.

theorem OMA.solution : OMA.R_mo_514728_R1.H1 := OMA.R_mo_514728_R1.abelianization_separates
