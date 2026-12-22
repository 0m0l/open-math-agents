import OMAReductions.R_mo_423819_R1

-- Proof of OMA.R_mo_423819_R1.H1.
-- Uses the theorem `semisimple_case` proved by @bigdegenenergy in reductions/mo-423819.R1.lean (PR #301184);
-- this file only exports it.

theorem OMA.solution : OMA.R_mo_423819_R1.H1 := OMA.R_mo_423819_R1.semisimple_case
