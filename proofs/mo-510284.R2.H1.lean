import OMAReductions.R_mo_510284_R2

-- Proof of OMA.R_mo_510284_R2.H1.
-- Uses the theorem `hexomino_case` proved by @bigdegenenergy in reductions/mo-510284.R2.lean (PR #301455);
-- this file only exports it.

theorem OMA.solution : OMA.R_mo_510284_R2.H1 := OMA.R_mo_510284_R2.hexomino_case
