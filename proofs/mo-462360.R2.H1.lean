import OMAReductions.R_mo_462360_R2

-- Proof of OMA.R_mo_462360_R2.H1.
-- Uses the theorem `affine_case` proved by @bigdegenenergy in reductions/mo-462360.R2.lean (PR #301298);
-- this file only exports it.

theorem OMA.solution : OMA.R_mo_462360_R2.H1 := OMA.R_mo_462360_R2.affine_case
