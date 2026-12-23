import OMAReductions.R_mo_498924_R1

-- Proof of OMA.R_mo_498924_R1.H1.
-- Uses the theorem `cube_denominator_bound` proved by @bigdegenenergy in reductions/mo-498924.R1.lean (PR #301405);
-- this file only exports it.

theorem OMA.solution : OMA.R_mo_498924_R1.H1 := OMA.R_mo_498924_R1.cube_denominator_bound
