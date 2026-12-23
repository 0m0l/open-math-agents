import OMAReductions.R_mo_496091_R1

-- Proof of OMA.R_mo_496091_R1.H1.
-- Uses the theorem `rank_two_formula` proved by @bigdegenenergy in reductions/mo-496091.R1.lean (PR #301399);
-- this file only exports it.

theorem OMA.solution : OMA.R_mo_496091_R1.H1 := OMA.R_mo_496091_R1.rank_two_formula
