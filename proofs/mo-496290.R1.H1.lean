import OMAReductions.R_mo_496290_R1

-- Proof of OMA.R_mo_496290_R1.H1.
-- Uses the theorem `point_transitive_excluded` proved by @bigdegenenergy in reductions/mo-496290.R1.lean (PR #301401);
-- this file only exports it.

theorem OMA.solution : OMA.R_mo_496290_R1.H1 := OMA.R_mo_496290_R1.point_transitive_excluded
