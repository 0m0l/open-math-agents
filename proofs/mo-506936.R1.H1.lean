import OMAReductions.R_mo_506936_R1

-- Proof of OMA.R_mo_506936_R1.H1.
-- Uses the theorem `totallyDisconnectedCase` proved by @bigdegenenergy in reductions/mo-506936.R1.lean (PR #301410);
-- this file only exports it.

theorem OMA.solution : OMA.R_mo_506936_R1.H1 := OMA.R_mo_506936_R1.totallyDisconnectedCase
