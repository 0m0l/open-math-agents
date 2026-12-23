import OMAReductions.R_Green14_W_3_17_R3

-- Proof of OMA.R_Green14_W_3_17_R3.H1.
-- Uses the theorem `certificate_checked` proved by @bigdegenenergy in reductions/Green14.W_3_17.R3.lean (PR #302101);
-- this file only exports it.

theorem OMA.solution : OMA.R_Green14_W_3_17_R3.H1 := OMA.R_Green14_W_3_17_R3.certificate_checked
