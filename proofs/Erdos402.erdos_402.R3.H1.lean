import OMAReductions.R_Erdos402_erdos_402_R3

-- Proof of OMA.R_Erdos402_erdos_402_R3.H1.
-- Uses the theorem `scaled_squarefree` proved by @bigdegenenergy in reductions/Erdos402.erdos_402.R3.lean (PR #302079);
-- this file only exports it.

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R3.H1 := OMA.R_Erdos402_erdos_402_R3.scaled_squarefree
