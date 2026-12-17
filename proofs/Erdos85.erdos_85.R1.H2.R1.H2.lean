import OMAReductions.R_Erdos85_erdos_85_R1_H2_R1
import Mathlib

-- Step Erdos85.erdos_85.R1.H2.R1.H2: hypothesis H2 of reduction Erdos85.erdos_85.R1.H2.R1

/-!
# Erdos85.erdos_85.R1.H2.R1.H2

This is the lemma `lt_threshold_iff` proved in the merged parent reduction.
-/

theorem OMA.solution : OMA.R_Erdos85_erdos_85_R1_H2_R1.H2 :=
  fun n d => OMA.R_Erdos85_erdos_85_R1.lt_threshold_iff
