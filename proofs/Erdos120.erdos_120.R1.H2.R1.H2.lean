import OMAReductions.R_Erdos120_erdos_120_R1_H2_R1
import Mathlib

/-!
# Step `Erdos120.erdos_120.R1.H2.R1.H2`

Goodness is upward closed: this is the merged lemma `good_mono` of
`reductions/Erdos120.erdos_120.R1.lean`.
-/

theorem OMA.solution : OMA.R_Erdos120_erdos_120_R1_H2_R1.H2 :=
  fun h hB => OMA.R_Erdos120_erdos_120_R1.good_mono h hB
