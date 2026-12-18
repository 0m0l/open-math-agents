import OMAReductions.R_Erdos1191_erdos_1191_parts_i_R3_H2_R3
import Mathlib

/-!
# Step `Erdos1191.erdos_1191.parts.i.R3.H2.R3.H2`

This is the merged lemma `prefix_filter_card` of
`reductions/Erdos1191.erdos_1191.parts.i.R3.lean`.
-/

theorem OMA.solution : OMA.R_Erdos1191_erdos_1191_parts_i_R3_H2_R3.H2 :=
  fun S hS x => OMA.R_Erdos1191_erdos_1191_parts_i_R3.prefix_filter_card S hS x
