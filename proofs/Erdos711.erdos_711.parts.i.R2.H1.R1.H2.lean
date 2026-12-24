import OMAReductions.R_Erdos711_erdos_711_parts_i_R2_H1_R1
import Mathlib

/-!
# Proof of `Erdos711.erdos_711.parts.i.R2.H1.R1.H2`

The merged reduction file already proves this hypothesis as `interval_large_hall`;
this file records it as the step proof.
-/

theorem OMA.solution : OMA.R_Erdos711_erdos_711_parts_i_R2_H1_R1.H2 :=
  fun n m L hn D h => OMA.R_Erdos711_erdos_711_parts_i_R2_H1_R1.interval_large_hall n m L hn D h
