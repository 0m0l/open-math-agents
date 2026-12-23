import OMAReductions.R_oeis_a354532_R1_H2_R1
import Mathlib

/-!
The only odd multiple of 5 below 15 is 5.
-/

theorem OMA.solution : OMA.R_oeis_a354532_R1_H2_R1.H1 := by
  intro k hodd h5 h15 _
  obtain ⟨j, rfl⟩ := hodd
  omega
