import OMAReductions.R_oeis_a087564_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a087564_R1.H2 := by
  intro p hp
  haveI : Fact p.Prime := ⟨hp⟩
  exact ZMod.wilsons_lemma p
