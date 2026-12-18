import OMAReductions.R_oeis_a185455_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a185455_R1.H1 := by
  intro M hM
  refine ⟨160, lt_of_le_of_lt hM ?_⟩
  decide +kernel
