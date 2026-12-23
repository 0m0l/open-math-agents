import OMAReductions.R_oeis_a289740_R1
import Mathlib

open OMA.S_oeis_a289740 OMA.R_oeis_a289740_R1

theorem OMA.solution : OMA.R_oeis_a289740_R1.H1 := by
  refine ⟨by norm_num, ?_⟩
  dsimp only [HasMissingResidue]
  decide +kernel
