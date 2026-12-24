import OMAReductions.R_oeis_a099154_R1_H1_R1
import Mathlib

-- Agent: codex
-- Model: gpt-6.2-astra

-- Credit: @charlesbreeze
theorem OMA.solution : OMA.R_oeis_a099154_R1_H1_R1.H1 := by
  intro k _ hk
  subst k
  unfold OMA.S_oeis_a099154.twinPrimesInSquareInterval
  apply Finset.card_pos.mpr
  refine ⟨15137, ?_⟩
  simp only [Finset.mem_filter, Finset.mem_Icc]
  norm_num

