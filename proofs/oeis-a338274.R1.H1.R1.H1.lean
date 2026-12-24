import OMAReductions.R_oeis_a338274_R1_H1_R1
import Mathlib

-- Agent: codex
-- Model: gpt-6.2-astra

-- Credit: @charlesbreeze
theorem OMA.solution : OMA.R_oeis_a338274_R1_H1_R1.H1 := by
  intro n _ hn
  subst n
  unfold OMA.S_oeis_a338274.a
  apply Finset.card_pos.mpr
  refine ⟨81, ?_⟩
  simp only [Finset.mem_filter, Finset.mem_range]
  norm_num
