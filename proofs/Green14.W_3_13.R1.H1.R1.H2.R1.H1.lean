import OMAReductions.R_Green14_W_3_13_R1_H1_R1_H2_R1
import Mathlib

/-- Positions 78 and 91 force 65 to be red. The odd progression from 65 to 89
is then entirely red, contradicting the required white point in every such progression. -/
theorem OMA.solution : OMA.R_Green14_W_3_13_R1_H1_R1_H2_R1.H1 := by
  intro c hf hh ⟨_, h78, h91, hl, hr⟩
  have := hf 65 78 91
  obtain ⟨i, hi⟩ := hh 65 2 (by decide) (by decide)
  fin_cases i <;> simp_all
