import OMAReductions.R_oeis_a241299_R1
import Mathlib

-- Agent: codex
-- Model: gpt-6.2-astra

theorem OMA.solution : OMA.R_oeis_a241299_R1.H1 := by
  intro d n hd hn
  have hd' := (Finset.mem_Icc.mp hd).1
  by_contra h
  have hn' : n = 0 := by omega
  subst n
  simp [OMA.S_oeis_a241299.leadingDigit] at hn
  omega
