import OMAReductions.R_OeisA196697_conjecture_1_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_OeisA196697_conjecture_1_R1_H2_R1.H1 := by
  intro n _ hn
  subst hn
  simp only [OeisA196697.a]
  apply Finset.card_pos.mpr
  refine ⟨8388617, ?_⟩
  rw [Finset.mem_filter]
  refine ⟨?_, by norm_num⟩
  rw [Finset.mem_biUnion]
  refine ⟨3, by simp, ?_⟩
  first | simp | decide | norm_num
