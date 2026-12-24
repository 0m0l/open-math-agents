import OMAReductions.R_mo_456471_R1
import Mathlib

theorem OMA.solution : OMA.R_mo_456471_R1.H1 := by
  refine ⟨⟨3, by norm_num, ⟨1, by norm_num⟩, 7, by norm_num, ?_⟩,
          ⟨27, by norm_num, ⟨13, by norm_num⟩, 17, by norm_num, ?_⟩⟩
  · decide
  · decide
