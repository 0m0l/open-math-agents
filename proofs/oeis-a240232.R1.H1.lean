import OMAReductions.R_oeis_a240232_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a240232_R1.H1 := by
  intro p hp hpp
  interval_cases p <;> first | (exfalso; revert hpp; norm_num; done) | (refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨12, ?_, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨30, ?_, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨18, ?_, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨24, ?_, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨42, ?_, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨36, ?_, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨54, ?_, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨28, ?_, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨16, ?_, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨66, ?_, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨78, ?_, ?_, ?_⟩ <;> norm_num; done)
