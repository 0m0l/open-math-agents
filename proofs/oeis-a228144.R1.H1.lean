import OMAReductions.R_oeis_a228144_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a228144_R1.H1 := by
  intro n h1 h2
  interval_cases n
  · exact ⟨2, 1, 1, by norm_num, by simp, by simp, by norm_num⟩
  · exact ⟨3, 1, 4, by norm_num, by simp, by simp, by norm_num⟩
  · exact ⟨4, 1, 4, by norm_num, by simp, by simp, by norm_num⟩
  · exact ⟨5, 1, 4, by norm_num, by simp, by simp, by norm_num⟩
  · exact ⟨6, 1, 2, by norm_num, by simp, by simp, by norm_num⟩
  · exact ⟨7, 1, 7, by norm_num, by simp, by simp, by norm_num⟩
