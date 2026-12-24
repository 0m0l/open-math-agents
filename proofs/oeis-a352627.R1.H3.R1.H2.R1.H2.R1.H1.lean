import OMAReductions.R_oeis_a352627_R1_H3_R1_H2_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a352627_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro n hn1 hn2 hmod
  have hk1 : 268 ≤ n / 8 := by omega
  have hk2 : n / 8 ≤ 306 := by omega
  have hneq : n = 8 * (n / 8) + 7 := by omega
  rw [hneq]
  set k := n / 8
  clear_value k
  interval_cases k
  · exact ⟨30, 25, 1, 0, by norm_num⟩
  · exact ⟨45, 8, 1, 1, by norm_num⟩
  · exact ⟨46, 5, 1, 0, by norm_num⟩
  · exact ⟨39, 18, 1, 1, by norm_num⟩
  · exact ⟨2, 33, 1, 0, by norm_num⟩
  · exact ⟨45, 9, 0, 1, by norm_num⟩
  · exact ⟨46, 1, 3, 0, by norm_num⟩
  · exact ⟨5, 33, 0, 1, by norm_num⟩
  · exact ⟨46, 7, 1, 0, by norm_num⟩
  · exact ⟨47, 2, 1, 1, by norm_num⟩
  · exact ⟨30, 25, 3, 0, by norm_num⟩
  · exact ⟨41, 6, 3, 3, by norm_num⟩
  · exact ⟨18, 31, 1, 0, by norm_num⟩
  · exact ⟨37, 21, 0, 1, by norm_num⟩
  · exact ⟨2, 33, 3, 0, by norm_num⟩
  · exact ⟨45, 11, 0, 1, by norm_num⟩
  · exact ⟨46, 9, 1, 0, by norm_num⟩
  · exact ⟨35, 23, 0, 1, by norm_num⟩
  · exact ⟨46, 7, 3, 0, by norm_num⟩
  · exact ⟨43, 15, 0, 1, by norm_num⟩
  · exact ⟨38, 11, 5, 0, by norm_num⟩
  · exact ⟨45, 12, 1, 1, by norm_num⟩
  · exact ⟨38, 21, 1, 0, by norm_num⟩
  · exact ⟨41, 18, 1, 1, by norm_num⟩
  · exact ⟨42, 17, 1, 0, by norm_num⟩
  · exact ⟨13, 33, 0, 1, by norm_num⟩
  · exact ⟨46, 11, 1, 0, by norm_num⟩
  · exact ⟨45, 13, 0, 1, by norm_num⟩
  · exact ⟨14, 33, 1, 0, by norm_num⟩
  · exact ⟨35, 24, 1, 1, by norm_num⟩
  · exact ⟨42, 1, 5, 0, by norm_num⟩
  · exact ⟨9, 34, 1, 1, by norm_num⟩
  · exact ⟨34, 25, 1, 0, by norm_num⟩
  · exact ⟨27, 29, 0, 1, by norm_num⟩
  · exact ⟨42, 17, 3, 0, by norm_num⟩
  · exact ⟨43, 17, 0, 1, by norm_num⟩
  · exact ⟨46, 11, 3, 0, by norm_num⟩
  · exact ⟨33, 26, 1, 1, by norm_num⟩
  · omega
