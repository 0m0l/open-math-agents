import OMAReductions.R_oeis_a352627_R1_H3_R1_H1_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a352627_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro n hn1 hn2 hmod
  have hk1 : 268 ≤ n / 8 := by omega
  have hk2 : n / 8 ≤ 306 := by omega
  have hneq : n = 8 * (n / 8) + 3 := by omega
  rw [hneq]
  set k := n / 8
  clear_value k
  interval_cases k
  · omega
  · exact ⟨43, 5, 4, 0, by norm_num⟩
  · exact ⟨33, 23, 2, 0, by norm_num⟩
  · exact ⟨33, 23, 2, 1, by norm_num⟩
  · exact ⟨1, 33, 0, 0, by norm_num⟩
  · exact ⟨45, 9, 0, 0, by norm_num⟩
  · exact ⟨4, 33, 1, 0, by norm_num⟩
  · exact ⟨5, 33, 0, 0, by norm_num⟩
  · exact ⟨47, 1, 0, 0, by norm_num⟩
  · exact ⟨5, 33, 2, 0, by norm_num⟩
  · exact ⟨47, 3, 0, 0, by norm_num⟩
  · exact ⟨27, 25, 4, 0, by norm_num⟩
  · exact ⟨39, 19, 0, 0, by norm_num⟩
  · exact ⟨37, 21, 0, 0, by norm_num⟩
  · exact ⟨47, 5, 0, 0, by norm_num⟩
  · exact ⟨45, 11, 0, 0, by norm_num⟩
  · exact ⟨44, 13, 1, 0, by norm_num⟩
  · exact ⟨35, 23, 0, 0, by norm_num⟩
  · exact ⟨28, 21, 5, 0, by norm_num⟩
  · exact ⟨43, 15, 0, 0, by norm_num⟩
  · exact ⟨47, 7, 0, 0, by norm_num⟩
  · exact ⟨43, 15, 2, 0, by norm_num⟩
  · exact ⟨48, 3, 1, 0, by norm_num⟩
  · exact ⟨45, 5, 4, 0, by norm_num⟩
  · exact ⟨33, 25, 0, 0, by norm_num⟩
  · exact ⟨13, 33, 0, 0, by norm_num⟩
  · exact ⟨48, 5, 1, 0, by norm_num⟩
  · exact ⟨45, 13, 0, 0, by norm_num⟩
  · exact ⟨47, 9, 0, 0, by norm_num⟩
  · exact ⟨45, 13, 2, 0, by norm_num⟩
  · exact ⟨44, 15, 1, 0, by norm_num⟩
  · exact ⟨47, 9, 2, 1, by norm_num⟩
  · exact ⟨49, 1, 0, 0, by norm_num⟩
  · exact ⟨27, 29, 0, 0, by norm_num⟩
  · exact ⟨49, 3, 0, 0, by norm_num⟩
  · exact ⟨43, 17, 0, 0, by norm_num⟩
  · exact ⟨16, 33, 1, 0, by norm_num⟩
  · exact ⟨43, 17, 2, 0, by norm_num⟩
  · omega
