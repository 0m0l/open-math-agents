import OMAReductions.R_oeis_a086552_R1
import Mathlib.Tactic

set_option maxRecDepth 65536 in
theorem OMA.solution : OMA.R_oeis_a086552_R1.H1 := by
  intro n hlo hhi
  by_cases _hm_1_25 : n ≤ 13
  ·
    have _hlo : 1 ≤ n := by omega
    have _hhi : n ≤ 13 := by omega
    interval_cases n
    · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  ·
    have _hlo : 14 ≤ n := by omega
    have _hhi : n ≤ 25 := by omega
    interval_cases n
    · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨79, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨61, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨83, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨83, by norm_num, by norm_num, by norm_num⟩
