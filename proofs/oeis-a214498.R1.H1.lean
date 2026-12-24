import OMAReductions.R_oeis_a214498_R1

-- Credit: @walterreade

theorem OMA.solution : OMA.R_oeis_a214498_R1.H1 := by
  intro n hle hpos
  interval_cases n
  · exact ⟨0, by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact ⟨12, by norm_num, by norm_num⟩
  · exact ⟨78, by norm_num, by norm_num⟩
  · exact ⟨18, by norm_num, by norm_num⟩
  · exact ⟨18, by norm_num, by norm_num⟩
  · exact ⟨141, by norm_num, by norm_num⟩
  · exact ⟨18, by norm_num, by norm_num⟩
  · exact ⟨54, by norm_num, by norm_num⟩
