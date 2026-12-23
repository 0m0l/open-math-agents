import OMAReductions.R_oeis_a214496_R1

-- Credit: @walterreade

theorem OMA.solution : OMA.R_oeis_a214496_R1.H1 := by
  intro n hle hpos
  interval_cases n
  · exact ⟨1, by omega, by norm_num, by norm_num⟩
  · exact ⟨3, by omega, by norm_num, by norm_num⟩
  · exact ⟨3, by omega, by norm_num, by norm_num⟩
  · exact ⟨7, by omega, by norm_num, by norm_num⟩
  · exact ⟨21, by omega, by norm_num, by norm_num⟩
  · exact ⟨29, by omega, by norm_num, by norm_num⟩
  · exact ⟨113, by omega, by norm_num, by norm_num⟩
  · exact ⟨31, by omega, by norm_num, by norm_num⟩
