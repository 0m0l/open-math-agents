import OMAReductions.R_oeis_a213883_R1

-- Credit: @walterreade

theorem OMA.solution : OMA.R_oeis_a213883_R1.H1 := by
  intro n hle hge
  interval_cases n
  · exact ⟨1, 1, by omega, by omega, by norm_num⟩
  · exact ⟨1, 4, by omega, by omega, by norm_num⟩
  · exact ⟨1, 1, by omega, by omega, by norm_num⟩
  · exact ⟨1, 2, by omega, by omega, by norm_num⟩
  · exact ⟨1, 2, by omega, by omega, by norm_num⟩
  · exact ⟨1, 5, by omega, by omega, by norm_num⟩
