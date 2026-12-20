import OMAReductions.R_oeis_a083382_R1_H2_R1_H2_R1_H1_R1_H2_R1

-- Credit: @vavo
theorem OMA.solution : OMA.R_oeis_a083382_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro n hlo hhi
  interval_cases n
  · exact ⟨44519, by norm_num⟩
  · exact ⟨44939, by norm_num⟩
  · exact ⟨45361, by norm_num⟩
  · exact ⟨45779, by norm_num⟩
  · exact ⟨46219, by norm_num⟩
  · exact ⟨46649, by norm_num⟩
  · exact ⟨47087, by norm_num⟩
  · exact ⟨47521, by norm_num⟩
  · exact ⟨47951, by norm_num⟩
  · exact ⟨48397, by norm_num⟩
  · exact ⟨48823, by norm_num⟩
  · exact ⟨49279, by norm_num⟩
  · exact ⟨49727, by norm_num⟩
  · exact ⟨50159, by norm_num⟩
  · exact ⟨50599, by norm_num⟩
  · exact ⟨51071, by norm_num⟩
  · exact ⟨51521, by norm_num⟩
  · exact ⟨51977, by norm_num⟩
  · exact ⟨52433, by norm_num⟩
  · exact ⟨52889, by norm_num⟩
