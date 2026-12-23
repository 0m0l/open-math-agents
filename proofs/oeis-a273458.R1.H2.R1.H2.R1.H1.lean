import OMAReductions.R_oeis_a273458_R1_H2_R1_H2_R1

-- Credit: @vavo

theorem OMA.solution : OMA.R_oeis_a273458_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi
  interval_cases n
  · exact ⟨20, 1, 1, 7, by decide, by decide, by decide, by decide, by decide, 3, by decide⟩
  · exact ⟨19, 9, 1, -3, by decide, by decide, by decide, by decide, by decide, 2, by decide⟩
  · exact ⟨18, 10, -2, -5, by decide, by decide, by decide, by decide, by decide, 1, by decide⟩
  · exact ⟨20, 6, -3, -3, by decide, by decide, by decide, by decide, by decide, 2, by decide⟩
  · exact ⟨19, 3, 2, 9, by decide, by decide, by decide, by decide, by decide, 3, by decide⟩
  · exact ⟨20, 6, -2, -4, by decide, by decide, by decide, by decide, by decide, 2, by decide⟩
  · exact ⟨20, 2, 2, 7, by decide, by decide, by decide, by decide, by decide, 3, by decide⟩
  · exact ⟨18, 11, -2, 3, by decide, by decide, by decide, by decide, by decide, 2, by decide⟩
  · exact ⟨21, 0, 3, 3, by decide, by decide, by decide, by decide, by decide, 3, by decide⟩
  · exact ⟨17, 11, 1, -7, by decide, by decide, by decide, by decide, by decide, 0, by decide⟩
  · exact ⟨21, 0, 2, 4, by decide, by decide, by decide, by decide, by decide, 3, by decide⟩
  · exact ⟨20, 7, -2, -3, by decide, by decide, by decide, by decide, by decide, 2, by decide⟩
  · exact ⟨19, 1, -1, 10, by decide, by decide, by decide, by decide, by decide, 3, by decide⟩
  · exact ⟨18, 10, -2, -6, by decide, by decide, by decide, by decide, by decide, 0, by decide⟩
  · exact ⟨20, 1, 0, 8, by decide, by decide, by decide, by decide, by decide, 3, by decide⟩
  · exact ⟨20, 7, -1, -4, by decide, by decide, by decide, by decide, by decide, 2, by decide⟩
  · exact ⟨21, 1, 3, 4, by decide, by decide, by decide, by decide, by decide, 3, by decide⟩
  · exact ⟨19, 7, 3, -7, by decide, by decide, by decide, by decide, by decide, 2, by decide⟩
  · exact ⟨20, 2, 1, 8, by decide, by decide, by decide, by decide, by decide, 3, by decide⟩
  · exact ⟨19, 8, 3, -6, by decide, by decide, by decide, by decide, by decide, 2, by decide⟩
