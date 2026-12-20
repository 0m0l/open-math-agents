import OMAReductions.R_oeis_a349787_R1_H2_R1_H2_R1

-- Credit: @vavo
theorem OMA.solution : OMA.R_oeis_a349787_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi
  interval_cases n
  · exact ⟨19, 6, 1, 1, 2, by decide⟩
  · exact ⟨20, 0, 0, 0, 3, by decide⟩
  · exact ⟨20, 1, 0, 0, 3, by decide⟩
  · exact ⟨20, 1, 1, 0, 3, by decide⟩
  · exact ⟨20, 1, 1, 1, 3, by decide⟩
  · exact ⟨20, 2, 0, 0, 2, by decide⟩
  · exact ⟨20, 2, 1, 0, 2, by decide⟩
  · exact ⟨20, 2, 1, 1, 2, by decide⟩
  · exact ⟨20, 2, 2, 0, 2, by decide⟩
  · exact ⟨20, 2, 2, 1, 2, by decide⟩
  · exact ⟨20, 3, 0, 0, 2, by decide⟩
  · exact ⟨20, 3, 1, 0, 2, by decide⟩
  · exact ⟨20, 3, 1, 1, 2, by decide⟩
  · exact ⟨20, 3, 2, 0, 2, by decide⟩
  · exact ⟨20, 3, 2, 1, 2, by decide⟩
  · exact ⟨20, 2, 3, 2, 2, by decide⟩
  · exact ⟨20, 3, 2, 2, 2, by decide⟩
  · exact ⟨20, 4, 0, 0, 2, by decide⟩
  · exact ⟨20, 4, 1, 0, 2, by decide⟩
  · exact ⟨20, 4, 1, 1, 2, by decide⟩
