import OMAReductions.R_oeis_a111151_R1_H2_R1_H2_R1

-- Credit: @vavo
theorem OMA.solution : OMA.R_oeis_a111151_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi
  interval_cases n
  · exact ⟨201, 61, 1, 8, by decide⟩
  · exact ⟨68, 66, 4, 6, by decide⟩
  · exact ⟨112, 66, 3, 2, by decide⟩
  · exact ⟨69, 65, 12, 2, by decide⟩
  · exact ⟨107, 63, 14, 3, by decide⟩
  · exact ⟨248, 62, 3, 3, by decide⟩
  · exact ⟨90, 65, 5, 7, by decide⟩
  · exact ⟨229, 61, 12, 0, by decide⟩
  · exact ⟨108, 63, 14, 2, by decide⟩
  · exact ⟨52, 63, 11, 8, by decide⟩
  · exact ⟨68, 64, 5, 8, by decide⟩
  · exact ⟨93, 65, 3, 7, by decide⟩
  · exact ⟨159, 65, 4, 1, by decide⟩
  · exact ⟨191, 64, 6, 3, by decide⟩
  · exact ⟨159, 65, 2, 3, by decide⟩
  · exact ⟨134, 65, 9, 4, by decide⟩
  · exact ⟨41, 65, 12, 5, by decide⟩
  · exact ⟨60, 66, 6, 6, by decide⟩
  · exact ⟨195, 64, 0, 0, by decide⟩
  · exact ⟨105, 66, 5, 4, by decide⟩
