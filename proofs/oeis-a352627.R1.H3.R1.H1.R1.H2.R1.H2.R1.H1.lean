import OMAReductions.R_oeis_a352627_R1_H3_R1_H1_R1_H2_R1_H2_R1

-- Credit: @vavo

theorem OMA.solution : OMA.R_oeis_a352627_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi hr
  obtain ⟨k, hk, hu, rfl⟩ : ∃ k : ℕ, 306 ≤ k ∧ k ≤ 343 ∧ n = 8*k + 3 :=
    ⟨n / 8, by omega, by omega, by omega⟩
  interval_cases k
  · exact ⟨49, 5, 0, 0, by decide⟩
  · exact ⟨46, 9, 3, 2, by decide⟩
  · exact ⟨49, 5, 2, 0, by decide⟩
  · exact ⟨49, 5, 2, 1, by decide⟩
  · exact ⟨49, 3, 0, 2, by decide⟩
  · exact ⟨45, 15, 2, 0, by decide⟩
  · exact ⟨49, 7, 0, 0, by decide⟩
  · exact ⟨45, 7, 4, 2, by decide⟩
  · exact ⟨49, 7, 2, 0, by decide⟩
  · exact ⟨49, 7, 2, 1, by decide⟩
  · exact ⟨33, 23, 4, 2, by decide⟩
  · exact ⟨46, 11, 3, 2, by decide⟩
  · exact ⟨49, 5, 2, 2, by decide⟩
  · exact ⟨43, 15, 4, 0, by decide⟩
  · exact ⟨49, 9, 0, 0, by decide⟩
  · exact ⟨50, 1, 1, 2, by decide⟩
  · exact ⟨49, 9, 2, 0, by decide⟩
  · exact ⟨50, 3, 1, 2, by decide⟩
  · exact ⟨49, 7, 2, 2, by decide⟩
  · exact ⟨51, 1, 0, 0, by decide⟩
  · exact ⟨47, 13, 0, 2, by decide⟩
  · exact ⟨51, 3, 0, 0, by decide⟩
  · exact ⟨51, 1, 2, 1, by decide⟩
  · exact ⟨51, 3, 2, 0, by decide⟩
  · exact ⟨51, 3, 2, 1, by decide⟩
  · exact ⟨51, 5, 0, 0, by decide⟩
  · exact ⟨49, 11, 2, 0, by decide⟩
  · exact ⟨51, 5, 2, 0, by decide⟩
  · exact ⟨51, 5, 2, 1, by decide⟩
  · exact ⟨51, 3, 0, 2, by decide⟩
  · exact ⟨47, 7, 4, 2, by decide⟩
  · exact ⟨51, 7, 0, 0, by decide⟩
  · exact ⟨52, 1, 1, 0, by decide⟩
  · exact ⟨51, 7, 2, 0, by decide⟩
  · exact ⟨52, 3, 1, 0, by decide⟩
  · exact ⟨50, 9, 1, 2, by decide⟩
  · exact ⟨49, 13, 0, 0, by decide⟩
  · exact ⟨51, 5, 2, 2, by decide⟩
