import OMAReductions.R_oeis_a323381_R1

open OMA.S_oeis_a323381 in
theorem OMA.solution : OMA.R_oeis_a323381_R1.H1 := by
  intro n h1 h2
  obtain ⟨k, rfl⟩ := h2
  have hk : k ≤ 49 := by omega
  interval_cases k
  · exact ⟨-1, 0, 0, by norm_num [Q]⟩
  · exact ⟨-1, -1, 0, by norm_num [Q]⟩
  · exact ⟨-1, 0, 1, by norm_num [Q]⟩
  · exact ⟨-2, 0, 1, by norm_num [Q]⟩
  · exact ⟨-3, 0, 0, by norm_num [Q]⟩
  · exact ⟨-3, -1, 0, by norm_num [Q]⟩
  · exact ⟨-3, -1, 1, by norm_num [Q]⟩
  · exact ⟨-2, -2, 1, by norm_num [Q]⟩
  · exact ⟨-4, 0, 1, by norm_num [Q]⟩
  · exact ⟨-4, -1, 1, by norm_num [Q]⟩
  · exact ⟨-1, -1, 2, by norm_num [Q]⟩
  · exact ⟨-3, 0, 2, by norm_num [Q]⟩
  · exact ⟨-5, 0, 0, by norm_num [Q]⟩
  · exact ⟨-5, -1, 0, by norm_num [Q]⟩
  · exact ⟨-3, -3, 1, by norm_num [Q]⟩
  · exact ⟨-3, -2, 2, by norm_num [Q]⟩
  · exact ⟨-5, -2, 0, by norm_num [Q]⟩
  · exact ⟨-6, 0, 1, by norm_num [Q]⟩
  · exact ⟨-6, -1, 1, by norm_num [Q]⟩
  · exact ⟨-2, -4, 1, by norm_num [Q]⟩
  · exact ⟨-3, -4, 0, by norm_num [Q]⟩
  · exact ⟨-6, -2, 1, by norm_num [Q]⟩
  · exact ⟨-3, 0, 3, by norm_num [Q]⟩
  · exact ⟨-7, 0, 1, by norm_num [Q]⟩
  · exact ⟨-7, -1, 1, by norm_num [Q]⟩
  · exact ⟨-7, -1, 0, by norm_num [Q]⟩
  · exact ⟨-6, -3, 1, by norm_num [Q]⟩
  · exact ⟨-7, -2, 1, by norm_num [Q]⟩
  · exact ⟨-7, -2, 0, by norm_num [Q]⟩
  · exact ⟨-3, -5, 0, by norm_num [Q]⟩
  · exact ⟨-8, 0, 1, by norm_num [Q]⟩
  · exact ⟨-8, -1, 1, by norm_num [Q]⟩
  · exact ⟨-7, -3, 1, by norm_num [Q]⟩
  · exact ⟨-7, -3, 0, by norm_num [Q]⟩
  · exact ⟨-8, -2, 1, by norm_num [Q]⟩
  · exact ⟨-6, -2, 3, by norm_num [Q]⟩
  · exact ⟨-7, -3, 2, by norm_num [Q]⟩
  · exact ⟨-7, -1, 3, by norm_num [Q]⟩
  · exact ⟨-9, 0, 1, by norm_num [Q]⟩
  · exact ⟨-9, -1, 1, by norm_num [Q]⟩
  · exact ⟨-9, 0, 0, by norm_num [Q]⟩
  · exact ⟨-9, -1, 0, by norm_num [Q]⟩
  · exact ⟨-9, -2, 1, by norm_num [Q]⟩
  · exact ⟨-8, -1, 3, by norm_num [Q]⟩
  · exact ⟨-9, -2, 0, by norm_num [Q]⟩
  · exact ⟨-9, -2, 2, by norm_num [Q]⟩
  · exact ⟨-8, -4, 1, by norm_num [Q]⟩
  · exact ⟨-10, 0, 1, by norm_num [Q]⟩
  · exact ⟨-10, -1, 1, by norm_num [Q]⟩
  · exact ⟨-9, -3, 0, by norm_num [Q]⟩
