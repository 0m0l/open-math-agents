import OMAReductions.R_oeis_a352627_R1_H3_R1_H1_R1_H2_R1

-- Subtract the quartic part before looking for a representation by a² + 2b².
private abbrev Row (i : ℕ) : Prop :=
  let n := 8 * i + 3
  ∃ a b c d : ℕ, a^2+2*b^2+c^4+4*d^4+c^2*d^2=n

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases269 (i : ℕ) (lo : 269 ≤ i) (hi : i ≤ 283) : Row i := by
  interval_cases i
  · exact ⟨43, 11, 0, 2, rfl⟩
  · exact ⟨39, 17, 0, 2, rfl⟩
  · exact ⟨35, 21, 0, 2, rfl⟩
  · exact ⟨1, 33, 0, 0, rfl⟩
  · exact ⟨45, 9, 0, 0, rfl⟩
  · exact ⟨41, 15, 0, 2, rfl⟩
  · exact ⟨5, 33, 0, 0, rfl⟩
  · exact ⟨47, 1, 0, 0, rfl⟩
  · exact ⟨30, 25, 1, 2, rfl⟩
  · exact ⟨47, 3, 0, 0, rfl⟩
  · exact ⟨46, 5, 1, 2, rfl⟩
  · exact ⟨39, 19, 0, 0, rfl⟩
  · exact ⟨37, 21, 0, 0, rfl⟩
  · exact ⟨47, 5, 0, 0, rfl⟩
  · exact ⟨45, 11, 0, 0, rfl⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases284 (i : ℕ) (lo : 284 ≤ i) (hi : i ≤ 298) : Row i := by
  interval_cases i
  · exact ⟨47, 1, 0, 2, rfl⟩
  · exact ⟨35, 23, 0, 0, rfl⟩
  · exact ⟨47, 3, 0, 2, rfl⟩
  · exact ⟨43, 15, 0, 0, rfl⟩
  · exact ⟨47, 7, 0, 0, rfl⟩
  · exact ⟨37, 21, 0, 2, rfl⟩
  · exact ⟨47, 5, 0, 2, rfl⟩
  · exact ⟨45, 11, 0, 2, rfl⟩
  · exact ⟨33, 25, 0, 0, rfl⟩
  · exact ⟨13, 33, 0, 0, rfl⟩
  · exact ⟨33, 11, 0, 4, rfl⟩
  · exact ⟨45, 13, 0, 0, rfl⟩
  · exact ⟨47, 9, 0, 0, rfl⟩
  · exact ⟨45, 13, 2, 0, rfl⟩
  · exact ⟨44, 15, 1, 0, rfl⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases299 (i : ℕ) (lo : 299 ≤ i) (hi : i ≤ 305) : Row i := by
  interval_cases i
  · exact ⟨37, 1, 0, 4, rfl⟩
  · exact ⟨49, 1, 0, 0, rfl⟩
  · exact ⟨27, 29, 0, 0, rfl⟩
  · exact ⟨49, 3, 0, 0, rfl⟩
  · exact ⟨43, 17, 0, 0, rfl⟩
  · exact ⟨47, 9, 0, 2, rfl⟩
  · exact ⟨37, 5, 0, 4, rfl⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 269 ≤ i) (hi : i ≤ 305) : Row i := by
  by_cases hb269 : i ≤ 283
  · exact cases269 i (by omega) hb269
  by_cases hb284 : i ≤ 298
  · exact cases284 i (by omega) hb284
  exact cases299 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a352627_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro n hlo hhi hm
  have he : n = 8 * (n / 8) + 3 := by omega
  have h := allCases (n / 8) (by omega) (by omega)
  unfold Row at h
  rw [← he] at h
  exact h
