import OMAReductions.R_oeis_a352627_R1_H3_R1_H2_R1_H2_R1

-- Subtract the quartic part before looking for a representation by a² + 2b².
private abbrev Row (i : ℕ) : Prop :=
  let n := 8 * i + 7
  ∃ a b c d : ℕ, a^2+2*b^2+c^4+4*d^4+c^2*d^2=n

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases268 (i : ℕ) (lo : 268 ≤ i) (hi : i ≤ 282) : Row i := by
  interval_cases i
  · exact ⟨33, 23, 0, 1, rfl⟩
  · exact ⟨45, 8, 1, 1, rfl⟩
  · exact ⟨41, 9, 0, 3, rfl⟩
  · exact ⟨43, 1, 0, 3, rfl⟩
  · exact ⟨1, 33, 0, 1, rfl⟩
  · exact ⟨45, 9, 0, 1, rfl⟩
  · exact ⟨25, 25, 0, 3, rfl⟩
  · exact ⟨5, 33, 0, 1, rfl⟩
  · exact ⟨47, 1, 0, 1, rfl⟩
  · exact ⟨43, 5, 0, 3, rfl⟩
  · exact ⟨47, 3, 0, 1, rfl⟩
  · exact ⟨41, 6, 3, 3, rfl⟩
  · exact ⟨39, 19, 0, 1, rfl⟩
  · exact ⟨37, 21, 0, 1, rfl⟩
  · exact ⟨47, 5, 0, 1, rfl⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases283 (i : ℕ) (lo : 283 ≤ i) (hi : i ≤ 297) : Row i := by
  interval_cases i
  · exact ⟨45, 11, 0, 1, rfl⟩
  · exact ⟨46, 9, 1, 0, rfl⟩
  · exact ⟨35, 23, 0, 1, rfl⟩
  · exact ⟨39, 15, 0, 3, rfl⟩
  · exact ⟨43, 15, 0, 1, rfl⟩
  · exact ⟨47, 7, 0, 1, rfl⟩
  · exact ⟨45, 12, 1, 1, rfl⟩
  · exact ⟨9, 31, 0, 3, rfl⟩
  · exact ⟨43, 9, 0, 3, rfl⟩
  · exact ⟨33, 25, 0, 1, rfl⟩
  · exact ⟨13, 33, 0, 1, rfl⟩
  · exact ⟨46, 11, 1, 0, rfl⟩
  · exact ⟨45, 13, 0, 1, rfl⟩
  · exact ⟨47, 9, 0, 1, rfl⟩
  · exact ⟨35, 24, 1, 1, rfl⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases298 (i : ℕ) (lo : 298 ≤ i) (hi : i ≤ 305) : Row i := by
  interval_cases i
  · exact ⟨48, 3, 1, 2, rfl⟩
  · exact ⟨45, 5, 0, 3, rfl⟩
  · exact ⟨49, 1, 0, 1, rfl⟩
  · exact ⟨27, 29, 0, 1, rfl⟩
  · exact ⟨49, 3, 0, 1, rfl⟩
  · exact ⟨43, 17, 0, 1, rfl⟩
  · exact ⟨49, 4, 1, 1, rfl⟩
  · exact ⟨45, 7, 0, 3, rfl⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 268 ≤ i) (hi : i ≤ 305) : Row i := by
  by_cases hb268 : i ≤ 282
  · exact cases268 i (by omega) hb268
  by_cases hb283 : i ≤ 297
  · exact cases283 i (by omega) hb283
  exact cases298 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a352627_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi hm
  have he : n = 8 * (n / 8) + 7 := by omega
  have h := allCases (n / 8) (by omega) (by omega)
  unfold Row at h
  rw [← he] at h
  exact h
