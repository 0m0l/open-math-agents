import OMAReductions.R_oeis_a352627_R1_H3_R1_H2_R1_H2_R1_H2_R1

-- Four-variable representations in one residue class.
private abbrev Row (i : ℕ) : Prop :=
  ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 8*i+7

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases306 (i : ℕ) (lo : 306 ≤ i) (hi : i ≤ 320) : Row i := by
  interval_cases i
  · exact ⟨1, 0, 7, 1, rfl⟩
  · exact ⟨1, 2, 7, 1, rfl⟩
  · exact ⟨0, 29, 5, 2, rfl⟩
  · exact ⟨5, 0, 7, 1, rfl⟩
  · exact ⟨1, 4, 7, 1, rfl⟩
  · exact ⟨3, 4, 7, 1, rfl⟩
  · exact ⟨1, 1, 0, 5, rfl⟩
  · exact ⟨3, 1, 0, 5, rfl⟩
  · exact ⟨0, 35, 1, 2, rfl⟩
  · exact ⟨1, 0, 1, 5, rfl⟩
  · exact ⟨1, 2, 1, 5, rfl⟩
  · exact ⟨3, 2, 1, 5, rfl⟩
  · exact ⟨1, 5, 0, 5, rfl⟩
  · exact ⟨1, 4, 1, 5, rfl⟩
  · exact ⟨2, 9, 7, 0, rfl⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases321 (i : ℕ) (lo : 321 ≤ i) (hi : i ≤ 335) : Row i := by
  interval_cases i
  · exact ⟨5, 5, 0, 5, rfl⟩
  · exact ⟨1, 8, 7, 1, rfl⟩
  · exact ⟨3, 8, 7, 1, rfl⟩
  · exact ⟨1, 6, 1, 5, rfl⟩
  · exact ⟨3, 6, 1, 5, rfl⟩
  · exact ⟨9, 2, 1, 5, rfl⟩
  · exact ⟨5, 6, 1, 5, rfl⟩
  · exact ⟨0, 35, 3, 2, rfl⟩
  · exact ⟨9, 4, 1, 5, rfl⟩
  · exact ⟨1, 31, 4, 3, rfl⟩
  · exact ⟨1, 8, 1, 5, rfl⟩
  · exact ⟨0, 1, 7, 2, rfl⟩
  · exact ⟨3, 9, 0, 5, rfl⟩
  · exact ⟨0, 3, 7, 2, rfl⟩
  · exact ⟨1, 36, 3, 1, rfl⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases336 (i : ℕ) (lo : 336 ≤ i) (hi : i ≤ 342) : Row i := by
  interval_cases i
  · exact ⟨3, 36, 3, 1, rfl⟩
  · exact ⟨1, 32, 5, 1, rfl⟩
  · exact ⟨0, 5, 7, 2, rfl⟩
  · exact ⟨11, 6, 1, 5, rfl⟩
  · exact ⟨1, 10, 1, 5, rfl⟩
  · exact ⟨3, 10, 1, 5, rfl⟩
  · exact ⟨1, 11, 0, 5, rfl⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 306 ≤ i) (hi : i ≤ 342) : Row i := by
  by_cases hb306 : i ≤ 320
  · exact cases306 i (by omega) hb306
  by_cases hb321 : i ≤ 335
  · exact cases321 i (by omega) hb321
  exact cases336 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a352627_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hl hh hm
  have h := allCases (n / 8) (by omega) (by omega)
  unfold Row at h
  rwa [show 8*(n/8)+7 = n by omega] at h
