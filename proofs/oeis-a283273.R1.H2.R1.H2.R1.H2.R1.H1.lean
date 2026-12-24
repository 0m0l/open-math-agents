import OMAReductions.R_oeis_a283273_R1_H2_R1_H2_R1_H2_R1

-- A finite list of witnesses.
private abbrev Row (i : ℕ) : Prop :=
  let n := 4*i+2
  ∃ (x y : ℤ) (z : ℕ), (n : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases125 (i : ℕ) (lo : 125 ≤ i) (hi : i ≤ 136) : Row i := by
  interval_cases i
  · exact ⟨-13, 18, 3, by norm_num, 4, Or.inr (by norm_num)⟩
  · exact ⟨-19, 12, 1, by norm_num, 2, Or.inr (by norm_num)⟩
  · exact ⟨17, -14, 5, by norm_num, 2, Or.inl (by norm_num)⟩
  · exact ⟨15, 17, 0, by norm_num, 7, Or.inl (by norm_num)⟩
  · exact ⟨-15, 17, 2, by norm_num, 5, Or.inl (by norm_num)⟩
  · exact ⟨-11, 20, 1, by norm_num, 4, Or.inr (by norm_num)⟩
  · exact ⟨21, -9, 2, by norm_num, 3, Or.inl (by norm_num)⟩
  · exact ⟨-13, 19, 0, by norm_num, 5, Or.inl (by norm_num)⟩
  · exact ⟨5, 22, 5, by norm_num, 8, Or.inl (by norm_num)⟩
  · exact ⟨3, 23, 0, by norm_num, 7, Or.inl (by norm_num)⟩
  · exact ⟨-21, 10, 1, by norm_num, 1, Or.inr (by norm_num)⟩
  · exact ⟨-17, 16, 1, by norm_num, 3, Or.inr (by norm_num)⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases137 (i : ℕ) (lo : 137 ≤ i) (hi : i ≤ 148) : Row i := by
  interval_cases i
  · exact ⟨-21, 10, 3, by norm_num, 2, Or.inr (by norm_num)⟩
  · exact ⟨-21, 8, 7, by norm_num, 4, Or.inl (by norm_num)⟩
  · exact ⟨19, 14, 1, by norm_num, 5, Or.inr (by norm_num)⟩
  · exact ⟨-21, 11, 0, by norm_num, 1, Or.inl (by norm_num)⟩
  · exact ⟨21, 11, 2, by norm_num, 7, Or.inl (by norm_num)⟩
  · exact ⟨-20, 13, 1, by norm_num, 3, Or.inl (by norm_num)⟩
  · exact ⟨-6, 23, 3, by norm_num, 7, Or.inl (by norm_num)⟩
  · exact ⟨23, -7, 0, by norm_num, 3, Or.inl (by norm_num)⟩
  · exact ⟨-23, 2, 7, by norm_num, 1, Or.inr (by norm_num)⟩
  · exact ⟨19, 15, 0, by norm_num, 7, Or.inl (by norm_num)⟩
  · exact ⟨-23, 6, 5, by norm_num, 2, Or.inl (by norm_num)⟩
  · exact ⟨23, 7, 4, by norm_num, 7, Or.inl (by norm_num)⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases149 (i : ℕ) (lo : 149 ≤ i) (hi : i ≤ 160) : Row i := by
  interval_cases i
  · exact ⟨-11, 21, 6, by norm_num, 7, Or.inl (by norm_num)⟩
  · exact ⟨-23, 8, 3, by norm_num, 1, Or.inr (by norm_num)⟩
  · exact ⟨-11, 22, 1, by norm_num, 6, Or.inl (by norm_num)⟩
  · exact ⟨-21, 12, 5, by norm_num, 3, Or.inr (by norm_num)⟩
  · exact ⟨-23, 9, 2, by norm_num, 1, Or.inl (by norm_num)⟩
  · exact ⟨-19, 16, 1, by norm_num, 4, Or.inl (by norm_num)⟩
  · exact ⟨-18, 17, 3, by norm_num, 5, Or.inl (by norm_num)⟩
  · exact ⟨-1, 25, 0, by norm_num, 7, Or.inl (by norm_num)⟩
  · exact ⟨-23, 10, 1, by norm_num, 0, Or.inl (by norm_num)⟩
  · exact ⟨-7, 24, 3, by norm_num, 5, Or.inr (by norm_num)⟩
  · exact ⟨25, -3, 2, by norm_num, 5, Or.inl (by norm_num)⟩
  · exact ⟨-4, 25, 1, by norm_num, 7, Or.inl (by norm_num)⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases161 (i : ℕ) (lo : 161 ≤ i) (hi : i ≤ 162) : Row i := by
  interval_cases i
  · exact ⟨-21, 14, 3, by norm_num, 4, Or.inl (by norm_num)⟩
  · exact ⟨23, -11, 0, by norm_num, 1, Or.inl (by norm_num)⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 125 ≤ i) (hi : i ≤ 162) : Row i := by
  by_cases hb125 : i ≤ 136
  · exact cases125 i (by omega) hb125
  by_cases hb137 : i ≤ 148
  · exact cases137 i (by omega) hb137
  by_cases hb149 : i ≤ 160
  · exact cases149 i (by omega) hb149
  exact cases161 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a283273_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hl hu h
  have ht := allCases (n/4) (by omega) (by omega)
  unfold Row at ht
  rwa [← show n = 4*(n/4)+2 by omega] at ht
