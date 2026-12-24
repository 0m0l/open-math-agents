import OMAReductions.R_oeis_a283273_R1_H2_R1_H4_R1_H2_R1

-- A finite list of witnesses.
private abbrev Row (i : ℕ) : Prop :=
  let n := 8*i+5
  ∃ (x y : ℤ) (z : ℕ), (n : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases62 (i : ℕ) (lo : 62 ≤ i) (hi : i ≤ 73) : Row i := by
  interval_cases i
  · exact ⟨-14, 17, 4, by norm_num, 4, Or.inr (by norm_num)⟩
  · exact ⟨5, 22, 0, by norm_num, 7, Or.inl (by norm_num)⟩
  · exact ⟨-20, 9, 6, by norm_num, 4, Or.inl (by norm_num)⟩
  · exact ⟨-20, 11, 2, by norm_num, 2, Or.inr (by norm_num)⟩
  · exact ⟨22, 7, 0, by norm_num, 6, Or.inl (by norm_num)⟩
  · exact ⟨-10, 21, 0, by norm_num, 4, Or.inr (by norm_num)⟩
  · exact ⟨22, -8, 1, by norm_num, 3, Or.inl (by norm_num)⟩
  · exact ⟨-19, 14, 0, by norm_num, 3, Or.inl (by norm_num)⟩
  · exact ⟨22, -9, 0, by norm_num, 2, Or.inl (by norm_num)⟩
  · exact ⟨20, -13, 2, by norm_num, 0, Or.inl (by norm_num)⟩
  · exact ⟨-2, 24, 1, by norm_num, 7, Or.inl (by norm_num)⟩
  · exact ⟨-21, 12, 2, by norm_num, 3, Or.inl (by norm_num)⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases74 (i : ℕ) (lo : 74 ≤ i) (hi : i ≤ 80) : Row i := by
  interval_cases i
  · exact ⟨-22, 7, 8, by norm_num, 4, Or.inl (by norm_num)⟩
  · exact ⟨-22, 11, 0, by norm_num, 0, Or.inl (by norm_num)⟩
  · exact ⟨-18, 17, 0, by norm_num, 4, Or.inl (by norm_num)⟩
  · exact ⟨-24, 3, 6, by norm_num, 0, Or.inl (by norm_num)⟩
  · exact ⟨-10, 23, 0, by norm_num, 6, Or.inl (by norm_num)⟩
  · exact ⟨21, 14, 0, by norm_num, 7, Or.inl (by norm_num)⟩
  · exact ⟨-23, 10, 4, by norm_num, 3, Or.inl (by norm_num)⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 62 ≤ i) (hi : i ≤ 80) : Row i := by
  by_cases hb62 : i ≤ 73
  · exact cases62 i (by omega) hb62
  exact cases74 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a283273_R1_H2_R1_H4_R1_H2_R1.H1 := by
  intro n hl hu h
  have ht := allCases (n/8) (by omega) (by omega)
  unfold Row at ht
  rwa [← show n = 8*(n/8)+5 by omega] at ht
