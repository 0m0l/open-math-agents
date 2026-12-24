import OMAReductions.R_oeis_a144590_R1_H1_R1_H2_R1_H2_R1

-- Use the odd square with the smallest admissible nonnegative index.
private abbrev Row (i : ℕ) : Prop :=
  let n := 8 * i + 5
  ∃ k r : ℕ, n = (2 * k + 1) ^ 2 + 4 * r ∧ (r.Prime ∨ ∃ y : ℕ, r = y ^ 2)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases3851 (i : ℕ) (lo : 3851 ≤ i) (hi : i ≤ 3865) : Row i := by
  interval_cases i
  · exact ⟨0, 7703, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 7703, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 7687, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 7703, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 7699, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨10, 7603, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 7703, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 7717, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 7717, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 7691, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 7723, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 7723, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 7727, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 7727, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨10, 7621, by norm_num, Or.inl (by norm_num)⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases3866 (i : ℕ) (lo : 3866 ≤ i) (hi : i ≤ 3880) : Row i := by
  interval_cases i
  · exact ⟨2, 7727, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 7723, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 7717, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 7727, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 7741, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 7741, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨6, 7703, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 7741, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨10, 7639, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨13, 7569, by norm_num, Or.inr ⟨87, by norm_num⟩⟩
  · exact ⟨0, 7753, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 7753, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 7757, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 7759, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 7759, by norm_num, Or.inl (by norm_num)⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases3881 (i : ℕ) (lo : 3881 ≤ i) (hi : i ≤ 3887) : Row i := by
  interval_cases i
  · exact ⟨2, 7757, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 7759, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨34, 6577, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 7757, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 7759, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 7753, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨8, 7703, by norm_num, Or.inl (by norm_num)⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 3851 ≤ i) (hi : i ≤ 3887) : Row i := by
  by_cases hb3851 : i ≤ 3865
  · exact cases3851 i (by omega) hb3851
  by_cases hb3866 : i ≤ 3880
  · exact cases3866 i (by omega) hb3866
  exact cases3881 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a144590_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi hm
  have he : n = 8 * (n / 8) + 5 := by omega
  have h := allCases (n / 8) (by omega) (by omega)
  unfold Row at h
  rw [← he] at h
  exact h
