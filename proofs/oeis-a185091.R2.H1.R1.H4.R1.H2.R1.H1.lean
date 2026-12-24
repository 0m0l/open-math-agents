import OMAReductions.R_oeis_a185091_R2_H1_R1_H4_R1_H2_R1

-- For each odd input the smaller witness is subtracted twice.
private abbrev Row (i : ℕ) : Prop :=
  let n := 2 * i + 1
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + 2 * q

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases20075 (i : ℕ) (lo : 20075 ≤ i) (hi : i ≤ 20089) : Row i := by
  interval_cases i
  · exact ⟨40129, 11, by norm_num⟩
  · exact ⟨40127, 13, by norm_num⟩
  · exact ⟨40151, 2, by norm_num⟩
  · exact ⟨40153, 2, by norm_num⟩
  · exact ⟨40153, 3, by norm_num⟩
  · exact ⟨40151, 5, by norm_num⟩
  · exact ⟨40153, 5, by norm_num⟩
  · exact ⟨40151, 7, by norm_num⟩
  · exact ⟨40163, 2, by norm_num⟩
  · exact ⟨40163, 3, by norm_num⟩
  · exact ⟨40037, 67, by norm_num⟩
  · exact ⟨40169, 2, by norm_num⟩
  · exact ⟨40169, 3, by norm_num⟩
  · exact ⟨40163, 7, by norm_num⟩
  · exact ⟨40169, 5, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases20090 (i : ℕ) (lo : 20090 ≤ i) (hi : i ≤ 20104) : Row i := by
  interval_cases i
  · exact ⟨40177, 2, by norm_num⟩
  · exact ⟨40177, 3, by norm_num⟩
  · exact ⟨40163, 11, by norm_num⟩
  · exact ⟨40177, 5, by norm_num⟩
  · exact ⟨40163, 13, by norm_num⟩
  · exact ⟨40177, 7, by norm_num⟩
  · exact ⟨40189, 2, by norm_num⟩
  · exact ⟨40189, 3, by norm_num⟩
  · exact ⟨40193, 2, by norm_num⟩
  · exact ⟨40193, 3, by norm_num⟩
  · exact ⟨40163, 19, by norm_num⟩
  · exact ⟨40193, 5, by norm_num⟩
  · exact ⟨40123, 41, by norm_num⟩
  · exact ⟨40193, 7, by norm_num⟩
  · exact ⟨40163, 23, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases20105 (i : ℕ) (lo : 20105 ≤ i) (hi : i ≤ 20119) : Row i := by
  interval_cases i
  · exact ⟨40189, 11, by norm_num⟩
  · exact ⟨40151, 31, by norm_num⟩
  · exact ⟨40193, 11, by norm_num⟩
  · exact ⟨40213, 2, by norm_num⟩
  · exact ⟨40213, 3, by norm_num⟩
  · exact ⟨40163, 29, by norm_num⟩
  · exact ⟨40213, 5, by norm_num⟩
  · exact ⟨40163, 31, by norm_num⟩
  · exact ⟨40213, 7, by norm_num⟩
  · exact ⟨40123, 53, by norm_num⟩
  · exact ⟨40193, 19, by norm_num⟩
  · exact ⟨40151, 41, by norm_num⟩
  · exact ⟨40231, 2, by norm_num⟩
  · exact ⟨40231, 3, by norm_num⟩
  · exact ⟨40213, 13, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases20120 (i : ℕ) (lo : 20120 ≤ i) (hi : i ≤ 20134) : Row i := by
  interval_cases i
  · exact ⟨40237, 2, by norm_num⟩
  · exact ⟨40237, 3, by norm_num⟩
  · exact ⟨40241, 2, by norm_num⟩
  · exact ⟨40241, 3, by norm_num⟩
  · exact ⟨40163, 43, by norm_num⟩
  · exact ⟨40241, 5, by norm_num⟩
  · exact ⟨40231, 11, by norm_num⟩
  · exact ⟨40241, 7, by norm_num⟩
  · exact ⟨40253, 2, by norm_num⟩
  · exact ⟨40253, 3, by norm_num⟩
  · exact ⟨40127, 67, by norm_num⟩
  · exact ⟨40253, 5, by norm_num⟩
  · exact ⟨40231, 17, by norm_num⟩
  · exact ⟨40253, 7, by norm_num⟩
  · exact ⟨40231, 19, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases20135 (i : ℕ) (lo : 20135 ≤ i) (hi : i ≤ 20149) : Row i := by
  interval_cases i
  · exact ⟨40237, 17, by norm_num⟩
  · exact ⟨40151, 61, by norm_num⟩
  · exact ⟨40253, 11, by norm_num⟩
  · exact ⟨40231, 23, by norm_num⟩
  · exact ⟨40253, 13, by norm_num⟩
  · exact ⟨40277, 2, by norm_num⟩
  · exact ⟨40277, 3, by norm_num⟩
  · exact ⟨40163, 61, by norm_num⟩
  · exact ⟨40283, 2, by norm_num⟩
  · exact ⟨40283, 3, by norm_num⟩
  · exact ⟨40277, 7, by norm_num⟩
  · exact ⟨40289, 2, by norm_num⟩
  · exact ⟨40289, 3, by norm_num⟩
  · exact ⟨40283, 7, by norm_num⟩
  · exact ⟨40289, 5, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases20150 (i : ℕ) (lo : 20150 ≤ i) (hi : i ≤ 20164) : Row i := by
  interval_cases i
  · exact ⟨40123, 89, by norm_num⟩
  · exact ⟨40289, 7, by norm_num⟩
  · exact ⟨40283, 11, by norm_num⟩
  · exact ⟨40213, 47, by norm_num⟩
  · exact ⟨40283, 13, by norm_num⟩
  · exact ⟨40289, 11, by norm_num⟩
  · exact ⟨40231, 41, by norm_num⟩
  · exact ⟨40289, 13, by norm_num⟩
  · exact ⟨40283, 17, by norm_num⟩
  · exact ⟨40237, 41, by norm_num⟩
  · exact ⟨40283, 19, by norm_num⟩
  · exact ⟨40289, 17, by norm_num⟩
  · exact ⟨40231, 47, by norm_num⟩
  · exact ⟨40289, 19, by norm_num⟩
  · exact ⟨40283, 23, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases20165 (i : ℕ) (lo : 20165 ≤ i) (hi : i ≤ 20179) : Row i := by
  interval_cases i
  · exact ⟨40237, 47, by norm_num⟩
  · exact ⟨40127, 103, by norm_num⟩
  · exact ⟨40289, 23, by norm_num⟩
  · exact ⟨40231, 53, by norm_num⟩
  · exact ⟨40277, 31, by norm_num⟩
  · exact ⟨40283, 29, by norm_num⟩
  · exact ⟨40237, 53, by norm_num⟩
  · exact ⟨40283, 31, by norm_num⟩
  · exact ⟨40343, 2, by norm_num⟩
  · exact ⟨40343, 3, by norm_num⟩
  · exact ⟨40289, 31, by norm_num⟩
  · exact ⟨40343, 5, by norm_num⟩
  · exact ⟨40351, 2, by norm_num⟩
  · exact ⟨40351, 3, by norm_num⟩
  · exact ⟨40277, 41, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases20180 (i : ℕ) (lo : 20180 ≤ i) (hi : i ≤ 20194) : Row i := by
  interval_cases i
  · exact ⟨40357, 2, by norm_num⟩
  · exact ⟨40357, 3, by norm_num⟩
  · exact ⟨40361, 2, by norm_num⟩
  · exact ⟨40361, 3, by norm_num⟩
  · exact ⟨40343, 13, by norm_num⟩
  · exact ⟨40361, 5, by norm_num⟩
  · exact ⟨40351, 11, by norm_num⟩
  · exact ⟨40361, 7, by norm_num⟩
  · exact ⟨40351, 13, by norm_num⟩
  · exact ⟨40357, 11, by norm_num⟩
  · exact ⟨40343, 19, by norm_num⟩
  · exact ⟨40361, 11, by norm_num⟩
  · exact ⟨40351, 17, by norm_num⟩
  · exact ⟨40361, 13, by norm_num⟩
  · exact ⟨40351, 19, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases20195 (i : ℕ) (lo : 20195 ≤ i) (hi : i ≤ 20209) : Row i := by
  interval_cases i
  · exact ⟨40387, 2, by norm_num⟩
  · exact ⟨40387, 3, by norm_num⟩
  · exact ⟨40361, 17, by norm_num⟩
  · exact ⟨40387, 5, by norm_num⟩
  · exact ⟨40361, 19, by norm_num⟩
  · exact ⟨40387, 7, by norm_num⟩
  · exact ⟨40357, 23, by norm_num⟩
  · exact ⟨40343, 31, by norm_num⟩
  · exact ⟨40361, 23, by norm_num⟩
  · exact ⟨40387, 11, by norm_num⟩
  · exact ⟨40289, 61, by norm_num⟩
  · exact ⟨40387, 13, by norm_num⟩
  · exact ⟨40357, 29, by norm_num⟩
  · exact ⟨40343, 37, by norm_num⟩
  · exact ⟨40361, 29, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases20210 (i : ℕ) (lo : 20210 ≤ i) (hi : i ≤ 20224) : Row i := by
  interval_cases i
  · exact ⟨40387, 17, by norm_num⟩
  · exact ⟨40361, 31, by norm_num⟩
  · exact ⟨40387, 19, by norm_num⟩
  · exact ⟨40423, 2, by norm_num⟩
  · exact ⟨40423, 3, by norm_num⟩
  · exact ⟨40427, 2, by norm_num⟩
  · exact ⟨40429, 2, by norm_num⟩
  · exact ⟨40429, 3, by norm_num⟩
  · exact ⟨40433, 2, by norm_num⟩
  · exact ⟨40433, 3, by norm_num⟩
  · exact ⟨40427, 7, by norm_num⟩
  · exact ⟨40433, 5, by norm_num⟩
  · exact ⟨40423, 11, by norm_num⟩
  · exact ⟨40433, 7, by norm_num⟩
  · exact ⟨40427, 11, by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 20075 ≤ i) (hi : i ≤ 20224) : Row i := by
  by_cases hb20075 : i ≤ 20089
  · exact cases20075 i (by omega) hb20075
  by_cases hb20090 : i ≤ 20104
  · exact cases20090 i (by omega) hb20090
  by_cases hb20105 : i ≤ 20119
  · exact cases20105 i (by omega) hb20105
  by_cases hb20120 : i ≤ 20134
  · exact cases20120 i (by omega) hb20120
  by_cases hb20135 : i ≤ 20149
  · exact cases20135 i (by omega) hb20135
  by_cases hb20150 : i ≤ 20164
  · exact cases20150 i (by omega) hb20150
  by_cases hb20165 : i ≤ 20179
  · exact cases20165 i (by omega) hb20165
  by_cases hb20180 : i ≤ 20194
  · exact cases20180 i (by omega) hb20180
  by_cases hb20195 : i ≤ 20209
  · exact cases20195 i (by omega) hb20195
  exact cases20210 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a185091_R2_H1_R1_H4_R1_H2_R1.H1 := by
  intro n hlo hhi ho _
  obtain ⟨j, hj⟩ := ho
  have he : n = 2 * (n / 2) + 1 := by omega
  have h := allCases (n / 2) (by omega) (by omega)
  unfold Row at h
  rw [← he] at h
  exact h
