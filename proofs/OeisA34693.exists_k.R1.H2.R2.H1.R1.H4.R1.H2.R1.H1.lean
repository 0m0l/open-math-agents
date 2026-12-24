import OMAReductions.R_OeisA34693_exists_k_R1_H2_R2_H1_R1_H4_R1_H2_R1

-- Write the odd input as 2i + 1.
private abbrev Row (i : ℕ) : Prop :=
  ∃ j : ℕ, 2 * j < 2*i+1 ∧ (2 * (2*i+1) * j + 1).Prime

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases4075 (i : ℕ) (lo : 4075 ≤ i) (hi : i ≤ 4084) : Row i := by
  interval_cases i
  · exact ⟨3, by decide, by norm_num⟩
  · exact ⟨7, by decide, by norm_num⟩
  · exact ⟨2, by decide, by norm_num⟩
  · exact ⟨4, by decide, by norm_num⟩
  · exact ⟨1, by decide, by norm_num⟩
  · exact ⟨5, by decide, by norm_num⟩
  · exact ⟨2, by decide, by norm_num⟩
  · exact ⟨3, by decide, by norm_num⟩
  · exact ⟨3, by decide, by norm_num⟩
  · exact ⟨1, by decide, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases4085 (i : ℕ) (lo : 4085 ≤ i) (hi : i ≤ 4094) : Row i := by
  interval_cases i
  · exact ⟨13, by decide, by norm_num⟩
  · exact ⟨2, by decide, by norm_num⟩
  · exact ⟨6, by decide, by norm_num⟩
  · exact ⟨7, by decide, by norm_num⟩
  · exact ⟨2, by decide, by norm_num⟩
  · exact ⟨1, by decide, by norm_num⟩
  · exact ⟨10, by decide, by norm_num⟩
  · exact ⟨6, by decide, by norm_num⟩
  · exact ⟨2, by decide, by norm_num⟩
  · exact ⟨6, by decide, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases4095 (i : ℕ) (lo : 4095 ≤ i) (hi : i ≤ 4104) : Row i := by
  interval_cases i
  · exact ⟨23, by decide, by norm_num⟩
  · exact ⟨5, by decide, by norm_num⟩
  · exact ⟨3, by decide, by norm_num⟩
  · exact ⟨2, by decide, by norm_num⟩
  · exact ⟨2, by decide, by norm_num⟩
  · exact ⟨3, by decide, by norm_num⟩
  · exact ⟨5, by decide, by norm_num⟩
  · exact ⟨1, by decide, by norm_num⟩
  · exact ⟨4, by decide, by norm_num⟩
  · exact ⟨15, by decide, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases4105 (i : ℕ) (lo : 4105 ≤ i) (hi : i ≤ 4114) : Row i := by
  interval_cases i
  · exact ⟨6, by decide, by norm_num⟩
  · exact ⟨1, by decide, by norm_num⟩
  · exact ⟨8, by decide, by norm_num⟩
  · exact ⟨2, by decide, by norm_num⟩
  · exact ⟨7, by decide, by norm_num⟩
  · exact ⟨14, by decide, by norm_num⟩
  · exact ⟨1, by decide, by norm_num⟩
  · exact ⟨1, by decide, by norm_num⟩
  · exact ⟨2, by decide, by norm_num⟩
  · exact ⟨2, by decide, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases4115 (i : ℕ) (lo : 4115 ≤ i) (hi : i ≤ 4124) : Row i := by
  interval_cases i
  · exact ⟨6, by decide, by norm_num⟩
  · exact ⟨2, by decide, by norm_num⟩
  · exact ⟨2, by decide, by norm_num⟩
  · exact ⟨7, by decide, by norm_num⟩
  · exact ⟨2, by decide, by norm_num⟩
  · exact ⟨4, by decide, by norm_num⟩
  · exact ⟨1, by decide, by norm_num⟩
  · exact ⟨9, by decide, by norm_num⟩
  · exact ⟨5, by decide, by norm_num⟩
  · exact ⟨4, by decide, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases4125 (i : ℕ) (lo : 4125 ≤ i) (hi : i ≤ 4134) : Row i := by
  interval_cases i
  · exact ⟨6, by decide, by norm_num⟩
  · exact ⟨2, by decide, by norm_num⟩
  · exact ⟨3, by decide, by norm_num⟩
  · exact ⟨2, by decide, by norm_num⟩
  · exact ⟨1, by decide, by norm_num⟩
  · exact ⟨4, by decide, by norm_num⟩
  · exact ⟨2, by decide, by norm_num⟩
  · exact ⟨5, by decide, by norm_num⟩
  · exact ⟨3, by decide, by norm_num⟩
  · exact ⟨11, by decide, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases4135 (i : ℕ) (lo : 4135 ≤ i) (hi : i ≤ 4144) : Row i := by
  interval_cases i
  · exact ⟨3, by decide, by norm_num⟩
  · exact ⟨1, by decide, by norm_num⟩
  · exact ⟨14, by decide, by norm_num⟩
  · exact ⟨3, by decide, by norm_num⟩
  · exact ⟨6, by decide, by norm_num⟩
  · exact ⟨5, by decide, by norm_num⟩
  · exact ⟨1, by decide, by norm_num⟩
  · exact ⟨3, by decide, by norm_num⟩
  · exact ⟨2, by decide, by norm_num⟩
  · exact ⟨5, by decide, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases4145 (i : ℕ) (lo : 4145 ≤ i) (hi : i ≤ 4154) : Row i := by
  interval_cases i
  · exact ⟨3, by decide, by norm_num⟩
  · exact ⟨8, by decide, by norm_num⟩
  · exact ⟨2, by decide, by norm_num⟩
  · exact ⟨3, by decide, by norm_num⟩
  · exact ⟨11, by decide, by norm_num⟩
  · exact ⟨1, by decide, by norm_num⟩
  · exact ⟨1, by decide, by norm_num⟩
  · exact ⟨3, by decide, by norm_num⟩
  · exact ⟨3, by decide, by norm_num⟩
  · exact ⟨1, by decide, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases4155 (i : ℕ) (lo : 4155 ≤ i) (hi : i ≤ 4164) : Row i := by
  interval_cases i
  · exact ⟨6, by decide, by norm_num⟩
  · exact ⟨11, by decide, by norm_num⟩
  · exact ⟨1, by decide, by norm_num⟩
  · exact ⟨8, by decide, by norm_num⟩
  · exact ⟨4, by decide, by norm_num⟩
  · exact ⟨3, by decide, by norm_num⟩
  · exact ⟨3, by decide, by norm_num⟩
  · exact ⟨1, by decide, by norm_num⟩
  · exact ⟨4, by decide, by norm_num⟩
  · exact ⟨2, by decide, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases4165 (i : ℕ) (lo : 4165 ≤ i) (hi : i ≤ 4174) : Row i := by
  interval_cases i
  · exact ⟨5, by decide, by norm_num⟩
  · exact ⟨3, by decide, by norm_num⟩
  · exact ⟨12, by decide, by norm_num⟩
  · exact ⟨2, by decide, by norm_num⟩
  · exact ⟨4, by decide, by norm_num⟩
  · exact ⟨3, by decide, by norm_num⟩
  · exact ⟨5, by decide, by norm_num⟩
  · exact ⟨1, by decide, by norm_num⟩
  · exact ⟨5, by decide, by norm_num⟩
  · exact ⟨1, by decide, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases4175 (i : ℕ) (lo : 4175 ≤ i) (hi : i ≤ 4184) : Row i := by
  interval_cases i
  · exact ⟨1, by decide, by norm_num⟩
  · exact ⟨2, by decide, by norm_num⟩
  · exact ⟨3, by decide, by norm_num⟩
  · exact ⟨9, by decide, by norm_num⟩
  · exact ⟨5, by decide, by norm_num⟩
  · exact ⟨4, by decide, by norm_num⟩
  · exact ⟨6, by decide, by norm_num⟩
  · exact ⟨2, by decide, by norm_num⟩
  · exact ⟨2, by decide, by norm_num⟩
  · exact ⟨7, by decide, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases4185 (i : ℕ) (lo : 4185 ≤ i) (hi : i ≤ 4194) : Row i := by
  interval_cases i
  · exact ⟨3, by decide, by norm_num⟩
  · exact ⟨1, by decide, by norm_num⟩
  · exact ⟨6, by decide, by norm_num⟩
  · exact ⟨3, by decide, by norm_num⟩
  · exact ⟨1, by decide, by norm_num⟩
  · exact ⟨1, by decide, by norm_num⟩
  · exact ⟨2, by decide, by norm_num⟩
  · exact ⟨3, by decide, by norm_num⟩
  · exact ⟨9, by decide, by norm_num⟩
  · exact ⟨5, by decide, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases4195 (i : ℕ) (lo : 4195 ≤ i) (hi : i ≤ 4204) : Row i := by
  interval_cases i
  · exact ⟨4, by decide, by norm_num⟩
  · exact ⟨1, by decide, by norm_num⟩
  · exact ⟨2, by decide, by norm_num⟩
  · exact ⟨2, by decide, by norm_num⟩
  · exact ⟨12, by decide, by norm_num⟩
  · exact ⟨5, by decide, by norm_num⟩
  · exact ⟨2, by decide, by norm_num⟩
  · exact ⟨1, by decide, by norm_num⟩
  · exact ⟨2, by decide, by norm_num⟩
  · exact ⟨2, by decide, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases4205 (i : ℕ) (lo : 4205 ≤ i) (hi : i ≤ 4214) : Row i := by
  interval_cases i
  · exact ⟨1, by decide, by norm_num⟩
  · exact ⟨5, by decide, by norm_num⟩
  · exact ⟨1, by decide, by norm_num⟩
  · exact ⟨3, by decide, by norm_num⟩
  · exact ⟨5, by decide, by norm_num⟩
  · exact ⟨1, by decide, by norm_num⟩
  · exact ⟨3, by decide, by norm_num⟩
  · exact ⟨3, by decide, by norm_num⟩
  · exact ⟨7, by decide, by norm_num⟩
  · exact ⟨4, by decide, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases4215 (i : ℕ) (lo : 4215 ≤ i) (hi : i ≤ 4224) : Row i := by
  interval_cases i
  · exact ⟨3, by decide, by norm_num⟩
  · exact ⟨3, by decide, by norm_num⟩
  · exact ⟨1, by decide, by norm_num⟩
  · exact ⟨2, by decide, by norm_num⟩
  · exact ⟨1, by decide, by norm_num⟩
  · exact ⟨1, by decide, by norm_num⟩
  · exact ⟨2, by decide, by norm_num⟩
  · exact ⟨3, by decide, by norm_num⟩
  · exact ⟨3, by decide, by norm_num⟩
  · exact ⟨2, by decide, by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 4075 ≤ i) (hi : i ≤ 4224) : Row i := by
  by_cases hb4075 : i ≤ 4084
  · exact cases4075 i (by omega) hb4075
  by_cases hb4085 : i ≤ 4094
  · exact cases4085 i (by omega) hb4085
  by_cases hb4095 : i ≤ 4104
  · exact cases4095 i (by omega) hb4095
  by_cases hb4105 : i ≤ 4114
  · exact cases4105 i (by omega) hb4105
  by_cases hb4115 : i ≤ 4124
  · exact cases4115 i (by omega) hb4115
  by_cases hb4125 : i ≤ 4134
  · exact cases4125 i (by omega) hb4125
  by_cases hb4135 : i ≤ 4144
  · exact cases4135 i (by omega) hb4135
  by_cases hb4145 : i ≤ 4154
  · exact cases4145 i (by omega) hb4145
  by_cases hb4155 : i ≤ 4164
  · exact cases4155 i (by omega) hb4155
  by_cases hb4165 : i ≤ 4174
  · exact cases4165 i (by omega) hb4165
  by_cases hb4175 : i ≤ 4184
  · exact cases4175 i (by omega) hb4175
  by_cases hb4185 : i ≤ 4194
  · exact cases4185 i (by omega) hb4185
  by_cases hb4195 : i ≤ 4204
  · exact cases4195 i (by omega) hb4195
  by_cases hb4205 : i ≤ 4214
  · exact cases4205 i (by omega) hb4205
  exact cases4215 i (by omega) hi

theorem OMA.solution : OMA.R_OeisA34693_exists_k_R1_H2_R2_H1_R1_H4_R1_H2_R1.H1 := by
  intro m lo hi odd
  have he : m = 2 * (m / 2) + 1 := by omega
  have h := allCases (m/2) (by omega) (by omega)
  unfold Row at h
  rwa [← he] at h
