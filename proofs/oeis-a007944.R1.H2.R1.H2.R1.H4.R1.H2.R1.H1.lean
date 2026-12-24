import OMAReductions.R_oeis_a007944_R1_H2_R1_H2_R1_H4_R1_H2_R1

-- Use the quotient by two to index the required parity class.
private abbrev Row (i : ℕ) : Prop :=
  let n := 2 * i
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases20076 (i : ℕ) (lo : 20076 ≤ i) (hi : i ≤ 20090) : Row i := by
  interval_cases i
  · exact ⟨23, 40129, by norm_num⟩
  · exact ⟨3, 40151, by norm_num⟩
  · exact ⟨3, 40153, by norm_num⟩
  · exact ⟨5, 40153, by norm_num⟩
  · exact ⟨7, 40153, by norm_num⟩
  · exact ⟨11, 40151, by norm_num⟩
  · exact ⟨11, 40153, by norm_num⟩
  · exact ⟨3, 40163, by norm_num⟩
  · exact ⟨5, 40163, by norm_num⟩
  · exact ⟨7, 40163, by norm_num⟩
  · exact ⟨3, 40169, by norm_num⟩
  · exact ⟨5, 40169, by norm_num⟩
  · exact ⟨7, 40169, by norm_num⟩
  · exact ⟨67, 40111, by norm_num⟩
  · exact ⟨3, 40177, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases20091 (i : ℕ) (lo : 20091 ≤ i) (hi : i ≤ 20105) : Row i := by
  interval_cases i
  · exact ⟨5, 40177, by norm_num⟩
  · exact ⟨7, 40177, by norm_num⟩
  · exact ⟨17, 40169, by norm_num⟩
  · exact ⟨11, 40177, by norm_num⟩
  · exact ⟨13, 40177, by norm_num⟩
  · exact ⟨3, 40189, by norm_num⟩
  · exact ⟨5, 40189, by norm_num⟩
  · exact ⟨3, 40193, by norm_num⟩
  · exact ⟨5, 40193, by norm_num⟩
  · exact ⟨7, 40193, by norm_num⟩
  · exact ⟨13, 40189, by norm_num⟩
  · exact ⟨11, 40193, by norm_num⟩
  · exact ⟨13, 40193, by norm_num⟩
  · exact ⟨19, 40189, by norm_num⟩
  · exact ⟨17, 40193, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases20106 (i : ℕ) (lo : 20106 ≤ i) (hi : i ≤ 20120) : Row i := by
  interval_cases i
  · exact ⟨19, 40193, by norm_num⟩
  · exact ⟨37, 40177, by norm_num⟩
  · exact ⟨3, 40213, by norm_num⟩
  · exact ⟨5, 40213, by norm_num⟩
  · exact ⟨7, 40213, by norm_num⟩
  · exact ⟨29, 40193, by norm_num⟩
  · exact ⟨11, 40213, by norm_num⟩
  · exact ⟨13, 40213, by norm_num⟩
  · exact ⟨59, 40169, by norm_num⟩
  · exact ⟨17, 40213, by norm_num⟩
  · exact ⟨19, 40213, by norm_num⟩
  · exact ⟨3, 40231, by norm_num⟩
  · exact ⟨5, 40231, by norm_num⟩
  · exact ⟨7, 40231, by norm_num⟩
  · exact ⟨3, 40237, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases20121 (i : ℕ) (lo : 20121 ≤ i) (hi : i ≤ 20135) : Row i := by
  interval_cases i
  · exact ⟨5, 40237, by norm_num⟩
  · exact ⟨3, 40241, by norm_num⟩
  · exact ⟨5, 40241, by norm_num⟩
  · exact ⟨7, 40241, by norm_num⟩
  · exact ⟨13, 40237, by norm_num⟩
  · exact ⟨11, 40241, by norm_num⟩
  · exact ⟨13, 40241, by norm_num⟩
  · exact ⟨3, 40253, by norm_num⟩
  · exact ⟨5, 40253, by norm_num⟩
  · exact ⟨7, 40253, by norm_num⟩
  · exact ⟨31, 40231, by norm_num⟩
  · exact ⟨11, 40253, by norm_num⟩
  · exact ⟨13, 40253, by norm_num⟩
  · exact ⟨31, 40237, by norm_num⟩
  · exact ⟨17, 40253, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases20136 (i : ℕ) (lo : 20136 ≤ i) (hi : i ≤ 20150) : Row i := by
  interval_cases i
  · exact ⟨19, 40253, by norm_num⟩
  · exact ⟨37, 40237, by norm_num⟩
  · exact ⟨23, 40253, by norm_num⟩
  · exact ⟨37, 40241, by norm_num⟩
  · exact ⟨3, 40277, by norm_num⟩
  · exact ⟨5, 40277, by norm_num⟩
  · exact ⟨7, 40277, by norm_num⟩
  · exact ⟨3, 40283, by norm_num⟩
  · exact ⟨5, 40283, by norm_num⟩
  · exact ⟨7, 40283, by norm_num⟩
  · exact ⟨3, 40289, by norm_num⟩
  · exact ⟨5, 40289, by norm_num⟩
  · exact ⟨7, 40289, by norm_num⟩
  · exact ⟨61, 40237, by norm_num⟩
  · exact ⟨11, 40289, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases20151 (i : ℕ) (lo : 20151 ≤ i) (hi : i ≤ 20165) : Row i := by
  interval_cases i
  · exact ⟨13, 40289, by norm_num⟩
  · exact ⟨67, 40237, by norm_num⟩
  · exact ⟨17, 40289, by norm_num⟩
  · exact ⟨19, 40289, by norm_num⟩
  · exact ⟨73, 40237, by norm_num⟩
  · exact ⟨23, 40289, by norm_num⟩
  · exact ⟨31, 40283, by norm_num⟩
  · exact ⟨79, 40237, by norm_num⟩
  · exact ⟨29, 40289, by norm_num⟩
  · exact ⟨31, 40289, by norm_num⟩
  · exact ⟨109, 40213, by norm_num⟩
  · exact ⟨41, 40283, by norm_num⟩
  · exact ⟨37, 40289, by norm_num⟩
  · exact ⟨97, 40231, by norm_num⟩
  · exact ⟨41, 40289, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases20166 (i : ℕ) (lo : 20166 ≤ i) (hi : i ≤ 20180) : Row i := by
  interval_cases i
  · exact ⟨43, 40289, by norm_num⟩
  · exact ⟨97, 40237, by norm_num⟩
  · exact ⟨47, 40289, by norm_num⟩
  · exact ⟨61, 40277, by norm_num⟩
  · exact ⟨103, 40237, by norm_num⟩
  · exact ⟨53, 40289, by norm_num⟩
  · exact ⟨61, 40283, by norm_num⟩
  · exact ⟨3, 40343, by norm_num⟩
  · exact ⟨5, 40343, by norm_num⟩
  · exact ⟨7, 40343, by norm_num⟩
  · exact ⟨139, 40213, by norm_num⟩
  · exact ⟨3, 40351, by norm_num⟩
  · exact ⟨5, 40351, by norm_num⟩
  · exact ⟨7, 40351, by norm_num⟩
  · exact ⟨3, 40357, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases20181 (i : ℕ) (lo : 20181 ≤ i) (hi : i ≤ 20195) : Row i := by
  interval_cases i
  · exact ⟨5, 40357, by norm_num⟩
  · exact ⟨3, 40361, by norm_num⟩
  · exact ⟨5, 40361, by norm_num⟩
  · exact ⟨7, 40361, by norm_num⟩
  · exact ⟨13, 40357, by norm_num⟩
  · exact ⟨11, 40361, by norm_num⟩
  · exact ⟨13, 40361, by norm_num⟩
  · exact ⟨19, 40357, by norm_num⟩
  · exact ⟨17, 40361, by norm_num⟩
  · exact ⟨19, 40361, by norm_num⟩
  · exact ⟨31, 40351, by norm_num⟩
  · exact ⟨23, 40361, by norm_num⟩
  · exact ⟨29, 40357, by norm_num⟩
  · exact ⟨31, 40357, by norm_num⟩
  · exact ⟨3, 40387, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases20196 (i : ℕ) (lo : 20196 ≤ i) (hi : i ≤ 20210) : Row i := by
  interval_cases i
  · exact ⟨5, 40387, by norm_num⟩
  · exact ⟨7, 40387, by norm_num⟩
  · exact ⟨53, 40343, by norm_num⟩
  · exact ⟨11, 40387, by norm_num⟩
  · exact ⟨13, 40387, by norm_num⟩
  · exact ⟨41, 40361, by norm_num⟩
  · exact ⟨17, 40387, by norm_num⟩
  · exact ⟨19, 40387, by norm_num⟩
  · exact ⟨47, 40361, by norm_num⟩
  · exact ⟨23, 40387, by norm_num⟩
  · exact ⟨61, 40351, by norm_num⟩
  · exact ⟨53, 40361, by norm_num⟩
  · exact ⟨29, 40387, by norm_num⟩
  · exact ⟨31, 40387, by norm_num⟩
  · exact ⟨59, 40361, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases20211 (i : ℕ) (lo : 20211 ≤ i) (hi : i ≤ 20225) : Row i := by
  interval_cases i
  · exact ⟨61, 40361, by norm_num⟩
  · exact ⟨37, 40387, by norm_num⟩
  · exact ⟨3, 40423, by norm_num⟩
  · exact ⟨5, 40423, by norm_num⟩
  · exact ⟨3, 40427, by norm_num⟩
  · exact ⟨3, 40429, by norm_num⟩
  · exact ⟨5, 40429, by norm_num⟩
  · exact ⟨3, 40433, by norm_num⟩
  · exact ⟨5, 40433, by norm_num⟩
  · exact ⟨7, 40433, by norm_num⟩
  · exact ⟨13, 40429, by norm_num⟩
  · exact ⟨11, 40433, by norm_num⟩
  · exact ⟨13, 40433, by norm_num⟩
  · exact ⟨19, 40429, by norm_num⟩
  · exact ⟨17, 40433, by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 20076 ≤ i) (hi : i ≤ 20225) : Row i := by
  by_cases hb20076 : i ≤ 20090
  · exact cases20076 i (by omega) hb20076
  by_cases hb20091 : i ≤ 20105
  · exact cases20091 i (by omega) hb20091
  by_cases hb20106 : i ≤ 20120
  · exact cases20106 i (by omega) hb20106
  by_cases hb20121 : i ≤ 20135
  · exact cases20121 i (by omega) hb20121
  by_cases hb20136 : i ≤ 20150
  · exact cases20136 i (by omega) hb20136
  by_cases hb20151 : i ≤ 20165
  · exact cases20151 i (by omega) hb20151
  by_cases hb20166 : i ≤ 20180
  · exact cases20166 i (by omega) hb20166
  by_cases hb20181 : i ≤ 20195
  · exact cases20181 i (by omega) hb20181
  by_cases hb20196 : i ≤ 20210
  · exact cases20196 i (by omega) hb20196
  exact cases20211 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a007944_R1_H2_R1_H2_R1_H4_R1_H2_R1.H1 := by
  intro n hlo hhi he
  obtain ⟨j, hj⟩ := he
  have he : n = 2 * (n / 2) := by omega
  have h := allCases (n / 2) (by omega) (by omega)
  unfold Row at h
  rw [← he] at h
  exact h
