import OMAReductions.R_oeis_a223175_R1_H2_R1_H2_R1

-- Use the quotient by two to index the required parity class.
private abbrev Row (i : ℕ) : Prop :=
  let n := 2 * i + 1
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + 8 * q

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases20076 (i : ℕ) (lo : 20076 ≤ i) (hi : i ≤ 20090) : Row i := by
  interval_cases i
  · exact ⟨40129, 3, by norm_num⟩
  · exact ⟨40099, 7, by norm_num⟩
  · exact ⟨39829, 41, by norm_num⟩
  · exact ⟨39863, 37, by norm_num⟩
  · exact ⟨40009, 19, by norm_num⟩
  · exact ⟨40123, 5, by norm_num⟩
  · exact ⟨40013, 19, by norm_num⟩
  · exact ⟨40151, 2, by norm_num⟩
  · exact ⟨40153, 2, by norm_num⟩
  · exact ⟨39827, 43, by norm_num⟩
  · exact ⟨40037, 17, by norm_num⟩
  · exact ⟨40151, 3, by norm_num⟩
  · exact ⟨40153, 3, by norm_num⟩
  · exact ⟨40163, 2, by norm_num⟩
  · exact ⟨40093, 11, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases20091 (i : ℕ) (lo : 20091 ≤ i) (hi : i ≤ 20105) : Row i := by
  interval_cases i
  · exact ⟨40127, 7, by norm_num⟩
  · exact ⟨40169, 2, by norm_num⟩
  · exact ⟨40163, 3, by norm_num⟩
  · exact ⟨40037, 19, by norm_num⟩
  · exact ⟨40151, 5, by norm_num⟩
  · exact ⟨40177, 2, by norm_num⟩
  · exact ⟨39659, 67, by norm_num⟩
  · exact ⟨40093, 13, by norm_num⟩
  · exact ⟨40111, 11, by norm_num⟩
  · exact ⟨40177, 3, by norm_num⟩
  · exact ⟨40163, 5, by norm_num⟩
  · exact ⟨40189, 2, by norm_num⟩
  · exact ⟨40151, 7, by norm_num⟩
  · exact ⟨40193, 2, by norm_num⟩
  · exact ⟨40123, 11, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases20106 (i : ℕ) (lo : 20106 ≤ i) (hi : i ≤ 20120) : Row i := by
  interval_cases i
  · exact ⟨40189, 3, by norm_num⟩
  · exact ⟨40127, 11, by norm_num⟩
  · exact ⟨40193, 3, by norm_num⟩
  · exact ⟨40163, 7, by norm_num⟩
  · exact ⟨40037, 23, by norm_num⟩
  · exact ⟨40087, 17, by norm_num⟩
  · exact ⟨40169, 7, by norm_num⟩
  · exact ⟨40123, 13, by norm_num⟩
  · exact ⟨40213, 2, by norm_num⟩
  · exact ⟨40127, 13, by norm_num⟩
  · exact ⟨40193, 5, by norm_num⟩
  · exact ⟨40099, 17, by norm_num⟩
  · exact ⟨40213, 3, by norm_num⟩
  · exact ⟨40151, 11, by norm_num⟩
  · exact ⟨40153, 11, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases20121 (i : ℕ) (lo : 20121 ≤ i) (hi : i ≤ 20135) : Row i := by
  interval_cases i
  · exact ⟨39659, 73, by norm_num⟩
  · exact ⟨40189, 7, by norm_num⟩
  · exact ⟨40231, 2, by norm_num⟩
  · exact ⟨40193, 7, by norm_num⟩
  · exact ⟨40163, 11, by norm_num⟩
  · exact ⟨40237, 2, by norm_num⟩
  · exact ⟨40231, 3, by norm_num⟩
  · exact ⟨40241, 2, by norm_num⟩
  · exact ⟨40123, 17, by norm_num⟩
  · exact ⟨40237, 3, by norm_num⟩
  · exact ⟨40127, 17, by norm_num⟩
  · exact ⟨40241, 3, by norm_num⟩
  · exact ⟨40163, 13, by norm_num⟩
  · exact ⟨40253, 2, by norm_num⟩
  · exact ⟨40231, 5, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases20136 (i : ℕ) (lo : 20136 ≤ i) (hi : i ≤ 20150) : Row i := by
  interval_cases i
  · exact ⟨40169, 13, by norm_num⟩
  · exact ⟨40123, 19, by norm_num⟩
  · exact ⟨40253, 3, by norm_num⟩
  · exact ⟨40127, 19, by norm_num⟩
  · exact ⟨40241, 5, by norm_num⟩
  · exact ⟨40099, 23, by norm_num⟩
  · exact ⟨40037, 31, by norm_num⟩
  · exact ⟨40231, 7, by norm_num⟩
  · exact ⟨40153, 17, by norm_num⟩
  · exact ⟨39659, 79, by norm_num⟩
  · exact ⟨40277, 2, by norm_num⟩
  · exact ⟨40111, 23, by norm_num⟩
  · exact ⟨40241, 7, by norm_num⟩
  · exact ⟨40283, 2, by norm_num⟩
  · exact ⟨40277, 3, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases20151 (i : ℕ) (lo : 20151 ≤ i) (hi : i ≤ 20165) : Row i := by
  interval_cases i
  · exact ⟨40151, 19, by norm_num⟩
  · exact ⟨40289, 2, by norm_num⟩
  · exact ⟨40283, 3, by norm_num⟩
  · exact ⟨40253, 7, by norm_num⟩
  · exact ⟨40127, 23, by norm_num⟩
  · exact ⟨40289, 3, by norm_num⟩
  · exact ⟨40163, 19, by norm_num⟩
  · exact ⟨40277, 5, by norm_num⟩
  · exact ⟨40231, 11, by norm_num⟩
  · exact ⟨40169, 19, by norm_num⟩
  · exact ⟨40283, 5, by norm_num⟩
  · exact ⟨40237, 11, by norm_num⟩
  · exact ⟨40031, 37, by norm_num⟩
  · exact ⟨40289, 5, by norm_num⟩
  · exact ⟨40099, 29, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases20166 (i : ℕ) (lo : 20166 ≤ i) (hi : i ≤ 20180) : Row i := by
  interval_cases i
  · exact ⟨40277, 7, by norm_num⟩
  · exact ⟨40231, 13, by norm_num⟩
  · exact ⟨40153, 23, by norm_num⟩
  · exact ⟨40283, 7, by norm_num⟩
  · exact ⟨40253, 11, by norm_num⟩
  · exact ⟨40111, 29, by norm_num⟩
  · exact ⟨40289, 7, by norm_num⟩
  · exact ⟨40163, 23, by norm_num⟩
  · exact ⟨40213, 17, by norm_num⟩
  · exact ⟨39863, 61, by norm_num⟩
  · exact ⟨40169, 23, by norm_num⟩
  · exact ⟨40123, 29, by norm_num⟩
  · exact ⟨40253, 13, by norm_num⟩
  · exact ⟨40343, 2, by norm_num⟩
  · exact ⟨40177, 23, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases20181 (i : ℕ) (lo : 20181 ≤ i) (hi : i ≤ 20195) : Row i := by
  interval_cases i
  · exact ⟨39827, 67, by norm_num⟩
  · exact ⟨40277, 11, by norm_num⟩
  · exact ⟨40351, 2, by norm_num⟩
  · exact ⟨39161, 151, by norm_num⟩
  · exact ⟨40283, 11, by norm_num⟩
  · exact ⟨40357, 2, by norm_num⟩
  · exact ⟨40351, 3, by norm_num⟩
  · exact ⟨40361, 2, by norm_num⟩
  · exact ⟨39667, 89, by norm_num⟩
  · exact ⟨40357, 3, by norm_num⟩
  · exact ⟨40343, 5, by norm_num⟩
  · exact ⟨40361, 3, by norm_num⟩
  · exact ⟨40283, 13, by norm_num⟩
  · exact ⟨40253, 17, by norm_num⟩
  · exact ⟨40351, 5, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases20196 (i : ℕ) (lo : 20196 ≤ i) (hi : i ≤ 20210) : Row i := by
  interval_cases i
  · exact ⟨40289, 13, by norm_num⟩
  · exact ⟨40163, 29, by norm_num⟩
  · exact ⟨40357, 5, by norm_num⟩
  · exact ⟨40343, 7, by norm_num⟩
  · exact ⟨40361, 5, by norm_num⟩
  · exact ⟨40387, 2, by norm_num⟩
  · exact ⟨40253, 19, by norm_num⟩
  · exact ⟨40351, 7, by norm_num⟩
  · exact ⟨40177, 29, by norm_num⟩
  · exact ⟨40387, 3, by norm_num⟩
  · exact ⟨40357, 7, by norm_num⟩
  · exact ⟨40231, 23, by norm_num⟩
  · exact ⟨40361, 7, by norm_num⟩
  · exact ⟨40283, 17, by norm_num⟩
  · exact ⟨40237, 23, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases20211 (i : ℕ) (lo : 20211 ≤ i) (hi : i ≤ 20225) : Row i := by
  interval_cases i
  · exact ⟨40127, 37, by norm_num⟩
  · exact ⟨40289, 17, by norm_num⟩
  · exact ⟨40387, 5, by norm_num⟩
  · exact ⟨40277, 19, by norm_num⟩
  · exact ⟨40343, 11, by norm_num⟩
  · exact ⟨40009, 53, by norm_num⟩
  · exact ⟨40283, 19, by norm_num⟩
  · exact ⟨40253, 23, by norm_num⟩
  · exact ⟨40423, 2, by norm_num⟩
  · exact ⟨40289, 19, by norm_num⟩
  · exact ⟨40427, 2, by norm_num⟩
  · exact ⟨40429, 2, by norm_num⟩
  · exact ⟨40423, 3, by norm_num⟩
  · exact ⟨40433, 2, by norm_num⟩
  · exact ⟨40427, 3, by norm_num⟩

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

theorem OMA.solution : OMA.R_oeis_a223175_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi ho _ _ _
  obtain ⟨j, hj⟩ := ho
  have he : n = 2 * (n / 2) + 1 := by omega
  have h := allCases (n / 2) (by omega) (by omega)
  unfold Row at h
  rw [← he] at h
  exact h
