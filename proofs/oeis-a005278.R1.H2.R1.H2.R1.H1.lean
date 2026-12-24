import OMAReductions.R_oeis_a005278_R1_H2_R1_H2_R1

-- Use the quotient by two to index the required parity class.
private abbrev Row (i : ℕ) : Prop :=
  let n := 2 * i + 1
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = n + 1

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases5075 (i : ℕ) (lo : 5075 ≤ i) (hi : i ≤ 5089) : Row i := by
  interval_cases i
  · exact ⟨11, 10141, by norm_num⟩
  · exact ⟨3, 10151, by norm_num⟩
  · exact ⟨5, 10151, by norm_num⟩
  · exact ⟨7, 10151, by norm_num⟩
  · exact ⟨19, 10141, by norm_num⟩
  · exact ⟨3, 10159, by norm_num⟩
  · exact ⟨5, 10159, by norm_num⟩
  · exact ⟨3, 10163, by norm_num⟩
  · exact ⟨5, 10163, by norm_num⟩
  · exact ⟨7, 10163, by norm_num⟩
  · exact ⟨3, 10169, by norm_num⟩
  · exact ⟨5, 10169, by norm_num⟩
  · exact ⟨7, 10169, by norm_num⟩
  · exact ⟨19, 10159, by norm_num⟩
  · exact ⟨3, 10177, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases5090 (i : ℕ) (lo : 5090 ≤ i) (hi : i ≤ 5104) : Row i := by
  interval_cases i
  · exact ⟨5, 10177, by norm_num⟩
  · exact ⟨3, 10181, by norm_num⟩
  · exact ⟨5, 10181, by norm_num⟩
  · exact ⟨7, 10181, by norm_num⟩
  · exact ⟨13, 10177, by norm_num⟩
  · exact ⟨11, 10181, by norm_num⟩
  · exact ⟨13, 10181, by norm_num⟩
  · exact ⟨3, 10193, by norm_num⟩
  · exact ⟨5, 10193, by norm_num⟩
  · exact ⟨7, 10193, by norm_num⟩
  · exact ⟨43, 10159, by norm_num⟩
  · exact ⟨11, 10193, by norm_num⟩
  · exact ⟨13, 10193, by norm_num⟩
  · exact ⟨31, 10177, by norm_num⟩
  · exact ⟨17, 10193, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases5105 (i : ℕ) (lo : 5105 ≤ i) (hi : i ≤ 5119) : Row i := by
  interval_cases i
  · exact ⟨19, 10193, by norm_num⟩
  · exact ⟨3, 10211, by norm_num⟩
  · exact ⟨5, 10211, by norm_num⟩
  · exact ⟨7, 10211, by norm_num⟩
  · exact ⟨43, 10177, by norm_num⟩
  · exact ⟨11, 10211, by norm_num⟩
  · exact ⟨13, 10211, by norm_num⟩
  · exact ⟨3, 10223, by norm_num⟩
  · exact ⟨5, 10223, by norm_num⟩
  · exact ⟨7, 10223, by norm_num⟩
  · exact ⟨73, 10159, by norm_num⟩
  · exact ⟨11, 10223, by norm_num⟩
  · exact ⟨13, 10223, by norm_num⟩
  · exact ⟨61, 10177, by norm_num⟩
  · exact ⟨17, 10223, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases5120 (i : ℕ) (lo : 5120 ≤ i) (hi : i ≤ 5134) : Row i := by
  interval_cases i
  · exact ⟨19, 10223, by norm_num⟩
  · exact ⟨67, 10177, by norm_num⟩
  · exact ⟨3, 10243, by norm_num⟩
  · exact ⟨5, 10243, by norm_num⟩
  · exact ⟨3, 10247, by norm_num⟩
  · exact ⟨5, 10247, by norm_num⟩
  · exact ⟨7, 10247, by norm_num⟩
  · exact ⟨3, 10253, by norm_num⟩
  · exact ⟨5, 10253, by norm_num⟩
  · exact ⟨7, 10253, by norm_num⟩
  · exact ⟨3, 10259, by norm_num⟩
  · exact ⟨5, 10259, by norm_num⟩
  · exact ⟨7, 10259, by norm_num⟩
  · exact ⟨109, 10159, by norm_num⟩
  · exact ⟨3, 10267, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases5135 (i : ℕ) (lo : 5135 ≤ i) (hi : i ≤ 5149) : Row i := by
  interval_cases i
  · exact ⟨5, 10267, by norm_num⟩
  · exact ⟨3, 10271, by norm_num⟩
  · exact ⟨3, 10273, by norm_num⟩
  · exact ⟨5, 10273, by norm_num⟩
  · exact ⟨7, 10273, by norm_num⟩
  · exact ⟨11, 10271, by norm_num⟩
  · exact ⟨11, 10273, by norm_num⟩
  · exact ⟨13, 10273, by norm_num⟩
  · exact ⟨17, 10271, by norm_num⟩
  · exact ⟨17, 10273, by norm_num⟩
  · exact ⟨3, 10289, by norm_num⟩
  · exact ⟨5, 10289, by norm_num⟩
  · exact ⟨7, 10289, by norm_num⟩
  · exact ⟨31, 10267, by norm_num⟩
  · exact ⟨11, 10289, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases5150 (i : ℕ) (lo : 5150 ≤ i) (hi : i ≤ 5164) : Row i := by
  interval_cases i
  · exact ⟨13, 10289, by norm_num⟩
  · exact ⟨3, 10301, by norm_num⟩
  · exact ⟨3, 10303, by norm_num⟩
  · exact ⟨5, 10303, by norm_num⟩
  · exact ⟨7, 10303, by norm_num⟩
  · exact ⟨11, 10301, by norm_num⟩
  · exact ⟨11, 10303, by norm_num⟩
  · exact ⟨3, 10313, by norm_num⟩
  · exact ⟨5, 10313, by norm_num⟩
  · exact ⟨7, 10313, by norm_num⟩
  · exact ⟨19, 10303, by norm_num⟩
  · exact ⟨3, 10321, by norm_num⟩
  · exact ⟨5, 10321, by norm_num⟩
  · exact ⟨7, 10321, by norm_num⟩
  · exact ⟨17, 10313, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases5165 (i : ℕ) (lo : 5165 ≤ i) (hi : i ≤ 5179) : Row i := by
  interval_cases i
  · exact ⟨11, 10321, by norm_num⟩
  · exact ⟨3, 10331, by norm_num⟩
  · exact ⟨3, 10333, by norm_num⟩
  · exact ⟨5, 10333, by norm_num⟩
  · exact ⟨3, 10337, by norm_num⟩
  · exact ⟨5, 10337, by norm_num⟩
  · exact ⟨7, 10337, by norm_num⟩
  · exact ⟨3, 10343, by norm_num⟩
  · exact ⟨5, 10343, by norm_num⟩
  · exact ⟨7, 10343, by norm_num⟩
  · exact ⟨19, 10333, by norm_num⟩
  · exact ⟨11, 10343, by norm_num⟩
  · exact ⟨13, 10343, by norm_num⟩
  · exact ⟨37, 10321, by norm_num⟩
  · exact ⟨3, 10357, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases5180 (i : ℕ) (lo : 5180 ≤ i) (hi : i ≤ 5194) : Row i := by
  interval_cases i
  · exact ⟨5, 10357, by norm_num⟩
  · exact ⟨7, 10357, by norm_num⟩
  · exact ⟨23, 10343, by norm_num⟩
  · exact ⟨11, 10357, by norm_num⟩
  · exact ⟨13, 10357, by norm_num⟩
  · exact ⟨3, 10369, by norm_num⟩
  · exact ⟨5, 10369, by norm_num⟩
  · exact ⟨7, 10369, by norm_num⟩
  · exact ⟨41, 10337, by norm_num⟩
  · exact ⟨11, 10369, by norm_num⟩
  · exact ⟨13, 10369, by norm_num⟩
  · exact ⟨41, 10343, by norm_num⟩
  · exact ⟨17, 10369, by norm_num⟩
  · exact ⟨19, 10369, by norm_num⟩
  · exact ⟨47, 10343, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases5195 (i : ℕ) (lo : 5195 ≤ i) (hi : i ≤ 5209) : Row i := by
  interval_cases i
  · exact ⟨23, 10369, by norm_num⟩
  · exact ⟨3, 10391, by norm_num⟩
  · exact ⟨5, 10391, by norm_num⟩
  · exact ⟨7, 10391, by norm_num⟩
  · exact ⟨31, 10369, by norm_num⟩
  · exact ⟨3, 10399, by norm_num⟩
  · exact ⟨5, 10399, by norm_num⟩
  · exact ⟨7, 10399, by norm_num⟩
  · exact ⟨17, 10391, by norm_num⟩
  · exact ⟨11, 10399, by norm_num⟩
  · exact ⟨13, 10399, by norm_num⟩
  · exact ⟨23, 10391, by norm_num⟩
  · exact ⟨17, 10399, by norm_num⟩
  · exact ⟨19, 10399, by norm_num⟩
  · exact ⟨29, 10391, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases5210 (i : ℕ) (lo : 5210 ≤ i) (hi : i ≤ 5224) : Row i := by
  interval_cases i
  · exact ⟨23, 10399, by norm_num⟩
  · exact ⟨67, 10357, by norm_num⟩
  · exact ⟨83, 10343, by norm_num⟩
  · exact ⟨29, 10399, by norm_num⟩
  · exact ⟨3, 10427, by norm_num⟩
  · exact ⟨3, 10429, by norm_num⟩
  · exact ⟨5, 10429, by norm_num⟩
  · exact ⟨3, 10433, by norm_num⟩
  · exact ⟨5, 10433, by norm_num⟩
  · exact ⟨7, 10433, by norm_num⟩
  · exact ⟨13, 10429, by norm_num⟩
  · exact ⟨11, 10433, by norm_num⟩
  · exact ⟨13, 10433, by norm_num⟩
  · exact ⟨19, 10429, by norm_num⟩
  · exact ⟨17, 10433, by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 5075 ≤ i) (hi : i ≤ 5224) : Row i := by
  by_cases hb5075 : i ≤ 5089
  · exact cases5075 i (by omega) hb5075
  by_cases hb5090 : i ≤ 5104
  · exact cases5090 i (by omega) hb5090
  by_cases hb5105 : i ≤ 5119
  · exact cases5105 i (by omega) hb5105
  by_cases hb5120 : i ≤ 5134
  · exact cases5120 i (by omega) hb5120
  by_cases hb5135 : i ≤ 5149
  · exact cases5135 i (by omega) hb5135
  by_cases hb5150 : i ≤ 5164
  · exact cases5150 i (by omega) hb5150
  by_cases hb5165 : i ≤ 5179
  · exact cases5165 i (by omega) hb5165
  by_cases hb5180 : i ≤ 5194
  · exact cases5180 i (by omega) hb5180
  by_cases hb5195 : i ≤ 5209
  · exact cases5195 i (by omega) hb5195
  exact cases5210 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a005278_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi ho _
  obtain ⟨j, hj⟩ := ho
  have he : n = 2 * (n / 2) + 1 := by omega
  have h := allCases (n / 2) (by omega) (by omega)
  unfold Row at h
  rw [← he] at h
  exact h
