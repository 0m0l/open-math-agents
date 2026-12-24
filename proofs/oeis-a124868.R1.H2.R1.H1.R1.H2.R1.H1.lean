import OMAReductions.R_oeis_a124868_R1_H2_R1_H1_R1_H2_R1

-- Use the quotient by two to index the required parity class.
private abbrev Row (i : ℕ) : Prop :=
  let n := 2 * i
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = n

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases5076 (i : ℕ) (lo : 5076 ≤ i) (hi : i ≤ 5090) : Row i := by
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
private theorem cases5091 (i : ℕ) (lo : 5091 ≤ i) (hi : i ≤ 5105) : Row i := by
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
private theorem cases5106 (i : ℕ) (lo : 5106 ≤ i) (hi : i ≤ 5120) : Row i := by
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
private theorem cases5121 (i : ℕ) (lo : 5121 ≤ i) (hi : i ≤ 5135) : Row i := by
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
private theorem cases5136 (i : ℕ) (lo : 5136 ≤ i) (hi : i ≤ 5150) : Row i := by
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
private theorem cases5151 (i : ℕ) (lo : 5151 ≤ i) (hi : i ≤ 5165) : Row i := by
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
private theorem cases5166 (i : ℕ) (lo : 5166 ≤ i) (hi : i ≤ 5180) : Row i := by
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
private theorem cases5181 (i : ℕ) (lo : 5181 ≤ i) (hi : i ≤ 5195) : Row i := by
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
private theorem cases5196 (i : ℕ) (lo : 5196 ≤ i) (hi : i ≤ 5210) : Row i := by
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
private theorem cases5211 (i : ℕ) (lo : 5211 ≤ i) (hi : i ≤ 5225) : Row i := by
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
private theorem allCases (i : ℕ) (lo : 5076 ≤ i) (hi : i ≤ 5225) : Row i := by
  by_cases hb5076 : i ≤ 5090
  · exact cases5076 i (by omega) hb5076
  by_cases hb5091 : i ≤ 5105
  · exact cases5091 i (by omega) hb5091
  by_cases hb5106 : i ≤ 5120
  · exact cases5106 i (by omega) hb5106
  by_cases hb5121 : i ≤ 5135
  · exact cases5121 i (by omega) hb5121
  by_cases hb5136 : i ≤ 5150
  · exact cases5136 i (by omega) hb5136
  by_cases hb5151 : i ≤ 5165
  · exact cases5151 i (by omega) hb5151
  by_cases hb5166 : i ≤ 5180
  · exact cases5166 i (by omega) hb5166
  by_cases hb5181 : i ≤ 5195
  · exact cases5181 i (by omega) hb5181
  by_cases hb5196 : i ≤ 5210
  · exact cases5196 i (by omega) hb5196
  exact cases5211 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a124868_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro n hlo hhi he
  obtain ⟨j, hj⟩ := he
  have he : n = 2 * (n / 2) := by omega
  have h := allCases (n / 2) (by omega) (by omega)
  unfold Row at h
  rw [← he] at h
  exact h
