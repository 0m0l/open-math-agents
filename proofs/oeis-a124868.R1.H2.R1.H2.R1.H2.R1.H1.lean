import OMAReductions.R_oeis_a124868_R1_H2_R1_H2_R1_H2_R1

-- Use the quotient by two to index the required parity class.
private abbrev Row (i : ℕ) : Prop :=
  let n := 2 * i + 1
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p ≠ 3 ∧ p + q = 3 + n

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases5074 (i : ℕ) (lo : 5074 ≤ i) (hi : i ≤ 5088) : Row i := by
  interval_cases i
  · exact ⟨11, 10141, by norm_num⟩
  · exact ⟨13, 10141, by norm_num⟩
  · exact ⟨5, 10151, by norm_num⟩
  · exact ⟨7, 10151, by norm_num⟩
  · exact ⟨19, 10141, by norm_num⟩
  · exact ⟨11, 10151, by norm_num⟩
  · exact ⟨5, 10159, by norm_num⟩
  · exact ⟨7, 10159, by norm_num⟩
  · exact ⟨5, 10163, by norm_num⟩
  · exact ⟨7, 10163, by norm_num⟩
  · exact ⟨13, 10159, by norm_num⟩
  · exact ⟨5, 10169, by norm_num⟩
  · exact ⟨7, 10169, by norm_num⟩
  · exact ⟨19, 10159, by norm_num⟩
  · exact ⟨11, 10169, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases5089 (i : ℕ) (lo : 5089 ≤ i) (hi : i ≤ 5103) : Row i := by
  interval_cases i
  · exact ⟨5, 10177, by norm_num⟩
  · exact ⟨7, 10177, by norm_num⟩
  · exact ⟨5, 10181, by norm_num⟩
  · exact ⟨7, 10181, by norm_num⟩
  · exact ⟨13, 10177, by norm_num⟩
  · exact ⟨11, 10181, by norm_num⟩
  · exact ⟨13, 10181, by norm_num⟩
  · exact ⟨19, 10177, by norm_num⟩
  · exact ⟨5, 10193, by norm_num⟩
  · exact ⟨7, 10193, by norm_num⟩
  · exact ⟨43, 10159, by norm_num⟩
  · exact ⟨11, 10193, by norm_num⟩
  · exact ⟨13, 10193, by norm_num⟩
  · exact ⟨31, 10177, by norm_num⟩
  · exact ⟨17, 10193, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases5104 (i : ℕ) (lo : 5104 ≤ i) (hi : i ≤ 5118) : Row i := by
  interval_cases i
  · exact ⟨19, 10193, by norm_num⟩
  · exact ⟨37, 10177, by norm_num⟩
  · exact ⟨5, 10211, by norm_num⟩
  · exact ⟨7, 10211, by norm_num⟩
  · exact ⟨43, 10177, by norm_num⟩
  · exact ⟨11, 10211, by norm_num⟩
  · exact ⟨13, 10211, by norm_num⟩
  · exact ⟨67, 10159, by norm_num⟩
  · exact ⟨5, 10223, by norm_num⟩
  · exact ⟨7, 10223, by norm_num⟩
  · exact ⟨73, 10159, by norm_num⟩
  · exact ⟨11, 10223, by norm_num⟩
  · exact ⟨13, 10223, by norm_num⟩
  · exact ⟨61, 10177, by norm_num⟩
  · exact ⟨17, 10223, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases5119 (i : ℕ) (lo : 5119 ≤ i) (hi : i ≤ 5133) : Row i := by
  interval_cases i
  · exact ⟨19, 10223, by norm_num⟩
  · exact ⟨67, 10177, by norm_num⟩
  · exact ⟨23, 10223, by norm_num⟩
  · exact ⟨5, 10243, by norm_num⟩
  · exact ⟨7, 10243, by norm_num⟩
  · exact ⟨5, 10247, by norm_num⟩
  · exact ⟨7, 10247, by norm_num⟩
  · exact ⟨13, 10243, by norm_num⟩
  · exact ⟨5, 10253, by norm_num⟩
  · exact ⟨7, 10253, by norm_num⟩
  · exact ⟨19, 10243, by norm_num⟩
  · exact ⟨5, 10259, by norm_num⟩
  · exact ⟨7, 10259, by norm_num⟩
  · exact ⟨109, 10159, by norm_num⟩
  · exact ⟨11, 10259, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases5134 (i : ℕ) (lo : 5134 ≤ i) (hi : i ≤ 5148) : Row i := by
  interval_cases i
  · exact ⟨5, 10267, by norm_num⟩
  · exact ⟨7, 10267, by norm_num⟩
  · exact ⟨5, 10271, by norm_num⟩
  · exact ⟨5, 10273, by norm_num⟩
  · exact ⟨7, 10273, by norm_num⟩
  · exact ⟨11, 10271, by norm_num⟩
  · exact ⟨11, 10273, by norm_num⟩
  · exact ⟨13, 10273, by norm_num⟩
  · exact ⟨17, 10271, by norm_num⟩
  · exact ⟨17, 10273, by norm_num⟩
  · exact ⟨19, 10273, by norm_num⟩
  · exact ⟨5, 10289, by norm_num⟩
  · exact ⟨7, 10289, by norm_num⟩
  · exact ⟨31, 10267, by norm_num⟩
  · exact ⟨11, 10289, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases5149 (i : ℕ) (lo : 5149 ≤ i) (hi : i ≤ 5163) : Row i := by
  interval_cases i
  · exact ⟨13, 10289, by norm_num⟩
  · exact ⟨31, 10273, by norm_num⟩
  · exact ⟨5, 10301, by norm_num⟩
  · exact ⟨5, 10303, by norm_num⟩
  · exact ⟨7, 10303, by norm_num⟩
  · exact ⟨11, 10301, by norm_num⟩
  · exact ⟨11, 10303, by norm_num⟩
  · exact ⟨13, 10303, by norm_num⟩
  · exact ⟨5, 10313, by norm_num⟩
  · exact ⟨7, 10313, by norm_num⟩
  · exact ⟨19, 10303, by norm_num⟩
  · exact ⟨11, 10313, by norm_num⟩
  · exact ⟨5, 10321, by norm_num⟩
  · exact ⟨7, 10321, by norm_num⟩
  · exact ⟨17, 10313, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases5164 (i : ℕ) (lo : 5164 ≤ i) (hi : i ≤ 5178) : Row i := by
  interval_cases i
  · exact ⟨11, 10321, by norm_num⟩
  · exact ⟨13, 10321, by norm_num⟩
  · exact ⟨5, 10331, by norm_num⟩
  · exact ⟨5, 10333, by norm_num⟩
  · exact ⟨7, 10333, by norm_num⟩
  · exact ⟨5, 10337, by norm_num⟩
  · exact ⟨7, 10337, by norm_num⟩
  · exact ⟨13, 10333, by norm_num⟩
  · exact ⟨5, 10343, by norm_num⟩
  · exact ⟨7, 10343, by norm_num⟩
  · exact ⟨19, 10333, by norm_num⟩
  · exact ⟨11, 10343, by norm_num⟩
  · exact ⟨13, 10343, by norm_num⟩
  · exact ⟨37, 10321, by norm_num⟩
  · exact ⟨17, 10343, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases5179 (i : ℕ) (lo : 5179 ≤ i) (hi : i ≤ 5193) : Row i := by
  interval_cases i
  · exact ⟨5, 10357, by norm_num⟩
  · exact ⟨7, 10357, by norm_num⟩
  · exact ⟨23, 10343, by norm_num⟩
  · exact ⟨11, 10357, by norm_num⟩
  · exact ⟨13, 10357, by norm_num⟩
  · exact ⟨29, 10343, by norm_num⟩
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
private theorem cases5194 (i : ℕ) (lo : 5194 ≤ i) (hi : i ≤ 5208) : Row i := by
  interval_cases i
  · exact ⟨23, 10369, by norm_num⟩
  · exact ⟨37, 10357, by norm_num⟩
  · exact ⟨5, 10391, by norm_num⟩
  · exact ⟨7, 10391, by norm_num⟩
  · exact ⟨31, 10369, by norm_num⟩
  · exact ⟨11, 10391, by norm_num⟩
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
private theorem cases5209 (i : ℕ) (lo : 5209 ≤ i) (hi : i ≤ 5223) : Row i := by
  interval_cases i
  · exact ⟨23, 10399, by norm_num⟩
  · exact ⟨67, 10357, by norm_num⟩
  · exact ⟨83, 10343, by norm_num⟩
  · exact ⟨29, 10399, by norm_num⟩
  · exact ⟨31, 10399, by norm_num⟩
  · exact ⟨5, 10427, by norm_num⟩
  · exact ⟨5, 10429, by norm_num⟩
  · exact ⟨7, 10429, by norm_num⟩
  · exact ⟨5, 10433, by norm_num⟩
  · exact ⟨7, 10433, by norm_num⟩
  · exact ⟨13, 10429, by norm_num⟩
  · exact ⟨11, 10433, by norm_num⟩
  · exact ⟨13, 10433, by norm_num⟩
  · exact ⟨19, 10429, by norm_num⟩
  · exact ⟨17, 10433, by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 5074 ≤ i) (hi : i ≤ 5223) : Row i := by
  by_cases hb5074 : i ≤ 5088
  · exact cases5074 i (by omega) hb5074
  by_cases hb5089 : i ≤ 5103
  · exact cases5089 i (by omega) hb5089
  by_cases hb5104 : i ≤ 5118
  · exact cases5104 i (by omega) hb5104
  by_cases hb5119 : i ≤ 5133
  · exact cases5119 i (by omega) hb5119
  by_cases hb5134 : i ≤ 5148
  · exact cases5134 i (by omega) hb5134
  by_cases hb5149 : i ≤ 5163
  · exact cases5149 i (by omega) hb5149
  by_cases hb5164 : i ≤ 5178
  · exact cases5164 i (by omega) hb5164
  by_cases hb5179 : i ≤ 5193
  · exact cases5179 i (by omega) hb5179
  by_cases hb5194 : i ≤ 5208
  · exact cases5194 i (by omega) hb5194
  exact cases5209 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a124868_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi hp
  obtain ⟨j, hj⟩ := hp.odd_of_ne_two (by omega)
  have he : n = 2 * (n / 2) + 1 := by omega
  have h := allCases (n / 2) (by omega) (by omega)
  unfold Row at h
  rw [← he] at h
  exact h
