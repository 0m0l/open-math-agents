import OMAReductions.R_OeisA234642_conjecture_R2_H1_R2_H2_R1_H2_R1

-- Each row gives an explicit witness for the linear prime conditions.
private abbrev Row (i : ℕ) : Prop :=
  ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ (2*i+1) ∧ (d + 3).Prime ∧ ((2*i+1) - d).Prime

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases100 (i : ℕ) (lo : 100 ≤ i) (hi : i ≤ 114) : Row i := by
  interval_cases i
  · exact ⟨2, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨8, by norm_num⟩
  · exact ⟨8, by norm_num⟩
  · exact ⟨10, by norm_num⟩
  · exact ⟨14, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨20, by norm_num⟩
  · exact ⟨8, by norm_num⟩
  · exact ⟨10, by norm_num⟩
  · exact ⟨26, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨2, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases115 (i : ℕ) (lo : 115 ≤ i) (hi : i ≤ 129) : Row i := by
  interval_cases i
  · exact ⟨2, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨10, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨8, by norm_num⟩
  · exact ⟨8, by norm_num⟩
  · exact ⟨10, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨16, by norm_num⟩
  · exact ⟨2, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases130 (i : ℕ) (lo : 130 ≤ i) (hi : i ≤ 144) : Row i := by
  interval_cases i
  · exact ⟨4, by norm_num⟩
  · exact ⟨34, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨28, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨8, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨8, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases145 (i : ℕ) (lo : 145 ≤ i) (hi : i ≤ 159) : Row i := by
  interval_cases i
  · exact ⟨8, by norm_num⟩
  · exact ⟨10, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨16, by norm_num⟩
  · exact ⟨8, by norm_num⟩
  · exact ⟨10, by norm_num⟩
  · exact ⟨28, by norm_num⟩
  · exact ⟨14, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨2, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases160 (i : ℕ) (lo : 160 ≤ i) (hi : i ≤ 174) : Row i := by
  interval_cases i
  · exact ⟨4, by norm_num⟩
  · exact ⟨10, by norm_num⟩
  · exact ⟨8, by norm_num⟩
  · exact ⟨10, by norm_num⟩
  · exact ⟨16, by norm_num⟩
  · exact ⟨14, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨20, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨26, by norm_num⟩
  · exact ⟨8, by norm_num⟩
  · exact ⟨10, by norm_num⟩
  · exact ⟨2, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases175 (i : ℕ) (lo : 175 ≤ i) (hi : i ≤ 189) : Row i := by
  interval_cases i
  · exact ⟨2, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨10, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨16, by norm_num⟩
  · exact ⟨8, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨14, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨20, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases190 (i : ℕ) (lo : 190 ≤ i) (hi : i ≤ 204) : Row i := by
  interval_cases i
  · exact ⟨2, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨10, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨16, by norm_num⟩
  · exact ⟨8, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨10, by norm_num⟩
  · exact ⟨8, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases205 (i : ℕ) (lo : 205 ≤ i) (hi : i ≤ 219) : Row i := by
  interval_cases i
  · exact ⟨2, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨14, by norm_num⟩
  · exact ⟨8, by norm_num⟩
  · exact ⟨10, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨8, by norm_num⟩
  · exact ⟨8, by norm_num⟩
  · exact ⟨10, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨8, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases220 (i : ℕ) (lo : 220 ≤ i) (hi : i ≤ 234) : Row i := by
  interval_cases i
  · exact ⟨2, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨10, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨16, by norm_num⟩
  · exact ⟨8, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨2, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases235 (i : ℕ) (lo : 235 ≤ i) (hi : i ≤ 249) : Row i := by
  interval_cases i
  · exact ⟨4, by norm_num⟩
  · exact ⟨10, by norm_num⟩
  · exact ⟨8, by norm_num⟩
  · exact ⟨10, by norm_num⟩
  · exact ⟨16, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨28, by norm_num⟩
  · exact ⟨8, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨10, by norm_num⟩
  · exact ⟨8, by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 100 ≤ i) (hi : i ≤ 249) : Row i := by
  by_cases hb100 : i ≤ 114
  · exact cases100 i (by omega) hb100
  by_cases hb115 : i ≤ 129
  · exact cases115 i (by omega) hb115
  by_cases hb130 : i ≤ 144
  · exact cases130 i (by omega) hb130
  by_cases hb145 : i ≤ 159
  · exact cases145 i (by omega) hb145
  by_cases hb160 : i ≤ 174
  · exact cases160 i (by omega) hb160
  by_cases hb175 : i ≤ 189
  · exact cases175 i (by omega) hb175
  by_cases hb190 : i ≤ 204
  · exact cases190 i (by omega) hb190
  by_cases hb205 : i ≤ 219
  · exact cases205 i (by omega) hb205
  by_cases hb220 : i ≤ 234
  · exact cases220 i (by omega) hb220
  exact cases235 i (by omega) hi

theorem OMA.solution : OMA.R_OeisA234642_conjecture_R2_H1_R2_H2_R1_H2_R1.H1 := by
  intro n hl hh hp _
  obtain ⟨k, rfl⟩ := hp.odd_of_ne_two (by omega)
  exact allCases k (by omega) (by omega)
