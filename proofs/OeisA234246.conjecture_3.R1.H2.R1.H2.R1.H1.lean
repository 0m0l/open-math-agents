import OMAReductions.R_OeisA234246_conjecture_3_R1_H2_R1_H2_R1

-- A smaller summand at most 128 always exists.
private abbrev Row (i : ℕ) : Prop :=
  let e := 2*i
  ∃ p : ℕ, p.Prime ∧ p ≤ 128 ∧ p < e ∧ (e-p).Prime ∧ p ≠ e-p

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases4 (i : ℕ) (lo : 4 ≤ i) (hi : i ≤ 18) : Row i := by
  interval_cases i
  · exact ⟨3, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨5, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases19 (i : ℕ) (lo : 19 ≤ i) (hi : i ≤ 33) : Row i := by
  interval_cases i
  · exact ⟨7, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨5, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases34 (i : ℕ) (lo : 34 ≤ i) (hi : i ≤ 48) : Row i := by
  interval_cases i
  · exact ⟨7, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases49 (i : ℕ) (lo : 49 ≤ i) (hi : i ≤ 63) : Row i := by
  interval_cases i
  · exact ⟨19, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨13, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases64 (i : ℕ) (lo : 64 ≤ i) (hi : i ≤ 78) : Row i := by
  interval_cases i
  · exact ⟨19, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨5, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases79 (i : ℕ) (lo : 79 ≤ i) (hi : i ≤ 93) : Row i := by
  interval_cases i
  · exact ⟨7, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨5, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases94 (i : ℕ) (lo : 94 ≤ i) (hi : i ≤ 108) : Row i := by
  interval_cases i
  · exact ⟨7, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨5, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases109 (i : ℕ) (lo : 109 ≤ i) (hi : i ≤ 123) : Row i := by
  interval_cases i
  · exact ⟨7, by norm_num⟩
  · exact ⟨23, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨5, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases124 (i : ℕ) (lo : 124 ≤ i) (hi : i ≤ 138) : Row i := by
  interval_cases i
  · exact ⟨7, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨5, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases139 (i : ℕ) (lo : 139 ≤ i) (hi : i ≤ 150) : Row i := by
  interval_cases i
  · exact ⟨7, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 4 ≤ i) (hi : i ≤ 150) : Row i := by
  by_cases hb4 : i ≤ 18
  · exact cases4 i (by omega) hb4
  by_cases hb19 : i ≤ 33
  · exact cases19 i (by omega) hb19
  by_cases hb34 : i ≤ 48
  · exact cases34 i (by omega) hb34
  by_cases hb49 : i ≤ 63
  · exact cases49 i (by omega) hb49
  by_cases hb64 : i ≤ 78
  · exact cases64 i (by omega) hb64
  by_cases hb79 : i ≤ 93
  · exact cases79 i (by omega) hb79
  by_cases hb94 : i ≤ 108
  · exact cases94 i (by omega) hb94
  by_cases hb109 : i ≤ 123
  · exact cases109 i (by omega) hb109
  by_cases hb124 : i ≤ 138
  · exact cases124 i (by omega) hb124
  exact cases139 i (by omega) hi

theorem OMA.solution : OMA.R_OeisA234246_conjecture_3_R1_H2_R1_H2_R1.H1 := by
  intro e hl hu he h _
  obtain ⟨i,hi⟩ := he
  have hw := allCases (e/2) (by omega) (by omega)
  unfold Row at hw
  rw [← show e = 2 * (e/2) by omega] at hw
  exact (h hw).elim
