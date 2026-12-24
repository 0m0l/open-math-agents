import OMAReductions.R_oeis_a059965_R2_H2_R1_H2_R1_H2_R1

-- Fix the first prime to be 2, then split the remaining even number.
private abbrev Row (i : ℕ) : Prop :=
  ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 2*i

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases61 (i : ℕ) (lo : 61 ≤ i) (hi : i ≤ 75) : Row i := by
  interval_cases i
  · exact ⟨2, 7, 113, by norm_num⟩
  · exact ⟨2, 13, 109, by norm_num⟩
  · exact ⟨2, 11, 113, by norm_num⟩
  · exact ⟨2, 13, 113, by norm_num⟩
  · exact ⟨2, 19, 109, by norm_num⟩
  · exact ⟨2, 3, 127, by norm_num⟩
  · exact ⟨2, 5, 127, by norm_num⟩
  · exact ⟨2, 3, 131, by norm_num⟩
  · exact ⟨2, 5, 131, by norm_num⟩
  · exact ⟨2, 7, 131, by norm_num⟩
  · exact ⟨2, 3, 137, by norm_num⟩
  · exact ⟨2, 3, 139, by norm_num⟩
  · exact ⟨2, 5, 139, by norm_num⟩
  · exact ⟨2, 7, 139, by norm_num⟩
  · exact ⟨2, 11, 137, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases76 (i : ℕ) (lo : 76 ≤ i) (hi : i ≤ 90) : Row i := by
  interval_cases i
  · exact ⟨2, 11, 139, by norm_num⟩
  · exact ⟨2, 3, 149, by norm_num⟩
  · exact ⟨2, 3, 151, by norm_num⟩
  · exact ⟨2, 5, 151, by norm_num⟩
  · exact ⟨2, 7, 151, by norm_num⟩
  · exact ⟨2, 3, 157, by norm_num⟩
  · exact ⟨2, 5, 157, by norm_num⟩
  · exact ⟨2, 7, 157, by norm_num⟩
  · exact ⟨2, 3, 163, by norm_num⟩
  · exact ⟨2, 5, 163, by norm_num⟩
  · exact ⟨2, 3, 167, by norm_num⟩
  · exact ⟨2, 5, 167, by norm_num⟩
  · exact ⟨2, 7, 167, by norm_num⟩
  · exact ⟨2, 3, 173, by norm_num⟩
  · exact ⟨2, 5, 173, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases91 (i : ℕ) (lo : 91 ≤ i) (hi : i ≤ 105) : Row i := by
  interval_cases i
  · exact ⟨2, 7, 173, by norm_num⟩
  · exact ⟨2, 3, 179, by norm_num⟩
  · exact ⟨2, 3, 181, by norm_num⟩
  · exact ⟨2, 5, 181, by norm_num⟩
  · exact ⟨2, 7, 181, by norm_num⟩
  · exact ⟨2, 11, 179, by norm_num⟩
  · exact ⟨2, 11, 181, by norm_num⟩
  · exact ⟨2, 3, 191, by norm_num⟩
  · exact ⟨2, 3, 193, by norm_num⟩
  · exact ⟨2, 5, 193, by norm_num⟩
  · exact ⟨2, 3, 197, by norm_num⟩
  · exact ⟨2, 3, 199, by norm_num⟩
  · exact ⟨2, 5, 199, by norm_num⟩
  · exact ⟨2, 7, 199, by norm_num⟩
  · exact ⟨2, 11, 197, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases106 (i : ℕ) (lo : 106 ≤ i) (hi : i ≤ 120) : Row i := by
  interval_cases i
  · exact ⟨2, 11, 199, by norm_num⟩
  · exact ⟨2, 13, 199, by norm_num⟩
  · exact ⟨2, 3, 211, by norm_num⟩
  · exact ⟨2, 5, 211, by norm_num⟩
  · exact ⟨2, 7, 211, by norm_num⟩
  · exact ⟨2, 23, 197, by norm_num⟩
  · exact ⟨2, 11, 211, by norm_num⟩
  · exact ⟨2, 13, 211, by norm_num⟩
  · exact ⟨2, 3, 223, by norm_num⟩
  · exact ⟨2, 5, 223, by norm_num⟩
  · exact ⟨2, 3, 227, by norm_num⟩
  · exact ⟨2, 3, 229, by norm_num⟩
  · exact ⟨2, 5, 229, by norm_num⟩
  · exact ⟨2, 3, 233, by norm_num⟩
  · exact ⟨2, 5, 233, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases121 (i : ℕ) (lo : 121 ≤ i) (hi : i ≤ 135) : Row i := by
  interval_cases i
  · exact ⟨2, 7, 233, by norm_num⟩
  · exact ⟨2, 3, 239, by norm_num⟩
  · exact ⟨2, 3, 241, by norm_num⟩
  · exact ⟨2, 5, 241, by norm_num⟩
  · exact ⟨2, 7, 241, by norm_num⟩
  · exact ⟨2, 11, 239, by norm_num⟩
  · exact ⟨2, 11, 241, by norm_num⟩
  · exact ⟨2, 3, 251, by norm_num⟩
  · exact ⟨2, 5, 251, by norm_num⟩
  · exact ⟨2, 7, 251, by norm_num⟩
  · exact ⟨2, 3, 257, by norm_num⟩
  · exact ⟨2, 5, 257, by norm_num⟩
  · exact ⟨2, 7, 257, by norm_num⟩
  · exact ⟨2, 3, 263, by norm_num⟩
  · exact ⟨2, 5, 263, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases136 (i : ℕ) (lo : 136 ≤ i) (hi : i ≤ 150) : Row i := by
  interval_cases i
  · exact ⟨2, 7, 263, by norm_num⟩
  · exact ⟨2, 3, 269, by norm_num⟩
  · exact ⟨2, 3, 271, by norm_num⟩
  · exact ⟨2, 5, 271, by norm_num⟩
  · exact ⟨2, 7, 271, by norm_num⟩
  · exact ⟨2, 3, 277, by norm_num⟩
  · exact ⟨2, 5, 277, by norm_num⟩
  · exact ⟨2, 3, 281, by norm_num⟩
  · exact ⟨2, 3, 283, by norm_num⟩
  · exact ⟨2, 5, 283, by norm_num⟩
  · exact ⟨2, 7, 283, by norm_num⟩
  · exact ⟨2, 11, 281, by norm_num⟩
  · exact ⟨2, 11, 283, by norm_num⟩
  · exact ⟨2, 3, 293, by norm_num⟩
  · exact ⟨2, 5, 293, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases151 (i : ℕ) (lo : 151 ≤ i) (hi : i ≤ 165) : Row i := by
  interval_cases i
  · exact ⟨2, 7, 293, by norm_num⟩
  · exact ⟨2, 19, 283, by norm_num⟩
  · exact ⟨2, 11, 293, by norm_num⟩
  · exact ⟨2, 13, 293, by norm_num⟩
  · exact ⟨2, 31, 277, by norm_num⟩
  · exact ⟨2, 3, 307, by norm_num⟩
  · exact ⟨2, 5, 307, by norm_num⟩
  · exact ⟨2, 3, 311, by norm_num⟩
  · exact ⟨2, 3, 313, by norm_num⟩
  · exact ⟨2, 5, 313, by norm_num⟩
  · exact ⟨2, 3, 317, by norm_num⟩
  · exact ⟨2, 5, 317, by norm_num⟩
  · exact ⟨2, 7, 317, by norm_num⟩
  · exact ⟨2, 13, 313, by norm_num⟩
  · exact ⟨2, 11, 317, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases166 (i : ℕ) (lo : 166 ≤ i) (hi : i ≤ 180) : Row i := by
  interval_cases i
  · exact ⟨2, 13, 317, by norm_num⟩
  · exact ⟨2, 19, 313, by norm_num⟩
  · exact ⟨2, 3, 331, by norm_num⟩
  · exact ⟨2, 5, 331, by norm_num⟩
  · exact ⟨2, 7, 331, by norm_num⟩
  · exact ⟨2, 3, 337, by norm_num⟩
  · exact ⟨2, 5, 337, by norm_num⟩
  · exact ⟨2, 7, 337, by norm_num⟩
  · exact ⟨2, 29, 317, by norm_num⟩
  · exact ⟨2, 11, 337, by norm_num⟩
  · exact ⟨2, 3, 347, by norm_num⟩
  · exact ⟨2, 3, 349, by norm_num⟩
  · exact ⟨2, 5, 349, by norm_num⟩
  · exact ⟨2, 3, 353, by norm_num⟩
  · exact ⟨2, 5, 353, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases181 (i : ℕ) (lo : 181 ≤ i) (hi : i ≤ 195) : Row i := by
  interval_cases i
  · exact ⟨2, 7, 353, by norm_num⟩
  · exact ⟨2, 3, 359, by norm_num⟩
  · exact ⟨2, 5, 359, by norm_num⟩
  · exact ⟨2, 7, 359, by norm_num⟩
  · exact ⟨2, 19, 349, by norm_num⟩
  · exact ⟨2, 3, 367, by norm_num⟩
  · exact ⟨2, 5, 367, by norm_num⟩
  · exact ⟨2, 7, 367, by norm_num⟩
  · exact ⟨2, 3, 373, by norm_num⟩
  · exact ⟨2, 5, 373, by norm_num⟩
  · exact ⟨2, 7, 373, by norm_num⟩
  · exact ⟨2, 3, 379, by norm_num⟩
  · exact ⟨2, 5, 379, by norm_num⟩
  · exact ⟨2, 3, 383, by norm_num⟩
  · exact ⟨2, 5, 383, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases196 (i : ℕ) (lo : 196 ≤ i) (hi : i ≤ 210) : Row i := by
  interval_cases i
  · exact ⟨2, 7, 383, by norm_num⟩
  · exact ⟨2, 3, 389, by norm_num⟩
  · exact ⟨2, 5, 389, by norm_num⟩
  · exact ⟨2, 7, 389, by norm_num⟩
  · exact ⟨2, 19, 379, by norm_num⟩
  · exact ⟨2, 3, 397, by norm_num⟩
  · exact ⟨2, 5, 397, by norm_num⟩
  · exact ⟨2, 3, 401, by norm_num⟩
  · exact ⟨2, 5, 401, by norm_num⟩
  · exact ⟨2, 7, 401, by norm_num⟩
  · exact ⟨2, 13, 397, by norm_num⟩
  · exact ⟨2, 3, 409, by norm_num⟩
  · exact ⟨2, 5, 409, by norm_num⟩
  · exact ⟨2, 7, 409, by norm_num⟩
  · exact ⟨2, 17, 401, by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 61 ≤ i) (hi : i ≤ 210) : Row i := by
  by_cases hb61 : i ≤ 75
  · exact cases61 i (by omega) hb61
  by_cases hb76 : i ≤ 90
  · exact cases76 i (by omega) hb76
  by_cases hb91 : i ≤ 105
  · exact cases91 i (by omega) hb91
  by_cases hb106 : i ≤ 120
  · exact cases106 i (by omega) hb106
  by_cases hb121 : i ≤ 135
  · exact cases121 i (by omega) hb121
  by_cases hb136 : i ≤ 150
  · exact cases136 i (by omega) hb136
  by_cases hb151 : i ≤ 165
  · exact cases151 i (by omega) hb151
  by_cases hb166 : i ≤ 180
  · exact cases166 i (by omega) hb166
  by_cases hb181 : i ≤ 195
  · exact cases181 i (by omega) hb181
  exact cases196 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a059965_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hm hlo hhi
  have h := allCases (n / 2) (by omega) (by omega)
  unfold Row at h
  rw [show 2 * (n / 2) = n by omega] at h
  exact h
