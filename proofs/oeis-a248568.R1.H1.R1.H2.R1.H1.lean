import OMAReductions.R_oeis_a248568_R1_H1_R1_H2_R1

-- For each odd n split the next even integer into two primes.
private abbrev Row (i : ℕ) : Prop :=
  let n := 2 * i + 1
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=n+1

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases76 (i : ℕ) (lo : 76 ≤ i) (hi : i ≤ 90) : Row i := by
  interval_cases i
  · exact ⟨3, 151, by norm_num⟩
  · exact ⟨5, 151, by norm_num⟩
  · exact ⟨7, 151, by norm_num⟩
  · exact ⟨3, 157, by norm_num⟩
  · exact ⟨5, 157, by norm_num⟩
  · exact ⟨7, 157, by norm_num⟩
  · exact ⟨3, 163, by norm_num⟩
  · exact ⟨5, 163, by norm_num⟩
  · exact ⟨3, 167, by norm_num⟩
  · exact ⟨5, 167, by norm_num⟩
  · exact ⟨7, 167, by norm_num⟩
  · exact ⟨3, 173, by norm_num⟩
  · exact ⟨5, 173, by norm_num⟩
  · exact ⟨7, 173, by norm_num⟩
  · exact ⟨3, 179, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases91 (i : ℕ) (lo : 91 ≤ i) (hi : i ≤ 105) : Row i := by
  interval_cases i
  · exact ⟨3, 181, by norm_num⟩
  · exact ⟨5, 181, by norm_num⟩
  · exact ⟨7, 181, by norm_num⟩
  · exact ⟨11, 179, by norm_num⟩
  · exact ⟨11, 181, by norm_num⟩
  · exact ⟨3, 191, by norm_num⟩
  · exact ⟨3, 193, by norm_num⟩
  · exact ⟨5, 193, by norm_num⟩
  · exact ⟨3, 197, by norm_num⟩
  · exact ⟨3, 199, by norm_num⟩
  · exact ⟨5, 199, by norm_num⟩
  · exact ⟨7, 199, by norm_num⟩
  · exact ⟨11, 197, by norm_num⟩
  · exact ⟨11, 199, by norm_num⟩
  · exact ⟨13, 199, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases106 (i : ℕ) (lo : 106 ≤ i) (hi : i ≤ 120) : Row i := by
  interval_cases i
  · exact ⟨3, 211, by norm_num⟩
  · exact ⟨5, 211, by norm_num⟩
  · exact ⟨7, 211, by norm_num⟩
  · exact ⟨23, 197, by norm_num⟩
  · exact ⟨11, 211, by norm_num⟩
  · exact ⟨13, 211, by norm_num⟩
  · exact ⟨3, 223, by norm_num⟩
  · exact ⟨5, 223, by norm_num⟩
  · exact ⟨3, 227, by norm_num⟩
  · exact ⟨3, 229, by norm_num⟩
  · exact ⟨5, 229, by norm_num⟩
  · exact ⟨3, 233, by norm_num⟩
  · exact ⟨5, 233, by norm_num⟩
  · exact ⟨7, 233, by norm_num⟩
  · exact ⟨3, 239, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases121 (i : ℕ) (lo : 121 ≤ i) (hi : i ≤ 135) : Row i := by
  interval_cases i
  · exact ⟨3, 241, by norm_num⟩
  · exact ⟨5, 241, by norm_num⟩
  · exact ⟨7, 241, by norm_num⟩
  · exact ⟨11, 239, by norm_num⟩
  · exact ⟨11, 241, by norm_num⟩
  · exact ⟨3, 251, by norm_num⟩
  · exact ⟨5, 251, by norm_num⟩
  · exact ⟨7, 251, by norm_num⟩
  · exact ⟨3, 257, by norm_num⟩
  · exact ⟨5, 257, by norm_num⟩
  · exact ⟨7, 257, by norm_num⟩
  · exact ⟨3, 263, by norm_num⟩
  · exact ⟨5, 263, by norm_num⟩
  · exact ⟨7, 263, by norm_num⟩
  · exact ⟨3, 269, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases136 (i : ℕ) (lo : 136 ≤ i) (hi : i ≤ 150) : Row i := by
  interval_cases i
  · exact ⟨3, 271, by norm_num⟩
  · exact ⟨5, 271, by norm_num⟩
  · exact ⟨7, 271, by norm_num⟩
  · exact ⟨3, 277, by norm_num⟩
  · exact ⟨5, 277, by norm_num⟩
  · exact ⟨3, 281, by norm_num⟩
  · exact ⟨3, 283, by norm_num⟩
  · exact ⟨5, 283, by norm_num⟩
  · exact ⟨7, 283, by norm_num⟩
  · exact ⟨11, 281, by norm_num⟩
  · exact ⟨11, 283, by norm_num⟩
  · exact ⟨3, 293, by norm_num⟩
  · exact ⟨5, 293, by norm_num⟩
  · exact ⟨7, 293, by norm_num⟩
  · exact ⟨19, 283, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases151 (i : ℕ) (lo : 151 ≤ i) (hi : i ≤ 165) : Row i := by
  interval_cases i
  · exact ⟨11, 293, by norm_num⟩
  · exact ⟨13, 293, by norm_num⟩
  · exact ⟨31, 277, by norm_num⟩
  · exact ⟨3, 307, by norm_num⟩
  · exact ⟨5, 307, by norm_num⟩
  · exact ⟨3, 311, by norm_num⟩
  · exact ⟨3, 313, by norm_num⟩
  · exact ⟨5, 313, by norm_num⟩
  · exact ⟨3, 317, by norm_num⟩
  · exact ⟨5, 317, by norm_num⟩
  · exact ⟨7, 317, by norm_num⟩
  · exact ⟨13, 313, by norm_num⟩
  · exact ⟨11, 317, by norm_num⟩
  · exact ⟨13, 317, by norm_num⟩
  · exact ⟨19, 313, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases166 (i : ℕ) (lo : 166 ≤ i) (hi : i ≤ 180) : Row i := by
  interval_cases i
  · exact ⟨3, 331, by norm_num⟩
  · exact ⟨5, 331, by norm_num⟩
  · exact ⟨7, 331, by norm_num⟩
  · exact ⟨3, 337, by norm_num⟩
  · exact ⟨5, 337, by norm_num⟩
  · exact ⟨7, 337, by norm_num⟩
  · exact ⟨29, 317, by norm_num⟩
  · exact ⟨11, 337, by norm_num⟩
  · exact ⟨3, 347, by norm_num⟩
  · exact ⟨3, 349, by norm_num⟩
  · exact ⟨5, 349, by norm_num⟩
  · exact ⟨3, 353, by norm_num⟩
  · exact ⟨5, 353, by norm_num⟩
  · exact ⟨7, 353, by norm_num⟩
  · exact ⟨3, 359, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases181 (i : ℕ) (lo : 181 ≤ i) (hi : i ≤ 195) : Row i := by
  interval_cases i
  · exact ⟨5, 359, by norm_num⟩
  · exact ⟨7, 359, by norm_num⟩
  · exact ⟨19, 349, by norm_num⟩
  · exact ⟨3, 367, by norm_num⟩
  · exact ⟨5, 367, by norm_num⟩
  · exact ⟨7, 367, by norm_num⟩
  · exact ⟨3, 373, by norm_num⟩
  · exact ⟨5, 373, by norm_num⟩
  · exact ⟨7, 373, by norm_num⟩
  · exact ⟨3, 379, by norm_num⟩
  · exact ⟨5, 379, by norm_num⟩
  · exact ⟨3, 383, by norm_num⟩
  · exact ⟨5, 383, by norm_num⟩
  · exact ⟨7, 383, by norm_num⟩
  · exact ⟨3, 389, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases196 (i : ℕ) (lo : 196 ≤ i) (hi : i ≤ 210) : Row i := by
  interval_cases i
  · exact ⟨5, 389, by norm_num⟩
  · exact ⟨7, 389, by norm_num⟩
  · exact ⟨19, 379, by norm_num⟩
  · exact ⟨3, 397, by norm_num⟩
  · exact ⟨5, 397, by norm_num⟩
  · exact ⟨3, 401, by norm_num⟩
  · exact ⟨5, 401, by norm_num⟩
  · exact ⟨7, 401, by norm_num⟩
  · exact ⟨13, 397, by norm_num⟩
  · exact ⟨3, 409, by norm_num⟩
  · exact ⟨5, 409, by norm_num⟩
  · exact ⟨7, 409, by norm_num⟩
  · exact ⟨17, 401, by norm_num⟩
  · exact ⟨11, 409, by norm_num⟩
  · exact ⟨3, 419, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases211 (i : ℕ) (lo : 211 ≤ i) (hi : i ≤ 225) : Row i := by
  interval_cases i
  · exact ⟨3, 421, by norm_num⟩
  · exact ⟨5, 421, by norm_num⟩
  · exact ⟨7, 421, by norm_num⟩
  · exact ⟨11, 419, by norm_num⟩
  · exact ⟨11, 421, by norm_num⟩
  · exact ⟨3, 431, by norm_num⟩
  · exact ⟨3, 433, by norm_num⟩
  · exact ⟨5, 433, by norm_num⟩
  · exact ⟨7, 433, by norm_num⟩
  · exact ⟨3, 439, by norm_num⟩
  · exact ⟨5, 439, by norm_num⟩
  · exact ⟨3, 443, by norm_num⟩
  · exact ⟨5, 443, by norm_num⟩
  · exact ⟨7, 443, by norm_num⟩
  · exact ⟨3, 449, by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 76 ≤ i) (hi : i ≤ 225) : Row i := by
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
  by_cases hb196 : i ≤ 210
  · exact cases196 i (by omega) hb196
  exact cases211 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a248568_R1_H1_R1_H2_R1.H1 := by
  intro n hlo hhi ho _
  obtain ⟨j,hj⟩ := ho
  have he : n = 2 * (n / 2) + 1 := by omega
  have h := allCases (n / 2) (by omega) (by omega)
  unfold Row at h
  rw [← he] at h
  exact h
