import OMAReductions.R_oeis_a053728_R1_H1_R1_H2_R1

-- Choose complementary odd primes for the even input.
private abbrev Row (i : ℕ) : Prop :=
  let n := 2 * i
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=n

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases79 (i : ℕ) (lo : 79 ≤ i) (hi : i ≤ 93) : Row i := by
  interval_cases i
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
  · exact ⟨3, 181, by norm_num⟩
  · exact ⟨5, 181, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases94 (i : ℕ) (lo : 94 ≤ i) (hi : i ≤ 108) : Row i := by
  interval_cases i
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
  · exact ⟨3, 211, by norm_num⟩
  · exact ⟨5, 211, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases109 (i : ℕ) (lo : 109 ≤ i) (hi : i ≤ 123) : Row i := by
  interval_cases i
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
  · exact ⟨3, 241, by norm_num⟩
  · exact ⟨5, 241, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases124 (i : ℕ) (lo : 124 ≤ i) (hi : i ≤ 138) : Row i := by
  interval_cases i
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
  · exact ⟨3, 271, by norm_num⟩
  · exact ⟨5, 271, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases139 (i : ℕ) (lo : 139 ≤ i) (hi : i ≤ 153) : Row i := by
  interval_cases i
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
  · exact ⟨11, 293, by norm_num⟩
  · exact ⟨13, 293, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases154 (i : ℕ) (lo : 154 ≤ i) (hi : i ≤ 168) : Row i := by
  interval_cases i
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
  · exact ⟨3, 331, by norm_num⟩
  · exact ⟨5, 331, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases169 (i : ℕ) (lo : 169 ≤ i) (hi : i ≤ 183) : Row i := by
  interval_cases i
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
  · exact ⟨5, 359, by norm_num⟩
  · exact ⟨7, 359, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases184 (i : ℕ) (lo : 184 ≤ i) (hi : i ≤ 198) : Row i := by
  interval_cases i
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
  · exact ⟨5, 389, by norm_num⟩
  · exact ⟨7, 389, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases199 (i : ℕ) (lo : 199 ≤ i) (hi : i ≤ 213) : Row i := by
  interval_cases i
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
  · exact ⟨3, 421, by norm_num⟩
  · exact ⟨5, 421, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases214 (i : ℕ) (lo : 214 ≤ i) (hi : i ≤ 228) : Row i := by
  interval_cases i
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
  · exact ⟨5, 449, by norm_num⟩
  · exact ⟨7, 449, by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 79 ≤ i) (hi : i ≤ 228) : Row i := by
  by_cases hb79 : i ≤ 93
  · exact cases79 i (by omega) hb79
  by_cases hb94 : i ≤ 108
  · exact cases94 i (by omega) hb94
  by_cases hb109 : i ≤ 123
  · exact cases109 i (by omega) hb109
  by_cases hb124 : i ≤ 138
  · exact cases124 i (by omega) hb124
  by_cases hb139 : i ≤ 153
  · exact cases139 i (by omega) hb139
  by_cases hb154 : i ≤ 168
  · exact cases154 i (by omega) hb154
  by_cases hb169 : i ≤ 183
  · exact cases169 i (by omega) hb169
  by_cases hb184 : i ≤ 198
  · exact cases184 i (by omega) hb184
  by_cases hb199 : i ≤ 213
  · exact cases199 i (by omega) hb199
  exact cases214 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a053728_R1_H1_R1_H2_R1.H1 := by
  intro n hlo hhi he
  obtain ⟨j,hj⟩ := he
  have he : n = 2 * (n / 2) := by omega
  have h := allCases (n / 2) (by omega) (by omega)
  unfold Row at h
  rw [← he] at h
  exact h
