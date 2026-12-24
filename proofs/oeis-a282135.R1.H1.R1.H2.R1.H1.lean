import OMAReductions.R_oeis_a282135_R1_H1_R1_H2_R1

-- Fix the first summand to be 7 and split the even remainder.
private abbrev Row (i : ℕ) : Prop :=
  let n := 2 * i + 1
  ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p+q+r=n

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases78 (i : ℕ) (lo : 78 ≤ i) (hi : i ≤ 92) : Row i := by
  interval_cases i
  · exact ⟨7, 11, 139, by norm_num⟩
  · exact ⟨7, 3, 149, by norm_num⟩
  · exact ⟨7, 3, 151, by norm_num⟩
  · exact ⟨7, 5, 151, by norm_num⟩
  · exact ⟨7, 7, 151, by norm_num⟩
  · exact ⟨7, 3, 157, by norm_num⟩
  · exact ⟨7, 5, 157, by norm_num⟩
  · exact ⟨7, 7, 157, by norm_num⟩
  · exact ⟨7, 3, 163, by norm_num⟩
  · exact ⟨7, 5, 163, by norm_num⟩
  · exact ⟨7, 3, 167, by norm_num⟩
  · exact ⟨7, 5, 167, by norm_num⟩
  · exact ⟨7, 7, 167, by norm_num⟩
  · exact ⟨7, 3, 173, by norm_num⟩
  · exact ⟨7, 5, 173, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases93 (i : ℕ) (lo : 93 ≤ i) (hi : i ≤ 107) : Row i := by
  interval_cases i
  · exact ⟨7, 7, 173, by norm_num⟩
  · exact ⟨7, 3, 179, by norm_num⟩
  · exact ⟨7, 3, 181, by norm_num⟩
  · exact ⟨7, 5, 181, by norm_num⟩
  · exact ⟨7, 7, 181, by norm_num⟩
  · exact ⟨7, 11, 179, by norm_num⟩
  · exact ⟨7, 11, 181, by norm_num⟩
  · exact ⟨7, 3, 191, by norm_num⟩
  · exact ⟨7, 3, 193, by norm_num⟩
  · exact ⟨7, 5, 193, by norm_num⟩
  · exact ⟨7, 3, 197, by norm_num⟩
  · exact ⟨7, 3, 199, by norm_num⟩
  · exact ⟨7, 5, 199, by norm_num⟩
  · exact ⟨7, 7, 199, by norm_num⟩
  · exact ⟨7, 11, 197, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases108 (i : ℕ) (lo : 108 ≤ i) (hi : i ≤ 122) : Row i := by
  interval_cases i
  · exact ⟨7, 11, 199, by norm_num⟩
  · exact ⟨7, 13, 199, by norm_num⟩
  · exact ⟨7, 3, 211, by norm_num⟩
  · exact ⟨7, 5, 211, by norm_num⟩
  · exact ⟨7, 7, 211, by norm_num⟩
  · exact ⟨7, 23, 197, by norm_num⟩
  · exact ⟨7, 11, 211, by norm_num⟩
  · exact ⟨7, 13, 211, by norm_num⟩
  · exact ⟨7, 3, 223, by norm_num⟩
  · exact ⟨7, 5, 223, by norm_num⟩
  · exact ⟨7, 3, 227, by norm_num⟩
  · exact ⟨7, 3, 229, by norm_num⟩
  · exact ⟨7, 5, 229, by norm_num⟩
  · exact ⟨7, 3, 233, by norm_num⟩
  · exact ⟨7, 5, 233, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases123 (i : ℕ) (lo : 123 ≤ i) (hi : i ≤ 137) : Row i := by
  interval_cases i
  · exact ⟨7, 7, 233, by norm_num⟩
  · exact ⟨7, 3, 239, by norm_num⟩
  · exact ⟨7, 3, 241, by norm_num⟩
  · exact ⟨7, 5, 241, by norm_num⟩
  · exact ⟨7, 7, 241, by norm_num⟩
  · exact ⟨7, 11, 239, by norm_num⟩
  · exact ⟨7, 11, 241, by norm_num⟩
  · exact ⟨7, 3, 251, by norm_num⟩
  · exact ⟨7, 5, 251, by norm_num⟩
  · exact ⟨7, 7, 251, by norm_num⟩
  · exact ⟨7, 3, 257, by norm_num⟩
  · exact ⟨7, 5, 257, by norm_num⟩
  · exact ⟨7, 7, 257, by norm_num⟩
  · exact ⟨7, 3, 263, by norm_num⟩
  · exact ⟨7, 5, 263, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases138 (i : ℕ) (lo : 138 ≤ i) (hi : i ≤ 152) : Row i := by
  interval_cases i
  · exact ⟨7, 7, 263, by norm_num⟩
  · exact ⟨7, 3, 269, by norm_num⟩
  · exact ⟨7, 3, 271, by norm_num⟩
  · exact ⟨7, 5, 271, by norm_num⟩
  · exact ⟨7, 7, 271, by norm_num⟩
  · exact ⟨7, 3, 277, by norm_num⟩
  · exact ⟨7, 5, 277, by norm_num⟩
  · exact ⟨7, 3, 281, by norm_num⟩
  · exact ⟨7, 3, 283, by norm_num⟩
  · exact ⟨7, 5, 283, by norm_num⟩
  · exact ⟨7, 7, 283, by norm_num⟩
  · exact ⟨7, 11, 281, by norm_num⟩
  · exact ⟨7, 11, 283, by norm_num⟩
  · exact ⟨7, 3, 293, by norm_num⟩
  · exact ⟨7, 5, 293, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases153 (i : ℕ) (lo : 153 ≤ i) (hi : i ≤ 167) : Row i := by
  interval_cases i
  · exact ⟨7, 7, 293, by norm_num⟩
  · exact ⟨7, 19, 283, by norm_num⟩
  · exact ⟨7, 11, 293, by norm_num⟩
  · exact ⟨7, 13, 293, by norm_num⟩
  · exact ⟨7, 31, 277, by norm_num⟩
  · exact ⟨7, 3, 307, by norm_num⟩
  · exact ⟨7, 5, 307, by norm_num⟩
  · exact ⟨7, 3, 311, by norm_num⟩
  · exact ⟨7, 3, 313, by norm_num⟩
  · exact ⟨7, 5, 313, by norm_num⟩
  · exact ⟨7, 3, 317, by norm_num⟩
  · exact ⟨7, 5, 317, by norm_num⟩
  · exact ⟨7, 7, 317, by norm_num⟩
  · exact ⟨7, 13, 313, by norm_num⟩
  · exact ⟨7, 11, 317, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases168 (i : ℕ) (lo : 168 ≤ i) (hi : i ≤ 182) : Row i := by
  interval_cases i
  · exact ⟨7, 13, 317, by norm_num⟩
  · exact ⟨7, 19, 313, by norm_num⟩
  · exact ⟨7, 3, 331, by norm_num⟩
  · exact ⟨7, 5, 331, by norm_num⟩
  · exact ⟨7, 7, 331, by norm_num⟩
  · exact ⟨7, 3, 337, by norm_num⟩
  · exact ⟨7, 5, 337, by norm_num⟩
  · exact ⟨7, 7, 337, by norm_num⟩
  · exact ⟨7, 29, 317, by norm_num⟩
  · exact ⟨7, 11, 337, by norm_num⟩
  · exact ⟨7, 3, 347, by norm_num⟩
  · exact ⟨7, 3, 349, by norm_num⟩
  · exact ⟨7, 5, 349, by norm_num⟩
  · exact ⟨7, 3, 353, by norm_num⟩
  · exact ⟨7, 5, 353, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases183 (i : ℕ) (lo : 183 ≤ i) (hi : i ≤ 197) : Row i := by
  interval_cases i
  · exact ⟨7, 7, 353, by norm_num⟩
  · exact ⟨7, 3, 359, by norm_num⟩
  · exact ⟨7, 5, 359, by norm_num⟩
  · exact ⟨7, 7, 359, by norm_num⟩
  · exact ⟨7, 19, 349, by norm_num⟩
  · exact ⟨7, 3, 367, by norm_num⟩
  · exact ⟨7, 5, 367, by norm_num⟩
  · exact ⟨7, 7, 367, by norm_num⟩
  · exact ⟨7, 3, 373, by norm_num⟩
  · exact ⟨7, 5, 373, by norm_num⟩
  · exact ⟨7, 7, 373, by norm_num⟩
  · exact ⟨7, 3, 379, by norm_num⟩
  · exact ⟨7, 5, 379, by norm_num⟩
  · exact ⟨7, 3, 383, by norm_num⟩
  · exact ⟨7, 5, 383, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases198 (i : ℕ) (lo : 198 ≤ i) (hi : i ≤ 212) : Row i := by
  interval_cases i
  · exact ⟨7, 7, 383, by norm_num⟩
  · exact ⟨7, 3, 389, by norm_num⟩
  · exact ⟨7, 5, 389, by norm_num⟩
  · exact ⟨7, 7, 389, by norm_num⟩
  · exact ⟨7, 19, 379, by norm_num⟩
  · exact ⟨7, 3, 397, by norm_num⟩
  · exact ⟨7, 5, 397, by norm_num⟩
  · exact ⟨7, 3, 401, by norm_num⟩
  · exact ⟨7, 5, 401, by norm_num⟩
  · exact ⟨7, 7, 401, by norm_num⟩
  · exact ⟨7, 13, 397, by norm_num⟩
  · exact ⟨7, 3, 409, by norm_num⟩
  · exact ⟨7, 5, 409, by norm_num⟩
  · exact ⟨7, 7, 409, by norm_num⟩
  · exact ⟨7, 17, 401, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases213 (i : ℕ) (lo : 213 ≤ i) (hi : i ≤ 227) : Row i := by
  interval_cases i
  · exact ⟨7, 11, 409, by norm_num⟩
  · exact ⟨7, 3, 419, by norm_num⟩
  · exact ⟨7, 3, 421, by norm_num⟩
  · exact ⟨7, 5, 421, by norm_num⟩
  · exact ⟨7, 7, 421, by norm_num⟩
  · exact ⟨7, 11, 419, by norm_num⟩
  · exact ⟨7, 11, 421, by norm_num⟩
  · exact ⟨7, 3, 431, by norm_num⟩
  · exact ⟨7, 3, 433, by norm_num⟩
  · exact ⟨7, 5, 433, by norm_num⟩
  · exact ⟨7, 7, 433, by norm_num⟩
  · exact ⟨7, 3, 439, by norm_num⟩
  · exact ⟨7, 5, 439, by norm_num⟩
  · exact ⟨7, 3, 443, by norm_num⟩
  · exact ⟨7, 5, 443, by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 78 ≤ i) (hi : i ≤ 227) : Row i := by
  by_cases hb78 : i ≤ 92
  · exact cases78 i (by omega) hb78
  by_cases hb93 : i ≤ 107
  · exact cases93 i (by omega) hb93
  by_cases hb108 : i ≤ 122
  · exact cases108 i (by omega) hb108
  by_cases hb123 : i ≤ 137
  · exact cases123 i (by omega) hb123
  by_cases hb138 : i ≤ 152
  · exact cases138 i (by omega) hb138
  by_cases hb153 : i ≤ 167
  · exact cases153 i (by omega) hb153
  by_cases hb168 : i ≤ 182
  · exact cases168 i (by omega) hb168
  by_cases hb183 : i ≤ 197
  · exact cases183 i (by omega) hb183
  by_cases hb198 : i ≤ 212
  · exact cases198 i (by omega) hb198
  exact cases213 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a282135_R1_H1_R1_H2_R1.H1 := by
  intro n hlo hhi ho
  obtain ⟨j,hj⟩ := ho
  have he : n = 2 * (n / 2) + 1 := by omega
  have h := allCases (n / 2) (by omega) (by omega)
  unfold Row at h
  rw [← he] at h
  exact h
