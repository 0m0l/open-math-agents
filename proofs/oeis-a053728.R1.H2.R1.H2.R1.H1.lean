import OMAReductions.R_oeis_a053728_R1_H2_R1_H2_R1

-- A positive distance produces distinct primes around the center.
private abbrev Row (i : ℕ) : Prop :=
  let n := 2 * i + 1
  ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r+s=2*n

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases77 (i : ℕ) (lo : 77 ≤ i) (hi : i ≤ 91) : Row i := by
  interval_cases i
  · exact ⟨137, 173, by norm_num⟩
  · exact ⟨151, 163, by norm_num⟩
  · exact ⟨151, 167, by norm_num⟩
  · exact ⟨149, 173, by norm_num⟩
  · exact ⟨127, 199, by norm_num⟩
  · exact ⟨163, 167, by norm_num⟩
  · exact ⟨137, 197, by norm_num⟩
  · exact ⟨157, 181, by norm_num⟩
  · exact ⟨163, 179, by norm_num⟩
  · exact ⟨167, 179, by norm_num⟩
  · exact ⟨157, 193, by norm_num⟩
  · exact ⟨173, 181, by norm_num⟩
  · exact ⟨167, 191, by norm_num⟩
  · exact ⟨163, 199, by norm_num⟩
  · exact ⟨173, 193, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases92 (i : ℕ) (lo : 92 ≤ i) (hi : i ≤ 106) : Row i := by
  interval_cases i
  · exact ⟨179, 191, by norm_num⟩
  · exact ⟨181, 193, by norm_num⟩
  · exact ⟨181, 197, by norm_num⟩
  · exact ⟨149, 233, by norm_num⟩
  · exact ⟨163, 223, by norm_num⟩
  · exact ⟨193, 197, by norm_num⟩
  · exact ⟨167, 227, by norm_num⟩
  · exact ⟨157, 241, by norm_num⟩
  · exact ⟨191, 211, by norm_num⟩
  · exact ⟨179, 227, by norm_num⟩
  · exact ⟨199, 211, by norm_num⟩
  · exact ⟨191, 223, by norm_num⟩
  · exact ⟨191, 227, by norm_num⟩
  · exact ⟨199, 223, by norm_num⟩
  · exact ⟨199, 227, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases107 (i : ℕ) (lo : 107 ≤ i) (hi : i ≤ 121) : Row i := by
  interval_cases i
  · exact ⟨197, 233, by norm_num⟩
  · exact ⟨211, 223, by norm_num⟩
  · exact ⟨211, 227, by norm_num⟩
  · exact ⟨191, 251, by norm_num⟩
  · exact ⟨163, 283, by norm_num⟩
  · exact ⟨223, 227, by norm_num⟩
  · exact ⟨197, 257, by norm_num⟩
  · exact ⟨181, 277, by norm_num⟩
  · exact ⟨229, 233, by norm_num⟩
  · exact ⟨227, 239, by norm_num⟩
  · exact ⟨229, 241, by norm_num⟩
  · exact ⟨233, 241, by norm_num⟩
  · exact ⟨227, 251, by norm_num⟩
  · exact ⟨211, 271, by norm_num⟩
  · exact ⟨229, 257, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases122 (i : ℕ) (lo : 122 ≤ i) (hi : i ≤ 136) : Row i := by
  interval_cases i
  · exact ⟨239, 251, by norm_num⟩
  · exact ⟨223, 271, by norm_num⟩
  · exact ⟨241, 257, by norm_num⟩
  · exact ⟨239, 263, by norm_num⟩
  · exact ⟨229, 277, by norm_num⟩
  · exact ⟨241, 269, by norm_num⟩
  · exact ⟨251, 263, by norm_num⟩
  · exact ⟨241, 277, by norm_num⟩
  · exact ⟨251, 271, by norm_num⟩
  · exact ⟨257, 269, by norm_num⟩
  · exact ⟨223, 307, by norm_num⟩
  · exact ⟨263, 271, by norm_num⟩
  · exact ⟨257, 281, by norm_num⟩
  · exact ⟨229, 313, by norm_num⟩
  · exact ⟨269, 277, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases137 (i : ℕ) (lo : 137 ≤ i) (hi : i ≤ 151) : Row i := by
  interval_cases i
  · exact ⟨269, 281, by norm_num⟩
  · exact ⟨271, 283, by norm_num⟩
  · exact ⟨277, 281, by norm_num⟩
  · exact ⟨269, 293, by norm_num⟩
  · exact ⟨229, 337, by norm_num⟩
  · exact ⟨277, 293, by norm_num⟩
  · exact ⟨281, 293, by norm_num⟩
  · exact ⟨271, 307, by norm_num⟩
  · exact ⟨271, 311, by norm_num⟩
  · exact ⟨269, 317, by norm_num⟩
  · exact ⟨283, 307, by norm_num⟩
  · exact ⟨283, 311, by norm_num⟩
  · exact ⟨281, 317, by norm_num⟩
  · exact ⟨271, 331, by norm_num⟩
  · exact ⟨293, 313, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases152 (i : ℕ) (lo : 152 ≤ i) (hi : i ≤ 166) : Row i := by
  interval_cases i
  · exact ⟨293, 317, by norm_num⟩
  · exact ⟨283, 331, by norm_num⟩
  · exact ⟨307, 311, by norm_num⟩
  · exact ⟨269, 353, by norm_num⟩
  · exact ⟨277, 349, by norm_num⟩
  · exact ⟨313, 317, by norm_num⟩
  · exact ⟨281, 353, by norm_num⟩
  · exact ⟨307, 331, by norm_num⟩
  · exact ⟨311, 331, by norm_num⟩
  · exact ⟨293, 353, by norm_num⟩
  · exact ⟨313, 337, by norm_num⟩
  · exact ⟨317, 337, by norm_num⟩
  · exact ⟨311, 347, by norm_num⟩
  · exact ⟨313, 349, by norm_num⟩
  · exact ⟨317, 349, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases167 (i : ℕ) (lo : 167 ≤ i) (hi : i ≤ 181) : Row i := by
  interval_cases i
  · exact ⟨317, 353, by norm_num⟩
  · exact ⟨307, 367, by norm_num⟩
  · exact ⟨331, 347, by norm_num⟩
  · exact ⟨293, 389, by norm_num⟩
  · exact ⟨337, 349, by norm_num⟩
  · exact ⟨337, 353, by norm_num⟩
  · exact ⟨311, 383, by norm_num⟩
  · exact ⟨331, 367, by norm_num⟩
  · exact ⟨349, 353, by norm_num⟩
  · exact ⟨347, 359, by norm_num⟩
  · exact ⟨337, 373, by norm_num⟩
  · exact ⟨347, 367, by norm_num⟩
  · exact ⟨317, 401, by norm_num⟩
  · exact ⟨349, 373, by norm_num⟩
  · exact ⟨359, 367, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases182 (i : ℕ) (lo : 182 ≤ i) (hi : i ≤ 196) : Row i := by
  interval_cases i
  · exact ⟨347, 383, by norm_num⟩
  · exact ⟨337, 397, by norm_num⟩
  · exact ⟨359, 379, by norm_num⟩
  · exact ⟨359, 383, by norm_num⟩
  · exact ⟨367, 379, by norm_num⟩
  · exact ⟨367, 383, by norm_num⟩
  · exact ⟨353, 401, by norm_num⟩
  · exact ⟨349, 409, by norm_num⟩
  · exact ⟨379, 383, by norm_num⟩
  · exact ⟨347, 419, by norm_num⟩
  · exact ⟨373, 397, by norm_num⟩
  · exact ⟨373, 401, by norm_num⟩
  · exact ⟨359, 419, by norm_num⟩
  · exact ⟨373, 409, by norm_num⟩
  · exact ⟨389, 397, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases197 (i : ℕ) (lo : 197 ≤ i) (hi : i ≤ 211) : Row i := by
  interval_cases i
  · exact ⟨389, 401, by norm_num⟩
  · exact ⟨373, 421, by norm_num⟩
  · exact ⟨397, 401, by norm_num⟩
  · exact ⟨383, 419, by norm_num⟩
  · exact ⟨397, 409, by norm_num⟩
  · exact ⟨401, 409, by norm_num⟩
  · exact ⟨383, 431, by norm_num⟩
  · exact ⟨397, 421, by norm_num⟩
  · exact ⟨401, 421, by norm_num⟩
  · exact ⟨383, 443, by norm_num⟩
  · exact ⟨409, 421, by norm_num⟩
  · exact ⟨401, 433, by norm_num⟩
  · exact ⟨389, 449, by norm_num⟩
  · exact ⟨409, 433, by norm_num⟩
  · exact ⟨397, 449, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases212 (i : ℕ) (lo : 212 ≤ i) (hi : i ≤ 226) : Row i := by
  interval_cases i
  · exact ⟨419, 431, by norm_num⟩
  · exact ⟨421, 433, by norm_num⟩
  · exact ⟨419, 439, by norm_num⟩
  · exact ⟨419, 443, by norm_num⟩
  · exact ⟨409, 457, by norm_num⟩
  · exact ⟨431, 439, by norm_num⟩
  · exact ⟨431, 443, by norm_num⟩
  · exact ⟨421, 457, by norm_num⟩
  · exact ⟨439, 443, by norm_num⟩
  · exact ⟨419, 467, by norm_num⟩
  · exact ⟨433, 457, by norm_num⟩
  · exact ⟨433, 461, by norm_num⟩
  · exact ⟨431, 467, by norm_num⟩
  · exact ⟨439, 463, by norm_num⟩
  · exact ⟨449, 457, by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 77 ≤ i) (hi : i ≤ 226) : Row i := by
  by_cases hb77 : i ≤ 91
  · exact cases77 i (by omega) hb77
  by_cases hb92 : i ≤ 106
  · exact cases92 i (by omega) hb92
  by_cases hb107 : i ≤ 121
  · exact cases107 i (by omega) hb107
  by_cases hb122 : i ≤ 136
  · exact cases122 i (by omega) hb122
  by_cases hb137 : i ≤ 151
  · exact cases137 i (by omega) hb137
  by_cases hb152 : i ≤ 166
  · exact cases152 i (by omega) hb152
  by_cases hb167 : i ≤ 181
  · exact cases167 i (by omega) hb167
  by_cases hb182 : i ≤ 196
  · exact cases182 i (by omega) hb182
  by_cases hb197 : i ≤ 211
  · exact cases197 i (by omega) hb197
  exact cases212 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a053728_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi hp
  obtain ⟨j,hj⟩ := hp.odd_of_ne_two (by omega)
  have he : n = 2 * (n / 2) + 1 := by omega
  have h := allCases (n / 2) (by omega) (by omega)
  unfold Row at h
  rw [← he] at h
  exact h
