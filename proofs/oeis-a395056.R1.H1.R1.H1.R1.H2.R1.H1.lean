import OMAReductions.R_oeis_a395056_R1_H1_R1_H1_R1_H2_R1

-- Choose complementary odd primes for the even input.
private abbrev Row (i : ℕ) : Prop :=
  let n := 2 * i
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=n

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases79 (i : ℕ) (lo : 79 ≤ i) (hi : i ≤ 93) : Row i := by
  interval_cases i
  · exact ⟨61, 97, by norm_num⟩
  · exact ⟨71, 89, by norm_num⟩
  · exact ⟨79, 83, by norm_num⟩
  · exact ⟨67, 97, by norm_num⟩
  · exact ⟨59, 107, by norm_num⟩
  · exact ⟨79, 89, by norm_num⟩
  · exact ⟨73, 97, by norm_num⟩
  · exact ⟨83, 89, by norm_num⟩
  · exact ⟨73, 101, by norm_num⟩
  · exact ⟨79, 97, by norm_num⟩
  · exact ⟨71, 107, by norm_num⟩
  · exact ⟨83, 97, by norm_num⟩
  · exact ⟨79, 103, by norm_num⟩
  · exact ⟨83, 101, by norm_num⟩
  · exact ⟨89, 97, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases94 (i : ℕ) (lo : 94 ≤ i) (hi : i ≤ 108) : Row i := by
  interval_cases i
  · exact ⟨79, 109, by norm_num⟩
  · exact ⟨89, 101, by norm_num⟩
  · exact ⟨89, 103, by norm_num⟩
  · exact ⟨67, 127, by norm_num⟩
  · exact ⟨89, 107, by norm_num⟩
  · exact ⟨97, 101, by norm_num⟩
  · exact ⟨97, 103, by norm_num⟩
  · exact ⟨89, 113, by norm_num⟩
  · exact ⟨101, 103, by norm_num⟩
  · exact ⟨97, 109, by norm_num⟩
  · exact ⟨101, 107, by norm_num⟩
  · exact ⟨103, 107, by norm_num⟩
  · exact ⟨103, 109, by norm_num⟩
  · exact ⟨101, 113, by norm_num⟩
  · exact ⟨107, 109, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases109 (i : ℕ) (lo : 109 ≤ i) (hi : i ≤ 123) : Row i := by
  interval_cases i
  · exact ⟨79, 139, by norm_num⟩
  · exact ⟨107, 113, by norm_num⟩
  · exact ⟨109, 113, by norm_num⟩
  · exact ⟨97, 127, by norm_num⟩
  · exact ⟨89, 137, by norm_num⟩
  · exact ⟨101, 127, by norm_num⟩
  · exact ⟨103, 127, by norm_num⟩
  · exact ⟨101, 131, by norm_num⟩
  · exact ⟨107, 127, by norm_num⟩
  · exact ⟨109, 127, by norm_num⟩
  · exact ⟨107, 131, by norm_num⟩
  · exact ⟨113, 127, by norm_num⟩
  · exact ⟨103, 139, by norm_num⟩
  · exact ⟨113, 131, by norm_num⟩
  · exact ⟨109, 137, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases124 (i : ℕ) (lo : 124 ≤ i) (hi : i ≤ 138) : Row i := by
  interval_cases i
  · exact ⟨109, 139, by norm_num⟩
  · exact ⟨113, 137, by norm_num⟩
  · exact ⟨113, 139, by norm_num⟩
  · exact ⟨103, 151, by norm_num⟩
  · exact ⟨107, 149, by norm_num⟩
  · exact ⟨127, 131, by norm_num⟩
  · exact ⟨109, 151, by norm_num⟩
  · exact ⟨113, 149, by norm_num⟩
  · exact ⟨127, 137, by norm_num⟩
  · exact ⟨127, 139, by norm_num⟩
  · exact ⟨131, 137, by norm_num⟩
  · exact ⟨131, 139, by norm_num⟩
  · exact ⟨109, 163, by norm_num⟩
  · exact ⟨107, 167, by norm_num⟩
  · exact ⟨137, 139, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases139 (i : ℕ) (lo : 139 ≤ i) (hi : i ≤ 153) : Row i := by
  interval_cases i
  · exact ⟨127, 151, by norm_num⟩
  · exact ⟨131, 149, by norm_num⟩
  · exact ⟨131, 151, by norm_num⟩
  · exact ⟨127, 157, by norm_num⟩
  · exact ⟨137, 149, by norm_num⟩
  · exact ⟨139, 149, by norm_num⟩
  · exact ⟨139, 151, by norm_num⟩
  · exact ⟨113, 179, by norm_num⟩
  · exact ⟨137, 157, by norm_num⟩
  · exact ⟨139, 157, by norm_num⟩
  · exact ⟨131, 167, by norm_num⟩
  · exact ⟨149, 151, by norm_num⟩
  · exact ⟨139, 163, by norm_num⟩
  · exact ⟨137, 167, by norm_num⟩
  · exact ⟨149, 157, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases154 (i : ℕ) (lo : 154 ≤ i) (hi : i ≤ 168) : Row i := by
  interval_cases i
  · exact ⟨151, 157, by norm_num⟩
  · exact ⟨137, 173, by norm_num⟩
  · exact ⟨149, 163, by norm_num⟩
  · exact ⟨151, 163, by norm_num⟩
  · exact ⟨149, 167, by norm_num⟩
  · exact ⟨151, 167, by norm_num⟩
  · exact ⟨157, 163, by norm_num⟩
  · exact ⟨149, 173, by norm_num⟩
  · exact ⟨157, 167, by norm_num⟩
  · exact ⟨127, 199, by norm_num⟩
  · exact ⟨149, 179, by norm_num⟩
  · exact ⟨163, 167, by norm_num⟩
  · exact ⟨151, 181, by norm_num⟩
  · exact ⟨137, 197, by norm_num⟩
  · exact ⟨163, 173, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases169 (i : ℕ) (lo : 169 ≤ i) (hi : i ≤ 183) : Row i := by
  interval_cases i
  · exact ⟨157, 181, by norm_num⟩
  · exact ⟨167, 173, by norm_num⟩
  · exact ⟨163, 179, by norm_num⟩
  · exact ⟨163, 181, by norm_num⟩
  · exact ⟨167, 179, by norm_num⟩
  · exact ⟨167, 181, by norm_num⟩
  · exact ⟨157, 193, by norm_num⟩
  · exact ⟨173, 179, by norm_num⟩
  · exact ⟨173, 181, by norm_num⟩
  · exact ⟨163, 193, by norm_num⟩
  · exact ⟨167, 191, by norm_num⟩
  · exact ⟨179, 181, by norm_num⟩
  · exact ⟨163, 199, by norm_num⟩
  · exact ⟨173, 191, by norm_num⟩
  · exact ⟨173, 193, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases184 (i : ℕ) (lo : 184 ≤ i) (hi : i ≤ 198) : Row i := by
  interval_cases i
  · exact ⟨157, 211, by norm_num⟩
  · exact ⟨179, 191, by norm_num⟩
  · exact ⟨181, 191, by norm_num⟩
  · exact ⟨181, 193, by norm_num⟩
  · exact ⟨179, 197, by norm_num⟩
  · exact ⟨181, 197, by norm_num⟩
  · exact ⟨181, 199, by norm_num⟩
  · exact ⟨149, 233, by norm_num⟩
  · exact ⟨191, 193, by norm_num⟩
  · exact ⟨163, 223, by norm_num⟩
  · exact ⟨191, 197, by norm_num⟩
  · exact ⟨193, 197, by norm_num⟩
  · exact ⟨193, 199, by norm_num⟩
  · exact ⟨167, 227, by norm_num⟩
  · exact ⟨197, 199, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases199 (i : ℕ) (lo : 199 ≤ i) (hi : i ≤ 213) : Row i := by
  interval_cases i
  · exact ⟨157, 241, by norm_num⟩
  · exact ⟨173, 227, by norm_num⟩
  · exact ⟨191, 211, by norm_num⟩
  · exact ⟨193, 211, by norm_num⟩
  · exact ⟨179, 227, by norm_num⟩
  · exact ⟨197, 211, by norm_num⟩
  · exact ⟨199, 211, by norm_num⟩
  · exact ⟨179, 233, by norm_num⟩
  · exact ⟨191, 223, by norm_num⟩
  · exact ⟨193, 223, by norm_num⟩
  · exact ⟨191, 227, by norm_num⟩
  · exact ⟨197, 223, by norm_num⟩
  · exact ⟨199, 223, by norm_num⟩
  · exact ⟨197, 227, by norm_num⟩
  · exact ⟨199, 227, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases214 (i : ℕ) (lo : 214 ≤ i) (hi : i ≤ 228) : Row i := by
  interval_cases i
  · exact ⟨199, 229, by norm_num⟩
  · exact ⟨197, 233, by norm_num⟩
  · exact ⟨199, 233, by norm_num⟩
  · exact ⟨211, 223, by norm_num⟩
  · exact ⟨197, 239, by norm_num⟩
  · exact ⟨211, 227, by norm_num⟩
  · exact ⟨211, 229, by norm_num⟩
  · exact ⟨191, 251, by norm_num⟩
  · exact ⟨211, 233, by norm_num⟩
  · exact ⟨163, 283, by norm_num⟩
  · exact ⟨197, 251, by norm_num⟩
  · exact ⟨223, 227, by norm_num⟩
  · exact ⟨223, 229, by norm_num⟩
  · exact ⟨197, 257, by norm_num⟩
  · exact ⟨227, 229, by norm_num⟩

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

theorem OMA.solution : OMA.R_oeis_a395056_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro n hlo hhi he
  obtain ⟨j,hj⟩ := he
  have he : n = 2 * (n / 2) := by omega
  have h := allCases (n / 2) (by omega) (by omega)
  unfold Row at h
  rw [← he] at h
  exact h
