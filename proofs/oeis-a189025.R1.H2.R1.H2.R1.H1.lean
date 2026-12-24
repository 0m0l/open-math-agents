import OMAReductions.R_oeis_a189025_R1_H2_R1_H2_R1

-- Pick a prime at or below n and check the square of the difference.
private abbrev Row (i : ℕ) : Prop :=
  let n := 2 * i + 1
  ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n-p)^2 < 4*n

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases76 (i : ℕ) (lo : 76 ≤ i) (hi : i ≤ 90) : Row i := by
  interval_cases i
  · exact ⟨151, by norm_num⟩
  · exact ⟨151, by norm_num⟩
  · exact ⟨157, by norm_num⟩
  · exact ⟨157, by norm_num⟩
  · exact ⟨157, by norm_num⟩
  · exact ⟨163, by norm_num⟩
  · exact ⟨163, by norm_num⟩
  · exact ⟨167, by norm_num⟩
  · exact ⟨167, by norm_num⟩
  · exact ⟨167, by norm_num⟩
  · exact ⟨173, by norm_num⟩
  · exact ⟨173, by norm_num⟩
  · exact ⟨173, by norm_num⟩
  · exact ⟨179, by norm_num⟩
  · exact ⟨181, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases91 (i : ℕ) (lo : 91 ≤ i) (hi : i ≤ 105) : Row i := by
  interval_cases i
  · exact ⟨181, by norm_num⟩
  · exact ⟨181, by norm_num⟩
  · exact ⟨181, by norm_num⟩
  · exact ⟨181, by norm_num⟩
  · exact ⟨191, by norm_num⟩
  · exact ⟨193, by norm_num⟩
  · exact ⟨193, by norm_num⟩
  · exact ⟨197, by norm_num⟩
  · exact ⟨199, by norm_num⟩
  · exact ⟨199, by norm_num⟩
  · exact ⟨199, by norm_num⟩
  · exact ⟨199, by norm_num⟩
  · exact ⟨199, by norm_num⟩
  · exact ⟨199, by norm_num⟩
  · exact ⟨211, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases106 (i : ℕ) (lo : 106 ≤ i) (hi : i ≤ 120) : Row i := by
  interval_cases i
  · exact ⟨211, by norm_num⟩
  · exact ⟨211, by norm_num⟩
  · exact ⟨211, by norm_num⟩
  · exact ⟨211, by norm_num⟩
  · exact ⟨211, by norm_num⟩
  · exact ⟨223, by norm_num⟩
  · exact ⟨223, by norm_num⟩
  · exact ⟨227, by norm_num⟩
  · exact ⟨229, by norm_num⟩
  · exact ⟨229, by norm_num⟩
  · exact ⟨233, by norm_num⟩
  · exact ⟨233, by norm_num⟩
  · exact ⟨233, by norm_num⟩
  · exact ⟨239, by norm_num⟩
  · exact ⟨241, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases121 (i : ℕ) (lo : 121 ≤ i) (hi : i ≤ 135) : Row i := by
  interval_cases i
  · exact ⟨241, by norm_num⟩
  · exact ⟨241, by norm_num⟩
  · exact ⟨241, by norm_num⟩
  · exact ⟨241, by norm_num⟩
  · exact ⟨251, by norm_num⟩
  · exact ⟨251, by norm_num⟩
  · exact ⟨251, by norm_num⟩
  · exact ⟨257, by norm_num⟩
  · exact ⟨257, by norm_num⟩
  · exact ⟨257, by norm_num⟩
  · exact ⟨263, by norm_num⟩
  · exact ⟨263, by norm_num⟩
  · exact ⟨263, by norm_num⟩
  · exact ⟨269, by norm_num⟩
  · exact ⟨271, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases136 (i : ℕ) (lo : 136 ≤ i) (hi : i ≤ 150) : Row i := by
  interval_cases i
  · exact ⟨271, by norm_num⟩
  · exact ⟨271, by norm_num⟩
  · exact ⟨277, by norm_num⟩
  · exact ⟨277, by norm_num⟩
  · exact ⟨281, by norm_num⟩
  · exact ⟨283, by norm_num⟩
  · exact ⟨283, by norm_num⟩
  · exact ⟨283, by norm_num⟩
  · exact ⟨283, by norm_num⟩
  · exact ⟨283, by norm_num⟩
  · exact ⟨293, by norm_num⟩
  · exact ⟨293, by norm_num⟩
  · exact ⟨293, by norm_num⟩
  · exact ⟨293, by norm_num⟩
  · exact ⟨293, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases151 (i : ℕ) (lo : 151 ≤ i) (hi : i ≤ 165) : Row i := by
  interval_cases i
  · exact ⟨293, by norm_num⟩
  · exact ⟨293, by norm_num⟩
  · exact ⟨307, by norm_num⟩
  · exact ⟨307, by norm_num⟩
  · exact ⟨311, by norm_num⟩
  · exact ⟨313, by norm_num⟩
  · exact ⟨313, by norm_num⟩
  · exact ⟨317, by norm_num⟩
  · exact ⟨317, by norm_num⟩
  · exact ⟨317, by norm_num⟩
  · exact ⟨317, by norm_num⟩
  · exact ⟨317, by norm_num⟩
  · exact ⟨317, by norm_num⟩
  · exact ⟨317, by norm_num⟩
  · exact ⟨331, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases166 (i : ℕ) (lo : 166 ≤ i) (hi : i ≤ 180) : Row i := by
  interval_cases i
  · exact ⟨331, by norm_num⟩
  · exact ⟨331, by norm_num⟩
  · exact ⟨337, by norm_num⟩
  · exact ⟨337, by norm_num⟩
  · exact ⟨337, by norm_num⟩
  · exact ⟨337, by norm_num⟩
  · exact ⟨337, by norm_num⟩
  · exact ⟨347, by norm_num⟩
  · exact ⟨349, by norm_num⟩
  · exact ⟨349, by norm_num⟩
  · exact ⟨353, by norm_num⟩
  · exact ⟨353, by norm_num⟩
  · exact ⟨353, by norm_num⟩
  · exact ⟨359, by norm_num⟩
  · exact ⟨359, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases181 (i : ℕ) (lo : 181 ≤ i) (hi : i ≤ 195) : Row i := by
  interval_cases i
  · exact ⟨359, by norm_num⟩
  · exact ⟨359, by norm_num⟩
  · exact ⟨367, by norm_num⟩
  · exact ⟨367, by norm_num⟩
  · exact ⟨367, by norm_num⟩
  · exact ⟨373, by norm_num⟩
  · exact ⟨373, by norm_num⟩
  · exact ⟨373, by norm_num⟩
  · exact ⟨379, by norm_num⟩
  · exact ⟨379, by norm_num⟩
  · exact ⟨383, by norm_num⟩
  · exact ⟨383, by norm_num⟩
  · exact ⟨383, by norm_num⟩
  · exact ⟨389, by norm_num⟩
  · exact ⟨389, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases196 (i : ℕ) (lo : 196 ≤ i) (hi : i ≤ 210) : Row i := by
  interval_cases i
  · exact ⟨389, by norm_num⟩
  · exact ⟨389, by norm_num⟩
  · exact ⟨397, by norm_num⟩
  · exact ⟨397, by norm_num⟩
  · exact ⟨401, by norm_num⟩
  · exact ⟨401, by norm_num⟩
  · exact ⟨401, by norm_num⟩
  · exact ⟨401, by norm_num⟩
  · exact ⟨409, by norm_num⟩
  · exact ⟨409, by norm_num⟩
  · exact ⟨409, by norm_num⟩
  · exact ⟨409, by norm_num⟩
  · exact ⟨409, by norm_num⟩
  · exact ⟨419, by norm_num⟩
  · exact ⟨421, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases211 (i : ℕ) (lo : 211 ≤ i) (hi : i ≤ 225) : Row i := by
  interval_cases i
  · exact ⟨421, by norm_num⟩
  · exact ⟨421, by norm_num⟩
  · exact ⟨421, by norm_num⟩
  · exact ⟨421, by norm_num⟩
  · exact ⟨431, by norm_num⟩
  · exact ⟨433, by norm_num⟩
  · exact ⟨433, by norm_num⟩
  · exact ⟨433, by norm_num⟩
  · exact ⟨439, by norm_num⟩
  · exact ⟨439, by norm_num⟩
  · exact ⟨443, by norm_num⟩
  · exact ⟨443, by norm_num⟩
  · exact ⟨443, by norm_num⟩
  · exact ⟨449, by norm_num⟩
  · exact ⟨449, by norm_num⟩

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

theorem OMA.solution : OMA.R_oeis_a189025_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi ho _
  obtain ⟨j,hj⟩ := ho
  have he : n = 2 * (n / 2) + 1 := by omega
  have h := allCases (n / 2) (by omega) (by omega)
  unfold Row at h
  rw [← he] at h
  exact h
