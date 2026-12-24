import OMAReductions.R_oeis_a213187_R1_H1_R1_H2_R1

-- Find a prime above n with a prime reflection in n + 1.
private abbrev Row (i : ℕ) : Prop :=
  ∃ q : ℕ, i < q ∧ q.Prime ∧ (2*(i+1)-q).Prime ∧ (4 ∣ q+1 → q < 2*i-1)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases155 (i : ℕ) (lo : 155 ≤ i) (hi : i ≤ 169) : Row i := by
  interval_cases i
  · exact ⟨163, by norm_num⟩
  · exact ⟨157, by norm_num⟩
  · exact ⟨167, by norm_num⟩
  · exact ⟨167, by norm_num⟩
  · exact ⟨163, by norm_num⟩
  · exact ⟨173, by norm_num⟩
  · exact ⟨167, by norm_num⟩
  · exact ⟨163, by norm_num⟩
  · exact ⟨179, by norm_num⟩
  · exact ⟨167, by norm_num⟩
  · exact ⟨181, by norm_num⟩
  · exact ⟨167, by norm_num⟩
  · exact ⟨173, by norm_num⟩
  · exact ⟨181, by norm_num⟩
  · exact ⟨173, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases170 (i : ℕ) (lo : 170 ≤ i) (hi : i ≤ 184) : Row i := by
  interval_cases i
  · exact ⟨179, by norm_num⟩
  · exact ⟨181, by norm_num⟩
  · exact ⟨173, by norm_num⟩
  · exact ⟨181, by norm_num⟩
  · exact ⟨193, by norm_num⟩
  · exact ⟨179, by norm_num⟩
  · exact ⟨181, by norm_num⟩
  · exact ⟨193, by norm_num⟩
  · exact ⟨179, by norm_num⟩
  · exact ⟨181, by norm_num⟩
  · exact ⟨181, by norm_num⟩
  · exact ⟨191, by norm_num⟩
  · exact ⟨193, by norm_num⟩
  · exact ⟨211, by norm_num⟩
  · exact ⟨191, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases185 (i : ℕ) (lo : 185 ≤ i) (hi : i ≤ 199) : Row i := by
  interval_cases i
  · exact ⟨191, by norm_num⟩
  · exact ⟨193, by norm_num⟩
  · exact ⟨197, by norm_num⟩
  · exact ⟨197, by norm_num⟩
  · exact ⟨199, by norm_num⟩
  · exact ⟨191, by norm_num⟩
  · exact ⟨193, by norm_num⟩
  · exact ⟨193, by norm_num⟩
  · exact ⟨197, by norm_num⟩
  · exact ⟨197, by norm_num⟩
  · exact ⟨199, by norm_num⟩
  · exact ⟨197, by norm_num⟩
  · exact ⟨199, by norm_num⟩
  · exact ⟨199, by norm_num⟩
  · exact ⟨227, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases200 (i : ℕ) (lo : 200 ≤ i) (hi : i ≤ 214) : Row i := by
  interval_cases i
  · exact ⟨211, by norm_num⟩
  · exact ⟨211, by norm_num⟩
  · exact ⟨227, by norm_num⟩
  · exact ⟨211, by norm_num⟩
  · exact ⟨211, by norm_num⟩
  · exact ⟨233, by norm_num⟩
  · exact ⟨223, by norm_num⟩
  · exact ⟨223, by norm_num⟩
  · exact ⟨227, by norm_num⟩
  · exact ⟨223, by norm_num⟩
  · exact ⟨211, by norm_num⟩
  · exact ⟨227, by norm_num⟩
  · exact ⟨227, by norm_num⟩
  · exact ⟨229, by norm_num⟩
  · exact ⟨233, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases215 (i : ℕ) (lo : 215 ≤ i) (hi : i ≤ 229) : Row i := by
  interval_cases i
  · exact ⟨233, by norm_num⟩
  · exact ⟨223, by norm_num⟩
  · exact ⟨239, by norm_num⟩
  · exact ⟨227, by norm_num⟩
  · exact ⟨229, by norm_num⟩
  · exact ⟨251, by norm_num⟩
  · exact ⟨233, by norm_num⟩
  · exact ⟨223, by norm_num⟩
  · exact ⟨251, by norm_num⟩
  · exact ⟨227, by norm_num⟩
  · exact ⟨229, by norm_num⟩
  · exact ⟨227, by norm_num⟩
  · exact ⟨229, by norm_num⟩
  · exact ⟨229, by norm_num⟩
  · exact ⟨233, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases230 (i : ℕ) (lo : 230 ≤ i) (hi : i ≤ 244) : Row i := by
  interval_cases i
  · exact ⟨233, by norm_num⟩
  · exact ⟨241, by norm_num⟩
  · exact ⟨233, by norm_num⟩
  · exact ⟨239, by norm_num⟩
  · exact ⟨241, by norm_num⟩
  · exact ⟨239, by norm_num⟩
  · exact ⟨241, by norm_num⟩
  · exact ⟨277, by norm_num⟩
  · exact ⟨239, by norm_num⟩
  · exact ⟨241, by norm_num⟩
  · exact ⟨241, by norm_num⟩
  · exact ⟨251, by norm_num⟩
  · exact ⟨257, by norm_num⟩
  · exact ⟨277, by norm_num⟩
  · exact ⟨251, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases245 (i : ℕ) (lo : 245 ≤ i) (hi : i ≤ 259) : Row i := by
  interval_cases i
  · exact ⟨251, by norm_num⟩
  · exact ⟨271, by norm_num⟩
  · exact ⟨257, by norm_num⟩
  · exact ⟨257, by norm_num⟩
  · exact ⟨271, by norm_num⟩
  · exact ⟨251, by norm_num⟩
  · exact ⟨263, by norm_num⟩
  · exact ⟨277, by norm_num⟩
  · exact ⟨257, by norm_num⟩
  · exact ⟨269, by norm_num⟩
  · exact ⟨271, by norm_num⟩
  · exact ⟨257, by norm_num⟩
  · exact ⟨277, by norm_num⟩
  · exact ⟨277, by norm_num⟩
  · exact ⟨263, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases260 (i : ℕ) (lo : 260 ≤ i) (hi : i ≤ 274) : Row i := by
  interval_cases i
  · exact ⟨271, by norm_num⟩
  · exact ⟨283, by norm_num⟩
  · exact ⟨263, by norm_num⟩
  · exact ⟨271, by norm_num⟩
  · exact ⟨307, by norm_num⟩
  · exact ⟨269, by norm_num⟩
  · exact ⟨271, by norm_num⟩
  · exact ⟨307, by norm_num⟩
  · exact ⟨269, by norm_num⟩
  · exact ⟨271, by norm_num⟩
  · exact ⟨271, by norm_num⟩
  · exact ⟨281, by norm_num⟩
  · exact ⟨277, by norm_num⟩
  · exact ⟨277, by norm_num⟩
  · exact ⟨281, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases275 (i : ℕ) (lo : 275 ≤ i) (hi : i ≤ 289) : Row i := by
  interval_cases i
  · exact ⟨281, by norm_num⟩
  · exact ⟨277, by norm_num⟩
  · exact ⟨293, by norm_num⟩
  · exact ⟨281, by norm_num⟩
  · exact ⟨283, by norm_num⟩
  · exact ⟨281, by norm_num⟩
  · exact ⟨283, by norm_num⟩
  · exact ⟨283, by norm_num⟩
  · exact ⟨311, by norm_num⟩
  · exact ⟨293, by norm_num⟩
  · exact ⟨331, by norm_num⟩
  · exact ⟨293, by norm_num⟩
  · exact ⟨293, by norm_num⟩
  · exact ⟨307, by norm_num⟩
  · exact ⟨311, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases290 (i : ℕ) (lo : 290 ≤ i) (hi : i ≤ 304) : Row i := by
  interval_cases i
  · exact ⟨311, by norm_num⟩
  · exact ⟨307, by norm_num⟩
  · exact ⟨293, by norm_num⟩
  · exact ⟨307, by norm_num⟩
  · exact ⟨307, by norm_num⟩
  · exact ⟨311, by norm_num⟩
  · exact ⟨311, by norm_num⟩
  · exact ⟨313, by norm_num⟩
  · exact ⟨317, by norm_num⟩
  · exact ⟨307, by norm_num⟩
  · exact ⟨331, by norm_num⟩
  · exact ⟨311, by norm_num⟩
  · exact ⟨313, by norm_num⟩
  · exact ⟨331, by norm_num⟩
  · exact ⟨317, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases305 (i : ℕ) (lo : 305 ≤ i) (hi : i ≤ 319) : Row i := by
  interval_cases i
  · exact ⟨331, by norm_num⟩
  · exact ⟨307, by norm_num⟩
  · exact ⟨347, by norm_num⟩
  · exact ⟨311, by norm_num⟩
  · exact ⟨313, by norm_num⟩
  · exact ⟨311, by norm_num⟩
  · exact ⟨313, by norm_num⟩
  · exact ⟨313, by norm_num⟩
  · exact ⟨317, by norm_num⟩
  · exact ⟨317, by norm_num⟩
  · exact ⟨349, by norm_num⟩
  · exact ⟨317, by norm_num⟩
  · exact ⟨353, by norm_num⟩
  · exact ⟨331, by norm_num⟩
  · exact ⟨347, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases320 (i : ℕ) (lo : 320 ≤ i) (hi : i ≤ 334) : Row i := by
  interval_cases i
  · exact ⟨331, by norm_num⟩
  · exact ⟨331, by norm_num⟩
  · exact ⟨353, by norm_num⟩
  · exact ⟨331, by norm_num⟩
  · exact ⟨337, by norm_num⟩
  · exact ⟨359, by norm_num⟩
  · exact ⟨337, by norm_num⟩
  · exact ⟨349, by norm_num⟩
  · exact ⟨347, by norm_num⟩
  · exact ⟨347, by norm_num⟩
  · exact ⟨331, by norm_num⟩
  · exact ⟨347, by norm_num⟩
  · exact ⟨349, by norm_num⟩
  · exact ⟨337, by norm_num⟩
  · exact ⟨353, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases335 (i : ℕ) (lo : 335 ≤ i) (hi : i ≤ 349) : Row i := by
  interval_cases i
  · exact ⟨359, by norm_num⟩
  · exact ⟨337, by norm_num⟩
  · exact ⟨359, by norm_num⟩
  · exact ⟨347, by norm_num⟩
  · exact ⟨349, by norm_num⟩
  · exact ⟨389, by norm_num⟩
  · exact ⟨347, by norm_num⟩
  · exact ⟨349, by norm_num⟩
  · exact ⟨419, by norm_num⟩
  · exact ⟨353, by norm_num⟩
  · exact ⟨379, by norm_num⟩
  · exact ⟨347, by norm_num⟩
  · exact ⟨349, by norm_num⟩
  · exact ⟨349, by norm_num⟩
  · exact ⟨353, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases350 (i : ℕ) (lo : 350 ≤ i) (hi : i ≤ 364) : Row i := by
  interval_cases i
  · exact ⟨353, by norm_num⟩
  · exact ⟨367, by norm_num⟩
  · exact ⟨353, by norm_num⟩
  · exact ⟨359, by norm_num⟩
  · exact ⟨373, by norm_num⟩
  · exact ⟨359, by norm_num⟩
  · exact ⟨367, by norm_num⟩
  · exact ⟨367, by norm_num⟩
  · exact ⟨359, by norm_num⟩
  · exact ⟨367, by norm_num⟩
  · exact ⟨373, by norm_num⟩
  · exact ⟨431, by norm_num⟩
  · exact ⟨367, by norm_num⟩
  · exact ⟨379, by norm_num⟩
  · exact ⟨383, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases365 (i : ℕ) (lo : 365 ≤ i) (hi : i ≤ 379) : Row i := by
  interval_cases i
  · exact ⟨373, by norm_num⟩
  · exact ⟨367, by norm_num⟩
  · exact ⟨383, by norm_num⟩
  · exact ⟨379, by norm_num⟩
  · exact ⟨373, by norm_num⟩
  · exact ⟨383, by norm_num⟩
  · exact ⟨397, by norm_num⟩
  · exact ⟨373, by norm_num⟩
  · exact ⟨389, by norm_num⟩
  · exact ⟨383, by norm_num⟩
  · exact ⟨379, by norm_num⟩
  · exact ⟨401, by norm_num⟩
  · exact ⟨383, by norm_num⟩
  · exact ⟨379, by norm_num⟩
  · exact ⟨401, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases380 (i : ℕ) (lo : 380 ≤ i) (hi : i ≤ 394) : Row i := by
  interval_cases i
  · exact ⟨383, by norm_num⟩
  · exact ⟨397, by norm_num⟩
  · exact ⟨383, by norm_num⟩
  · exact ⟨389, by norm_num⟩
  · exact ⟨397, by norm_num⟩
  · exact ⟨389, by norm_num⟩
  · exact ⟨401, by norm_num⟩
  · exact ⟨397, by norm_num⟩
  · exact ⟨389, by norm_num⟩
  · exact ⟨397, by norm_num⟩
  · exact ⟨409, by norm_num⟩
  · exact ⟨401, by norm_num⟩
  · exact ⟨397, by norm_num⟩
  · exact ⟨409, by norm_num⟩
  · exact ⟨401, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases395 (i : ℕ) (lo : 395 ≤ i) (hi : i ≤ 409) : Row i := by
  interval_cases i
  · exact ⟨409, by norm_num⟩
  · exact ⟨397, by norm_num⟩
  · exact ⟨443, by norm_num⟩
  · exact ⟨401, by norm_num⟩
  · exact ⟨421, by norm_num⟩
  · exact ⟨401, by norm_num⟩
  · exact ⟨421, by norm_num⟩
  · exact ⟨409, by norm_num⟩
  · exact ⟨419, by norm_num⟩
  · exact ⟨409, by norm_num⟩
  · exact ⟨433, by norm_num⟩
  · exact ⟨431, by norm_num⟩
  · exact ⟨419, by norm_num⟩
  · exact ⟨409, by norm_num⟩
  · exact ⟨419, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases410 (i : ℕ) (lo : 410 ≤ i) (hi : i ≤ 424) : Row i := by
  interval_cases i
  · exact ⟨421, by norm_num⟩
  · exact ⟨457, by norm_num⟩
  · exact ⟨443, by norm_num⟩
  · exact ⟨419, by norm_num⟩
  · exact ⟨421, by norm_num⟩
  · exact ⟨431, by norm_num⟩
  · exact ⟨433, by norm_num⟩
  · exact ⟨439, by norm_num⟩
  · exact ⟨419, by norm_num⟩
  · exact ⟨421, by norm_num⟩
  · exact ⟨421, by norm_num⟩
  · exact ⟨443, by norm_num⟩
  · exact ⟨449, by norm_num⟩
  · exact ⟨439, by norm_num⟩
  · exact ⟨431, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases425 (i : ℕ) (lo : 425 ≤ i) (hi : i ≤ 439) : Row i := by
  interval_cases i
  · exact ⟨431, by norm_num⟩
  · exact ⟨433, by norm_num⟩
  · exact ⟨467, by norm_num⟩
  · exact ⟨439, by norm_num⟩
  · exact ⟨439, by norm_num⟩
  · exact ⟨431, by norm_num⟩
  · exact ⟨433, by norm_num⟩
  · exact ⟨433, by norm_num⟩
  · exact ⟨449, by norm_num⟩
  · exact ⟨439, by norm_num⟩
  · exact ⟨439, by norm_num⟩
  · exact ⟨443, by norm_num⟩
  · exact ⟨443, by norm_num⟩
  · exact ⟨439, by norm_num⟩
  · exact ⟨449, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases440 (i : ℕ) (lo : 440 ≤ i) (hi : i ≤ 454) : Row i := by
  interval_cases i
  · exact ⟨443, by norm_num⟩
  · exact ⟨463, by norm_num⟩
  · exact ⟨443, by norm_num⟩
  · exact ⟨449, by norm_num⟩
  · exact ⟨457, by norm_num⟩
  · exact ⟨449, by norm_num⟩
  · exact ⟨461, by norm_num⟩
  · exact ⟨457, by norm_num⟩
  · exact ⟨449, by norm_num⟩
  · exact ⟨457, by norm_num⟩
  · exact ⟨463, by norm_num⟩
  · exact ⟨461, by norm_num⟩
  · exact ⟨457, by norm_num⟩
  · exact ⟨487, by norm_num⟩
  · exact ⟨461, by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 155 ≤ i) (hi : i ≤ 454) : Row i := by
  by_cases hb155 : i ≤ 169
  · exact cases155 i (by omega) hb155
  by_cases hb170 : i ≤ 184
  · exact cases170 i (by omega) hb170
  by_cases hb185 : i ≤ 199
  · exact cases185 i (by omega) hb185
  by_cases hb200 : i ≤ 214
  · exact cases200 i (by omega) hb200
  by_cases hb215 : i ≤ 229
  · exact cases215 i (by omega) hb215
  by_cases hb230 : i ≤ 244
  · exact cases230 i (by omega) hb230
  by_cases hb245 : i ≤ 259
  · exact cases245 i (by omega) hb245
  by_cases hb260 : i ≤ 274
  · exact cases260 i (by omega) hb260
  by_cases hb275 : i ≤ 289
  · exact cases275 i (by omega) hb275
  by_cases hb290 : i ≤ 304
  · exact cases290 i (by omega) hb290
  by_cases hb305 : i ≤ 319
  · exact cases305 i (by omega) hb305
  by_cases hb320 : i ≤ 334
  · exact cases320 i (by omega) hb320
  by_cases hb335 : i ≤ 349
  · exact cases335 i (by omega) hb335
  by_cases hb350 : i ≤ 364
  · exact cases350 i (by omega) hb350
  by_cases hb365 : i ≤ 379
  · exact cases365 i (by omega) hb365
  by_cases hb380 : i ≤ 394
  · exact cases380 i (by omega) hb380
  by_cases hb395 : i ≤ 409
  · exact cases395 i (by omega) hb395
  by_cases hb410 : i ≤ 424
  · exact cases410 i (by omega) hb410
  by_cases hb425 : i ≤ 439
  · exact cases425 i (by omega) hb425
  exact cases440 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a213187_R1_H1_R1_H2_R1.H1 := by
  intro n hlo hhi
  exact allCases n (by omega) hhi
