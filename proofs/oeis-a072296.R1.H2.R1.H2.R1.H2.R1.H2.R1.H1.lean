import OMAReductions.R_oeis_a072296_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Symmetric offsets in the class 5 modulo 6.
private abbrev Row (i : ℕ) : Prop :=
  ∃ d : ℕ, 0 < d ∧ d ≤ i ∧ (6*(i-d)+5).Prime ∧ (6*(i+d)+5).Prime

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases181 (i : ℕ) (lo : 181 ≤ i) (hi : i ≤ 195) : Row i := by
  interval_cases i
  · exact ⟨10, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨6, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨9, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨2, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases196 (i : ℕ) (lo : 196 ≤ i) (hi : i ≤ 210) : Row i := by
  interval_cases i
  · exact ⟨13, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨8, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨6, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases211 (i : ℕ) (lo : 211 ≤ i) (hi : i ≤ 225) : Row i := by
  interval_cases i
  · exact ⟨2, by norm_num⟩
  · exact ⟨14, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨20, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨6, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨10, by norm_num⟩
  · exact ⟨9, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases226 (i : ℕ) (lo : 226 ≤ i) (hi : i ≤ 240) : Row i := by
  interval_cases i
  · exact ⟨12, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨9, by norm_num⟩
  · exact ⟨10, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨16, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨9, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨1, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases241 (i : ℕ) (lo : 241 ≤ i) (hi : i ≤ 255) : Row i := by
  interval_cases i
  · exact ⟨7, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨4, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases256 (i : ℕ) (lo : 256 ≤ i) (hi : i ≤ 270) : Row i := by
  interval_cases i
  · exact ⟨3, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨8, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨2, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases271 (i : ℕ) (lo : 271 ≤ i) (hi : i ≤ 285) : Row i := by
  interval_cases i
  · exact ⟨13, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨8, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨8, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨6, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨8, by norm_num⟩
  · exact ⟨20, by norm_num⟩
  · exact ⟨15, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨1, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases286 (i : ℕ) (lo : 286 ≤ i) (hi : i ≤ 300) : Row i := by
  interval_cases i
  · exact ⟨2, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨19, by norm_num⟩
  · exact ⟨12, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨23, by norm_num⟩
  · exact ⟨15, by norm_num⟩
  · exact ⟨21, by norm_num⟩
  · exact ⟨17, by norm_num⟩
  · exact ⟨23, by norm_num⟩
  · exact ⟨28, by norm_num⟩
  · exact ⟨15, by norm_num⟩
  · exact ⟨14, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨3, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases301 (i : ℕ) (lo : 301 ≤ i) (hi : i ≤ 315) : Row i := by
  interval_cases i
  · exact ⟨13, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨15, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨20, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨10, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨1, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases316 (i : ℕ) (lo : 316 ≤ i) (hi : i ≤ 330) : Row i := by
  interval_cases i
  · exact ⟨2, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨6, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨6, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨8, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨6, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨8, by norm_num⟩
  · exact ⟨2, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases331 (i : ℕ) (lo : 331 ≤ i) (hi : i ≤ 345) : Row i := by
  interval_cases i
  · exact ⟨2, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨9, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨1, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases346 (i : ℕ) (lo : 346 ≤ i) (hi : i ≤ 360) : Row i := by
  interval_cases i
  · exact ⟨3, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨6, by norm_num⟩
  · exact ⟨14, by norm_num⟩
  · exact ⟨30, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨9, by norm_num⟩
  · exact ⟨8, by norm_num⟩
  · exact ⟨13, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases361 (i : ℕ) (lo : 361 ≤ i) (hi : i ≤ 375) : Row i := by
  interval_cases i
  · exact ⟨7, by norm_num⟩
  · exact ⟨6, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨8, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨12, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨10, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨18, by norm_num⟩
  · exact ⟨2, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases376 (i : ℕ) (lo : 376 ≤ i) (hi : i ≤ 390) : Row i := by
  interval_cases i
  · exact ⟨8, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨6, by norm_num⟩
  · exact ⟨12, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨9, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨1, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases391 (i : ℕ) (lo : 391 ≤ i) (hi : i ≤ 405) : Row i := by
  interval_cases i
  · exact ⟨7, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨9, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨2, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases406 (i : ℕ) (lo : 406 ≤ i) (hi : i ≤ 420) : Row i := by
  interval_cases i
  · exact ⟨3, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨10, by norm_num⟩
  · exact ⟨9, by norm_num⟩
  · exact ⟨10, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨6, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨14, by norm_num⟩
  · exact ⟨6, by norm_num⟩
  · exact ⟨10, by norm_num⟩
  · exact ⟨11, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases421 (i : ℕ) (lo : 421 ≤ i) (hi : i ≤ 435) : Row i := by
  interval_cases i
  · exact ⟨15, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨12, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨19, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨9, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨1, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases436 (i : ℕ) (lo : 436 ≤ i) (hi : i ≤ 450) : Row i := by
  interval_cases i
  · exact ⟨2, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨6, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨10, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨1, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases451 (i : ℕ) (lo : 451 ≤ i) (hi : i ≤ 465) : Row i := by
  interval_cases i
  · exact ⟨3, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨12, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨1, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases466 (i : ℕ) (lo : 466 ≤ i) (hi : i ≤ 480) : Row i := by
  interval_cases i
  · exact ⟨10, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨6, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨10, by norm_num⟩
  · exact ⟨9, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨9, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨4, by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 181 ≤ i) (hi : i ≤ 480) : Row i := by
  by_cases hb181 : i ≤ 195
  · exact cases181 i (by omega) hb181
  by_cases hb196 : i ≤ 210
  · exact cases196 i (by omega) hb196
  by_cases hb211 : i ≤ 225
  · exact cases211 i (by omega) hb211
  by_cases hb226 : i ≤ 240
  · exact cases226 i (by omega) hb226
  by_cases hb241 : i ≤ 255
  · exact cases241 i (by omega) hb241
  by_cases hb256 : i ≤ 270
  · exact cases256 i (by omega) hb256
  by_cases hb271 : i ≤ 285
  · exact cases271 i (by omega) hb271
  by_cases hb286 : i ≤ 300
  · exact cases286 i (by omega) hb286
  by_cases hb301 : i ≤ 315
  · exact cases301 i (by omega) hb301
  by_cases hb316 : i ≤ 330
  · exact cases316 i (by omega) hb316
  by_cases hb331 : i ≤ 345
  · exact cases331 i (by omega) hb331
  by_cases hb346 : i ≤ 360
  · exact cases346 i (by omega) hb346
  by_cases hb361 : i ≤ 375
  · exact cases361 i (by omega) hb361
  by_cases hb376 : i ≤ 390
  · exact cases376 i (by omega) hb376
  by_cases hb391 : i ≤ 405
  · exact cases391 i (by omega) hb391
  by_cases hb406 : i ≤ 420
  · exact cases406 i (by omega) hb406
  by_cases hb421 : i ≤ 435
  · exact cases421 i (by omega) hb421
  by_cases hb436 : i ≤ 450
  · exact cases436 i (by omega) hb436
  by_cases hb451 : i ≤ 465
  · exact cases451 i (by omega) hb451
  exact cases466 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a072296_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi _ _
  exact allCases n (by omega) hhi
