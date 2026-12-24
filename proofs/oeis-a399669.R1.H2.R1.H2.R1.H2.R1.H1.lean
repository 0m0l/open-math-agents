import OMAReductions.R_oeis_a399669_R1_H2_R1_H2_R1_H2_R1

-- Check both the lower neighbor exclusion and the prime complement.
private abbrev Row (i : ℕ) : Prop :=
  i % 3 ≠ 1 → ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q - 2).Prime ∧ (2 * i + 2 - q).Prime

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases8151 (i : ℕ) (lo : 8151 ≤ i) (hi : i ≤ 8165) : Row i := by
  interval_cases i
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨41, by norm_num⟩
  · exact fun _ => ⟨37, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨41, by norm_num⟩
  · exact fun _ => ⟨67, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨47, by norm_num⟩
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨53, by norm_num⟩
  · exact fun _ => ⟨79, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨59, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases8166 (i : ℕ) (lo : 8166 ≤ i) (hi : i ≤ 8180) : Row i := by
  interval_cases i
  · exact fun _ => ⟨67, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨37, by norm_num⟩
  · exact fun _ => ⟨67, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨79, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨17, by norm_num⟩
  · exact fun _ => ⟨127, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨23, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases8181 (i : ℕ) (lo : 8181 ≤ i) (hi : i ≤ 8195) : Row i := by
  interval_cases i
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨29, by norm_num⟩
  · exact fun _ => ⟨37, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨37, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨409, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨17, by norm_num⟩
  · exact fun _ => ⟨157, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨11, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases8196 (i : ℕ) (lo : 8196 ≤ i) (hi : i ≤ 8210) : Row i := by
  interval_cases i
  · exact fun _ => ⟨127, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨17, by norm_num⟩
  · exact fun _ => ⟨37, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨23, by norm_num⟩
  · exact fun _ => ⟨37, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨29, by norm_num⟩
  · exact fun _ => ⟨79, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨47, by norm_num⟩
  · exact fun _ => ⟨37, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨11, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases8211 (i : ℕ) (lo : 8211 ≤ i) (hi : i ≤ 8225) : Row i := by
  interval_cases i
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨17, by norm_num⟩
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨23, by norm_num⟩
  · exact fun _ => ⟨79, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨29, by norm_num⟩
  · exact fun _ => ⟨37, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨41, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases8226 (i : ℕ) (lo : 8226 ≤ i) (hi : i ≤ 8240) : Row i := by
  interval_cases i
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨79, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨97, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨17, by norm_num⟩
  · exact fun _ => ⟨223, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨23, by norm_num⟩
  · exact fun _ => ⟨67, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨29, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases8241 (i : ℕ) (lo : 8241 ≤ i) (hi : i ≤ 8255) : Row i := by
  interval_cases i
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨17, by norm_num⟩
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨23, by norm_num⟩
  · exact fun _ => ⟨163, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨29, by norm_num⟩
  · exact fun _ => ⟨97, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨59, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases8256 (i : ℕ) (lo : 8256 ≤ i) (hi : i ≤ 8270) : Row i := by
  interval_cases i
  · exact fun _ => ⟨37, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨37, by norm_num⟩
  · exact fun _ => ⟨67, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨37, by norm_num⟩
  · exact fun _ => ⟨79, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨17, by norm_num⟩
  · exact fun _ => ⟨127, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨23, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases8271 (i : ℕ) (lo : 8271 ≤ i) (hi : i ≤ 8285) : Row i := by
  interval_cases i
  · exact fun _ => ⟨67, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨29, by norm_num⟩
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨67, by norm_num⟩
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨41, by norm_num⟩
  · exact fun _ => ⟨223, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨37, by norm_num⟩
  · exact fun _ => ⟨157, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨11, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases8286 (i : ℕ) (lo : 8286 ≤ i) (hi : i ≤ 8300) : Row i := by
  interval_cases i
  · exact fun _ => ⟨97, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨127, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨67, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨17, by norm_num⟩
  · exact fun _ => ⟨211, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨23, by norm_num⟩
  · exact fun _ => ⟨37, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨29, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases8301 (i : ℕ) (lo : 8301 ≤ i) (hi : i ≤ 8315) : Row i := by
  interval_cases i
  · exact fun _ => ⟨37, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨41, by norm_num⟩
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨97, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨17, by norm_num⟩
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨23, by norm_num⟩
  · exact fun _ => ⟨67, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨29, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases8316 (i : ℕ) (lo : 8316 ≤ i) (hi : i ≤ 8330) : Row i := by
  interval_cases i
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨71, by norm_num⟩
  · exact fun _ => ⟨37, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨79, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨17, by norm_num⟩
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨23, by norm_num⟩
  · exact fun _ => ⟨97, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨11, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases8331 (i : ℕ) (lo : 8331 ≤ i) (hi : i ≤ 8345) : Row i := by
  interval_cases i
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨37, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨17, by norm_num⟩
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨23, by norm_num⟩
  · exact fun _ => ⟨79, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨29, by norm_num⟩
  · exact fun _ => ⟨37, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨41, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases8346 (i : ℕ) (lo : 8346 ≤ i) (hi : i ≤ 8360) : Row i := by
  interval_cases i
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨37, by norm_num⟩
  · exact fun _ => ⟨67, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨79, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨17, by norm_num⟩
  · exact fun _ => ⟨67, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨23, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases8361 (i : ℕ) (lo : 8361 ≤ i) (hi : i ≤ 8375) : Row i := by
  interval_cases i
  · exact fun _ => ⟨67, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨29, by norm_num⟩
  · exact fun _ => ⟨37, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨41, by norm_num⟩
  · exact fun _ => ⟨37, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨223, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨17, by norm_num⟩
  · exact fun _ => ⟨97, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨11, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases8376 (i : ℕ) (lo : 8376 ≤ i) (hi : i ≤ 8390) : Row i := by
  interval_cases i
  · exact fun _ => ⟨97, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨67, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨17, by norm_num⟩
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨79, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨17, by norm_num⟩
  · exact fun _ => ⟨37, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨23, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases8391 (i : ℕ) (lo : 8391 ≤ i) (hi : i ≤ 8405) : Row i := by
  interval_cases i
  · exact fun _ => ⟨37, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨29, by norm_num⟩
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨47, by norm_num⟩
  · exact fun _ => ⟨37, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨37, by norm_num⟩
  · exact fun _ => ⟨439, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨47, by norm_num⟩
  · exact fun _ => ⟨67, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨53, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases8406 (i : ℕ) (lo : 8406 ≤ i) (hi : i ≤ 8420) : Row i := by
  interval_cases i
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨59, by norm_num⟩
  · exact fun _ => ⟨79, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨37, by norm_num⟩
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨67, by norm_num⟩
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨89, by norm_num⟩
  · exact fun _ => ⟨79, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨11, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases8421 (i : ℕ) (lo : 8421 ≤ i) (hi : i ≤ 8435) : Row i := by
  interval_cases i
  · exact fun _ => ⟨97, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨17, by norm_num⟩
  · exact fun _ => ⟨157, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨97, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨17, by norm_num⟩
  · exact fun _ => ⟨163, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨23, by norm_num⟩
  · exact fun _ => ⟨37, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨29, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases8436 (i : ℕ) (lo : 8436 ≤ i) (hi : i ≤ 8450) : Row i := by
  interval_cases i
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨47, by norm_num⟩
  · exact fun _ => ⟨37, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨41, by norm_num⟩
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨17, by norm_num⟩
  · exact fun _ => ⟨67, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨23, by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 8151 ≤ i) (hi : i ≤ 8450) : Row i := by
  by_cases hb8151 : i ≤ 8165
  · exact cases8151 i (by omega) hb8151
  by_cases hb8166 : i ≤ 8180
  · exact cases8166 i (by omega) hb8166
  by_cases hb8181 : i ≤ 8195
  · exact cases8181 i (by omega) hb8181
  by_cases hb8196 : i ≤ 8210
  · exact cases8196 i (by omega) hb8196
  by_cases hb8211 : i ≤ 8225
  · exact cases8211 i (by omega) hb8211
  by_cases hb8226 : i ≤ 8240
  · exact cases8226 i (by omega) hb8226
  by_cases hb8241 : i ≤ 8255
  · exact cases8241 i (by omega) hb8241
  by_cases hb8256 : i ≤ 8270
  · exact cases8256 i (by omega) hb8256
  by_cases hb8271 : i ≤ 8285
  · exact cases8271 i (by omega) hb8271
  by_cases hb8286 : i ≤ 8300
  · exact cases8286 i (by omega) hb8286
  by_cases hb8301 : i ≤ 8315
  · exact cases8301 i (by omega) hb8301
  by_cases hb8316 : i ≤ 8330
  · exact cases8316 i (by omega) hb8316
  by_cases hb8331 : i ≤ 8345
  · exact cases8331 i (by omega) hb8331
  by_cases hb8346 : i ≤ 8360
  · exact cases8346 i (by omega) hb8346
  by_cases hb8361 : i ≤ 8375
  · exact cases8361 i (by omega) hb8361
  by_cases hb8376 : i ≤ 8390
  · exact cases8376 i (by omega) hb8376
  by_cases hb8391 : i ≤ 8405
  · exact cases8391 i (by omega) hb8391
  by_cases hb8406 : i ≤ 8420
  · exact cases8406 i (by omega) hb8406
  by_cases hb8421 : i ≤ 8435
  · exact cases8421 i (by omega) hb8421
  exact cases8436 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a399669_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi
  exact allCases n (by omega) hhi
