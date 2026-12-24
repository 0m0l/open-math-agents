import OMAReductions.R_oeis_a064915_R1_H2_R1_H3_R1_H2_R1_H2_R1

-- Only multiples of seven are excluded.
private abbrev Row (i : ℕ) : Prop :=
  (¬ 7 ∣ i) → ∃ q : ℕ, q.Prime ∧ (30*i-q*49).Prime

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases213 (i : ℕ) (lo : 213 ≤ i) (hi : i ≤ 227) : Row i := by
  interval_cases i
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨13, by norm_num⟩
  · exact fun _ => ⟨13, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨17, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨13, by norm_num⟩
  · exact fun _ => ⟨11, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases228 (i : ℕ) (lo : 228 ≤ i) (hi : i ≤ 242) : Row i := by
  interval_cases i
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨17, by norm_num⟩
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨17, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases243 (i : ℕ) (lo : 243 ≤ i) (hi : i ≤ 257) : Row i := by
  interval_cases i
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨13, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨13, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨13, by norm_num⟩
  · exact fun _ => ⟨19, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases258 (i : ℕ) (lo : 258 ≤ i) (hi : i ≤ 272) : Row i := by
  interval_cases i
  · exact fun _ => ⟨13, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨17, by norm_num⟩
  · exact fun _ => ⟨17, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases273 (i : ℕ) (lo : 273 ≤ i) (hi : i ≤ 287) : Row i := by
  interval_cases i
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨13, by norm_num⟩
  · exact fun _ => ⟨13, by norm_num⟩
  · exact fun _ => ⟨17, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨13, by norm_num⟩
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun h => absurd (by norm_num) h

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases288 (i : ℕ) (lo : 288 ≤ i) (hi : i ≤ 302) : Row i := by
  interval_cases i
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨31, by norm_num⟩
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨13, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨11, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases303 (i : ℕ) (lo : 303 ≤ i) (hi : i ≤ 317) : Row i := by
  interval_cases i
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨13, by norm_num⟩
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨13, by norm_num⟩
  · exact fun _ => ⟨13, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨11, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases318 (i : ℕ) (lo : 318 ≤ i) (hi : i ≤ 332) : Row i := by
  interval_cases i
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨19, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨17, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨11, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases333 (i : ℕ) (lo : 333 ≤ i) (hi : i ≤ 347) : Row i := by
  interval_cases i
  · exact fun _ => ⟨17, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases348 (i : ℕ) (lo : 348 ≤ i) (hi : i ≤ 362) : Row i := by
  interval_cases i
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨17, by norm_num⟩
  · exact fun _ => ⟨13, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨17, by norm_num⟩
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨13, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨11, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases363 (i : ℕ) (lo : 363 ≤ i) (hi : i ≤ 377) : Row i := by
  interval_cases i
  · exact fun _ => ⟨13, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨13, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨13, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨29, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨19, by norm_num⟩
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨11, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases378 (i : ℕ) (lo : 378 ≤ i) (hi : i ≤ 392) : Row i := by
  interval_cases i
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨13, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨23, by norm_num⟩
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨13, by norm_num⟩
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨13, by norm_num⟩
  · exact fun h => absurd (by norm_num) h

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases393 (i : ℕ) (lo : 393 ≤ i) (hi : i ≤ 407) : Row i := by
  interval_cases i
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨17, by norm_num⟩
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨13, by norm_num⟩
  · exact fun _ => ⟨13, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨7, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases408 (i : ℕ) (lo : 408 ≤ i) (hi : i ≤ 422) : Row i := by
  interval_cases i
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨17, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨13, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨19, by norm_num⟩
  · exact fun _ => ⟨17, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases423 (i : ℕ) (lo : 423 ≤ i) (hi : i ≤ 437) : Row i := by
  interval_cases i
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨13, by norm_num⟩
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨13, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases438 (i : ℕ) (lo : 438 ≤ i) (hi : i ≤ 452) : Row i := by
  interval_cases i
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨19, by norm_num⟩
  · exact fun _ => ⟨19, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨13, by norm_num⟩
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨17, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨19, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases453 (i : ℕ) (lo : 453 ≤ i) (hi : i ≤ 467) : Row i := by
  interval_cases i
  · exact fun _ => ⟨13, by norm_num⟩
  · exact fun _ => ⟨13, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨31, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨19, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨17, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases468 (i : ℕ) (lo : 468 ≤ i) (hi : i ≤ 482) : Row i := by
  interval_cases i
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨13, by norm_num⟩
  · exact fun _ => ⟨13, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨11, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases483 (i : ℕ) (lo : 483 ≤ i) (hi : i ≤ 497) : Row i := by
  interval_cases i
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨19, by norm_num⟩
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨17, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨23, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun h => absurd (by norm_num) h

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases498 (i : ℕ) (lo : 498 ≤ i) (hi : i ≤ 512) : Row i := by
  interval_cases i
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨17, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨29, by norm_num⟩
  · exact fun _ => ⟨13, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨7, by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 213 ≤ i) (hi : i ≤ 512) : Row i := by
  by_cases hb213 : i ≤ 227
  · exact cases213 i (by omega) hb213
  by_cases hb228 : i ≤ 242
  · exact cases228 i (by omega) hb228
  by_cases hb243 : i ≤ 257
  · exact cases243 i (by omega) hb243
  by_cases hb258 : i ≤ 272
  · exact cases258 i (by omega) hb258
  by_cases hb273 : i ≤ 287
  · exact cases273 i (by omega) hb273
  by_cases hb288 : i ≤ 302
  · exact cases288 i (by omega) hb288
  by_cases hb303 : i ≤ 317
  · exact cases303 i (by omega) hb303
  by_cases hb318 : i ≤ 332
  · exact cases318 i (by omega) hb318
  by_cases hb333 : i ≤ 347
  · exact cases333 i (by omega) hb333
  by_cases hb348 : i ≤ 362
  · exact cases348 i (by omega) hb348
  by_cases hb363 : i ≤ 377
  · exact cases363 i (by omega) hb363
  by_cases hb378 : i ≤ 392
  · exact cases378 i (by omega) hb378
  by_cases hb393 : i ≤ 407
  · exact cases393 i (by omega) hb393
  by_cases hb408 : i ≤ 422
  · exact cases408 i (by omega) hb408
  by_cases hb423 : i ≤ 437
  · exact cases423 i (by omega) hb423
  by_cases hb438 : i ≤ 452
  · exact cases438 i (by omega) hb438
  by_cases hb453 : i ≤ 467
  · exact cases453 i (by omega) hb453
  by_cases hb468 : i ≤ 482
  · exact cases468 i (by omega) hb468
  by_cases hb483 : i ≤ 497
  · exact cases483 i (by omega) hb483
  exact cases498 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a064915_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi
  exact allCases n (by omega) hhi
