import OMAReductions.R_oeis_a284919_R1_H2_R1_H2_R1

-- A prime offset around 6i with both neighbors prime.
private abbrev Row (i : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ p < 6*i ∧ (6*i-p).Prime ∧ (6*i+p).Prime

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases163 (i : ℕ) (lo : 163 ≤ i) (hi : i ≤ 177) : Row i := by
  interval_cases i
  · exact ⟨31, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨19, by norm_num⟩
  · exact ⟨71, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨29, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases178 (i : ℕ) (lo : 178 ≤ i) (hi : i ≤ 192) : Row i := by
  interval_cases i
  · exact ⟨19, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨17, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨29, by norm_num⟩
  · exact ⟨59, by norm_num⟩
  · exact ⟨17, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨17, by norm_num⟩
  · exact ⟨29, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases193 (i : ℕ) (lo : 193 ≤ i) (hi : i ≤ 207) : Row i := by
  interval_cases i
  · exact ⟨5, by norm_num⟩
  · exact ⟨67, by norm_num⟩
  · exact ⟨17, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨71, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨43, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨41, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases208 (i : ℕ) (lo : 208 ≤ i) (hi : i ≤ 222) : Row i := by
  interval_cases i
  · exact ⟨11, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨23, by norm_num⟩
  · exact ⟨17, by norm_num⟩
  · exact ⟨101, by norm_num⟩
  · exact ⟨19, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨41, by norm_num⟩
  · exact ⟨47, by norm_num⟩
  · exact ⟨29, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases223 (i : ℕ) (lo : 223 ≤ i) (hi : i ≤ 237) : Row i := by
  interval_cases i
  · exact ⟨61, by norm_num⟩
  · exact ⟨17, by norm_num⟩
  · exact ⟨23, by norm_num⟩
  · exact ⟨53, by norm_num⟩
  · exact ⟨61, by norm_num⟩
  · exact ⟨41, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨19, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨31, by norm_num⟩
  · exact ⟨31, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨29, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨61, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases238 (i : ℕ) (lo : 238 ≤ i) (hi : i ≤ 252) : Row i := by
  interval_cases i
  · exact ⟨5, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨19, by norm_num⟩
  · exact ⟨29, by norm_num⟩
  · exact ⟨17, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨17, by norm_num⟩
  · exact ⟨19, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases253 (i : ℕ) (lo : 253 ≤ i) (hi : i ≤ 267) : Row i := by
  interval_cases i
  · exact ⟨31, by norm_num⟩
  · exact ⟨43, by norm_num⟩
  · exact ⟨19, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨29, by norm_num⟩
  · exact ⟨19, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨5, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases268 (i : ℕ) (lo : 268 ≤ i) (hi : i ≤ 282) : Row i := by
  interval_cases i
  · exact ⟨11, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨43, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨19, by norm_num⟩
  · exact ⟨23, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨37, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨31, by norm_num⟩
  · exact ⟨47, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨23, by norm_num⟩
  · exact ⟨29, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases283 (i : ℕ) (lo : 283 ≤ i) (hi : i ≤ 297) : Row i := by
  interval_cases i
  · exact ⟨61, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨101, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨31, by norm_num⟩
  · exact ⟨89, by norm_num⟩
  · exact ⟨23, by norm_num⟩
  · exact ⟨17, by norm_num⟩
  · exact ⟨113, by norm_num⟩
  · exact ⟨5, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases298 (i : ℕ) (lo : 298 ≤ i) (hi : i ≤ 312) : Row i := by
  interval_cases i
  · exact ⟨79, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨29, by norm_num⟩
  · exact ⟨23, by norm_num⟩
  · exact ⟨41, by norm_num⟩
  · exact ⟨53, by norm_num⟩
  · exact ⟨19, by norm_num⟩
  · exact ⟨59, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨5, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases313 (i : ℕ) (lo : 313 ≤ i) (hi : i ≤ 327) : Row i := by
  interval_cases i
  · exact ⟨11, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨17, by norm_num⟩
  · exact ⟨29, by norm_num⟩
  · exact ⟨41, by norm_num⟩
  · exact ⟨37, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨47, by norm_num⟩
  · exact ⟨19, by norm_num⟩
  · exact ⟨59, by norm_num⟩
  · exact ⟨43, by norm_num⟩
  · exact ⟨37, by norm_num⟩
  · exact ⟨23, by norm_num⟩
  · exact ⟨11, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases328 (i : ℕ) (lo : 328 ≤ i) (hi : i ≤ 342) : Row i := by
  interval_cases i
  · exact ⟨19, by norm_num⟩
  · exact ⟨23, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨59, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases343 (i : ℕ) (lo : 343 ≤ i) (hi : i ≤ 357) : Row i := by
  interval_cases i
  · exact ⟨5, by norm_num⟩
  · exact ⟨47, by norm_num⟩
  · exact ⟨17, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨29, by norm_num⟩
  · exact ⟨181, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨29, by norm_num⟩
  · exact ⟨19, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨31, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨11, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases358 (i : ℕ) (lo : 358 ≤ i) (hi : i ≤ 372) : Row i := by
  interval_cases i
  · exact ⟨5, by norm_num⟩
  · exact ⟨67, by norm_num⟩
  · exact ⟨19, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨31, by norm_num⟩
  · exact ⟨89, by norm_num⟩
  · exact ⟨23, by norm_num⟩
  · exact ⟨47, by norm_num⟩
  · exact ⟨17, by norm_num⟩
  · exact ⟨41, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨17, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨11, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases373 (i : ℕ) (lo : 373 ≤ i) (hi : i ≤ 387) : Row i := by
  interval_cases i
  · exact ⟨31, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨37, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨29, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨47, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨23, by norm_num⟩
  · exact ⟨23, by norm_num⟩
  · exact ⟨11, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases388 (i : ℕ) (lo : 388 ≤ i) (hi : i ≤ 402) : Row i := by
  interval_cases i
  · exact ⟨19, by norm_num⟩
  · exact ⟨23, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨19, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨17, by norm_num⟩
  · exact ⟨29, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases403 (i : ℕ) (lo : 403 ≤ i) (hi : i ≤ 417) : Row i := by
  interval_cases i
  · exact ⟨19, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨37, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨61, by norm_num⟩
  · exact ⟨37, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨97, by norm_num⟩
  · exact ⟨29, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases418 (i : ℕ) (lo : 418 ≤ i) (hi : i ≤ 432) : Row i := by
  interval_cases i
  · exact ⟨31, by norm_num⟩
  · exact ⟨37, by norm_num⟩
  · exact ⟨73, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨71, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨53, by norm_num⟩
  · exact ⟨31, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨17, by norm_num⟩
  · exact ⟨29, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨41, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases433 (i : ℕ) (lo : 433 ≤ i) (hi : i ≤ 447) : Row i := by
  interval_cases i
  · exact ⟨19, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨53, by norm_num⟩
  · exact ⟨67, by norm_num⟩
  · exact ⟨71, by norm_num⟩
  · exact ⟨19, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨41, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨5, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases448 (i : ℕ) (lo : 448 ≤ i) (hi : i ≤ 462) : Row i := by
  interval_cases i
  · exact ⟨5, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨19, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨19, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨37, by norm_num⟩
  · exact ⟨5, by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 163 ≤ i) (hi : i ≤ 462) : Row i := by
  by_cases hb163 : i ≤ 177
  · exact cases163 i (by omega) hb163
  by_cases hb178 : i ≤ 192
  · exact cases178 i (by omega) hb178
  by_cases hb193 : i ≤ 207
  · exact cases193 i (by omega) hb193
  by_cases hb208 : i ≤ 222
  · exact cases208 i (by omega) hb208
  by_cases hb223 : i ≤ 237
  · exact cases223 i (by omega) hb223
  by_cases hb238 : i ≤ 252
  · exact cases238 i (by omega) hb238
  by_cases hb253 : i ≤ 267
  · exact cases253 i (by omega) hb253
  by_cases hb268 : i ≤ 282
  · exact cases268 i (by omega) hb268
  by_cases hb283 : i ≤ 297
  · exact cases283 i (by omega) hb283
  by_cases hb298 : i ≤ 312
  · exact cases298 i (by omega) hb298
  by_cases hb313 : i ≤ 327
  · exact cases313 i (by omega) hb313
  by_cases hb328 : i ≤ 342
  · exact cases328 i (by omega) hb328
  by_cases hb343 : i ≤ 357
  · exact cases343 i (by omega) hb343
  by_cases hb358 : i ≤ 372
  · exact cases358 i (by omega) hb358
  by_cases hb373 : i ≤ 387
  · exact cases373 i (by omega) hb373
  by_cases hb388 : i ≤ 402
  · exact cases388 i (by omega) hb388
  by_cases hb403 : i ≤ 417
  · exact cases403 i (by omega) hb403
  by_cases hb418 : i ≤ 432
  · exact cases418 i (by omega) hb418
  by_cases hb433 : i ≤ 447
  · exact cases433 i (by omega) hb433
  exact cases448 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a284919_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi
  exact allCases n (by omega) hhi
