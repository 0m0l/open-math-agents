import OMAReductions.R_OeisA234642_conjecture_R2_H2_R1_H2_R1_H2_R1

-- Each row gives an explicit witness for the linear prime conditions.
private abbrev Row (i : ℕ) : Prop :=
  ∃ p : ℕ, 5 ≤ p ∧ p < i ∧ p.Prime ∧ (2*i-p).Prime

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2151 (i : ℕ) (lo : 2151 ≤ i) (hi : i ≤ 2165) : Row i := by
  interval_cases i
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨17, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨23, by norm_num⟩
  · exact ⟨17, by norm_num⟩
  · exact ⟨19, by norm_num⟩
  · exact ⟨29, by norm_num⟩
  · exact ⟨23, by norm_num⟩
  · exact ⟨61, by norm_num⟩
  · exact ⟨41, by norm_num⟩
  · exact ⟨29, by norm_num⟩
  · exact ⟨31, by norm_num⟩
  · exact ⟨41, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2166 (i : ℕ) (lo : 2166 ≤ i) (hi : i ≤ 2180) : Row i := by
  interval_cases i
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨47, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨19, by norm_num⟩
  · exact ⟨11, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2181 (i : ℕ) (lo : 2181 ≤ i) (hi : i ≤ 2195) : Row i := by
  interval_cases i
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨17, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨23, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨19, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨31, by norm_num⟩
  · exact ⟨17, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2196 (i : ℕ) (lo : 2196 ≤ i) (hi : i ≤ 2210) : Row i := by
  interval_cases i
  · exact ⟨19, by norm_num⟩
  · exact ⟨31, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨37, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨43, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨73, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨61, by norm_num⟩
  · exact ⟨11, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2211 (i : ℕ) (lo : 2211 ≤ i) (hi : i ≤ 2225) : Row i := by
  interval_cases i
  · exact ⟨13, by norm_num⟩
  · exact ⟨61, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨17, by norm_num⟩
  · exact ⟨17, by norm_num⟩
  · exact ⟨19, by norm_num⟩
  · exact ⟨23, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨29, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2226 (i : ℕ) (lo : 2226 ≤ i) (hi : i ≤ 2240) : Row i := by
  interval_cases i
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨19, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨31, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨31, by norm_num⟩
  · exact ⟨17, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2241 (i : ℕ) (lo : 2241 ≤ i) (hi : i ≤ 2255) : Row i := by
  interval_cases i
  · exact ⟨19, by norm_num⟩
  · exact ⟨37, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨19, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨61, by norm_num⟩
  · exact ⟨17, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2256 (i : ℕ) (lo : 2256 ≤ i) (hi : i ≤ 2270) : Row i := by
  interval_cases i
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨23, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨19, by norm_num⟩
  · exact ⟨17, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2271 (i : ℕ) (lo : 2271 ≤ i) (hi : i ≤ 2285) : Row i := by
  interval_cases i
  · exact ⟨19, by norm_num⟩
  · exact ⟨31, by norm_num⟩
  · exact ⟨23, by norm_num⟩
  · exact ⟨29, by norm_num⟩
  · exact ⟨31, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨17, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨23, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2286 (i : ℕ) (lo : 2286 ≤ i) (hi : i ≤ 2300) : Row i := by
  interval_cases i
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨29, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨59, by norm_num⟩
  · exact ⟨17, by norm_num⟩
  · exact ⟨19, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨31, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨17, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2301 (i : ℕ) (lo : 2301 ≤ i) (hi : i ≤ 2315) : Row i := by
  interval_cases i
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨23, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨29, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨71, by norm_num⟩
  · exact ⟨17, by norm_num⟩
  · exact ⟨19, by norm_num⟩
  · exact ⟨41, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨47, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2316 (i : ℕ) (lo : 2316 ≤ i) (hi : i ≤ 2330) : Row i := by
  interval_cases i
  · exact ⟨11, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨53, by norm_num⟩
  · exact ⟨17, by norm_num⟩
  · exact ⟨19, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨11, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2331 (i : ℕ) (lo : 2331 ≤ i) (hi : i ≤ 2345) : Row i := by
  interval_cases i
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨17, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨23, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨19, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨31, by norm_num⟩
  · exact ⟨11, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2346 (i : ℕ) (lo : 2346 ≤ i) (hi : i ≤ 2360) : Row i := by
  interval_cases i
  · exact ⟨13, by norm_num⟩
  · exact ⟨31, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨37, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨43, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨61, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨61, by norm_num⟩
  · exact ⟨17, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2361 (i : ℕ) (lo : 2361 ≤ i) (hi : i ≤ 2375) : Row i := by
  interval_cases i
  · exact ⟨19, by norm_num⟩
  · exact ⟨61, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨19, by norm_num⟩
  · exact ⟨17, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2376 (i : ℕ) (lo : 2376 ≤ i) (hi : i ≤ 2390) : Row i := by
  interval_cases i
  · exact ⟨19, by norm_num⟩
  · exact ⟨31, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨31, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨17, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨23, by norm_num⟩
  · exact ⟨17, by norm_num⟩
  · exact ⟨19, by norm_num⟩
  · exact ⟨29, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2391 (i : ℕ) (lo : 2391 ≤ i) (hi : i ≤ 2405) : Row i := by
  interval_cases i
  · exact ⟨23, by norm_num⟩
  · exact ⟨61, by norm_num⟩
  · exact ⟨53, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨11, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2406 (i : ℕ) (lo : 2406 ≤ i) (hi : i ≤ 2420) : Row i := by
  interval_cases i
  · exact ⟨11, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨17, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨19, by norm_num⟩
  · exact ⟨17, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨23, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2421 (i : ℕ) (lo : 2421 ≤ i) (hi : i ≤ 2435) : Row i := by
  interval_cases i
  · exact ⟨11, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨29, by norm_num⟩
  · exact ⟨17, by norm_num⟩
  · exact ⟨19, by norm_num⟩
  · exact ⟨53, by norm_num⟩
  · exact ⟨23, by norm_num⟩
  · exact ⟨43, by norm_num⟩
  · exact ⟨41, by norm_num⟩
  · exact ⟨29, by norm_num⟩
  · exact ⟨31, by norm_num⟩
  · exact ⟨47, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨53, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2436 (i : ℕ) (lo : 2436 ≤ i) (hi : i ≤ 2450) : Row i := by
  interval_cases i
  · exact ⟨11, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨19, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨73, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨31, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨37, by norm_num⟩
  · exact ⟨11, by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 2151 ≤ i) (hi : i ≤ 2450) : Row i := by
  by_cases hb2151 : i ≤ 2165
  · exact cases2151 i (by omega) hb2151
  by_cases hb2166 : i ≤ 2180
  · exact cases2166 i (by omega) hb2166
  by_cases hb2181 : i ≤ 2195
  · exact cases2181 i (by omega) hb2181
  by_cases hb2196 : i ≤ 2210
  · exact cases2196 i (by omega) hb2196
  by_cases hb2211 : i ≤ 2225
  · exact cases2211 i (by omega) hb2211
  by_cases hb2226 : i ≤ 2240
  · exact cases2226 i (by omega) hb2226
  by_cases hb2241 : i ≤ 2255
  · exact cases2241 i (by omega) hb2241
  by_cases hb2256 : i ≤ 2270
  · exact cases2256 i (by omega) hb2256
  by_cases hb2271 : i ≤ 2285
  · exact cases2271 i (by omega) hb2271
  by_cases hb2286 : i ≤ 2300
  · exact cases2286 i (by omega) hb2286
  by_cases hb2301 : i ≤ 2315
  · exact cases2301 i (by omega) hb2301
  by_cases hb2316 : i ≤ 2330
  · exact cases2316 i (by omega) hb2316
  by_cases hb2331 : i ≤ 2345
  · exact cases2331 i (by omega) hb2331
  by_cases hb2346 : i ≤ 2360
  · exact cases2346 i (by omega) hb2346
  by_cases hb2361 : i ≤ 2375
  · exact cases2361 i (by omega) hb2361
  by_cases hb2376 : i ≤ 2390
  · exact cases2376 i (by omega) hb2376
  by_cases hb2391 : i ≤ 2405
  · exact cases2391 i (by omega) hb2391
  by_cases hb2406 : i ≤ 2420
  · exact cases2406 i (by omega) hb2406
  by_cases hb2421 : i ≤ 2435
  · exact cases2421 i (by omega) hb2421
  exact cases2436 i (by omega) hi

theorem OMA.solution : OMA.R_OeisA234642_conjecture_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hl hh _ _
  exact allCases n (by omega) hh
