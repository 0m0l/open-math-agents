import OMAReductions.R_oeis_a155860_R1_H2_R1_H2_R1_H2_R1

-- A finite list of witnesses.
private abbrev Row (i : ℕ) : Prop :=
  let n := i
  ∃ a b : ℕ, (6 * n + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases201 (i : ℕ) (lo : 201 ≤ i) (hi : i ≤ 212) : Row i := by
  interval_cases i
  · exact ⟨0, 1, by norm_num⟩
  · exact ⟨0, 2, by norm_num⟩
  · exact ⟨0, 2, by norm_num⟩
  · exact ⟨0, 0, by norm_num⟩
  · exact ⟨0, 0, by norm_num⟩
  · exact ⟨0, 0, by norm_num⟩
  · exact ⟨0, 1, by norm_num⟩
  · exact ⟨0, 2, by norm_num⟩
  · exact ⟨0, 2, by norm_num⟩
  · exact ⟨0, 4, by norm_num⟩
  · exact ⟨0, 0, by norm_num⟩
  · exact ⟨0, 1, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases213 (i : ℕ) (lo : 213 ≤ i) (hi : i ≤ 224) : Row i := by
  interval_cases i
  · exact ⟨0, 3, by norm_num⟩
  · exact ⟨0, 0, by norm_num⟩
  · exact ⟨0, 0, by norm_num⟩
  · exact ⟨0, 0, by norm_num⟩
  · exact ⟨0, 1, by norm_num⟩
  · exact ⟨0, 0, by norm_num⟩
  · exact ⟨0, 0, by norm_num⟩
  · exact ⟨0, 1, by norm_num⟩
  · exact ⟨0, 0, by norm_num⟩
  · exact ⟨0, 1, by norm_num⟩
  · exact ⟨0, 3, by norm_num⟩
  · exact ⟨0, 2, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases225 (i : ℕ) (lo : 225 ≤ i) (hi : i ≤ 236) : Row i := by
  interval_cases i
  · exact ⟨0, 3, by norm_num⟩
  · exact ⟨0, 3, by norm_num⟩
  · exact ⟨0, 6, by norm_num⟩
  · exact ⟨0, 0, by norm_num⟩
  · exact ⟨0, 0, by norm_num⟩
  · exact ⟨0, 0, by norm_num⟩
  · exact ⟨0, 1, by norm_num⟩
  · exact ⟨0, 2, by norm_num⟩
  · exact ⟨0, 2, by norm_num⟩
  · exact ⟨0, 4, by norm_num⟩
  · exact ⟨0, 3, by norm_num⟩
  · exact ⟨0, 0, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases237 (i : ℕ) (lo : 237 ≤ i) (hi : i ≤ 248) : Row i := by
  interval_cases i
  · exact ⟨0, 1, by norm_num⟩
  · exact ⟨0, 7, by norm_num⟩
  · exact ⟨0, 0, by norm_num⟩
  · exact ⟨0, 0, by norm_num⟩
  · exact ⟨0, 0, by norm_num⟩
  · exact ⟨0, 1, by norm_num⟩
  · exact ⟨0, 0, by norm_num⟩
  · exact ⟨0, 1, by norm_num⟩
  · exact ⟨0, 4, by norm_num⟩
  · exact ⟨0, 2, by norm_num⟩
  · exact ⟨0, 3, by norm_num⟩
  · exact ⟨0, 0, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases249 (i : ℕ) (lo : 249 ≤ i) (hi : i ≤ 260) : Row i := by
  interval_cases i
  · exact ⟨0, 0, by norm_num⟩
  · exact ⟨0, 0, by norm_num⟩
  · exact ⟨0, 0, by norm_num⟩
  · exact ⟨0, 1, by norm_num⟩
  · exact ⟨0, 0, by norm_num⟩
  · exact ⟨0, 1, by norm_num⟩
  · exact ⟨0, 0, by norm_num⟩
  · exact ⟨0, 1, by norm_num⟩
  · exact ⟨0, 3, by norm_num⟩
  · exact ⟨0, 2, by norm_num⟩
  · exact ⟨0, 5, by norm_num⟩
  · exact ⟨0, 0, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases261 (i : ℕ) (lo : 261 ≤ i) (hi : i ≤ 272) : Row i := by
  interval_cases i
  · exact ⟨0, 0, by norm_num⟩
  · exact ⟨0, 1, by norm_num⟩
  · exact ⟨0, 0, by norm_num⟩
  · exact ⟨0, 1, by norm_num⟩
  · exact ⟨0, 0, by norm_num⟩
  · exact ⟨0, 1, by norm_num⟩
  · exact ⟨0, 3, by norm_num⟩
  · exact ⟨0, 0, by norm_num⟩
  · exact ⟨0, 0, by norm_num⟩
  · exact ⟨0, 0, by norm_num⟩
  · exact ⟨0, 0, by norm_num⟩
  · exact ⟨0, 1, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases273 (i : ℕ) (lo : 273 ≤ i) (hi : i ≤ 284) : Row i := by
  interval_cases i
  · exact ⟨0, 2, by norm_num⟩
  · exact ⟨0, 0, by norm_num⟩
  · exact ⟨0, 1, by norm_num⟩
  · exact ⟨0, 3, by norm_num⟩
  · exact ⟨0, 2, by norm_num⟩
  · exact ⟨0, 3, by norm_num⟩
  · exact ⟨0, 0, by norm_num⟩
  · exact ⟨0, 1, by norm_num⟩
  · exact ⟨0, 3, by norm_num⟩
  · exact ⟨0, 2, by norm_num⟩
  · exact ⟨0, 4, by norm_num⟩
  · exact ⟨0, 0, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases285 (i : ℕ) (lo : 285 ≤ i) (hi : i ≤ 296) : Row i := by
  interval_cases i
  · exact ⟨0, 1, by norm_num⟩
  · exact ⟨0, 0, by norm_num⟩
  · exact ⟨0, 1, by norm_num⟩
  · exact ⟨0, 0, by norm_num⟩
  · exact ⟨0, 1, by norm_num⟩
  · exact ⟨0, 0, by norm_num⟩
  · exact ⟨0, 1, by norm_num⟩
  · exact ⟨0, 5, by norm_num⟩
  · exact ⟨0, 2, by norm_num⟩
  · exact ⟨0, 4, by norm_num⟩
  · exact ⟨0, 3, by norm_num⟩
  · exact ⟨0, 5, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases297 (i : ℕ) (lo : 297 ≤ i) (hi : i ≤ 308) : Row i := by
  interval_cases i
  · exact ⟨0, 3, by norm_num⟩
  · exact ⟨0, 7, by norm_num⟩
  · exact ⟨0, 0, by norm_num⟩
  · exact ⟨0, 1, by norm_num⟩
  · exact ⟨0, 4, by norm_num⟩
  · exact ⟨0, 2, by norm_num⟩
  · exact ⟨0, 0, by norm_num⟩
  · exact ⟨0, 1, by norm_num⟩
  · exact ⟨0, 0, by norm_num⟩
  · exact ⟨0, 1, by norm_num⟩
  · exact ⟨1, 1, by norm_num⟩
  · exact ⟨0, 2, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases309 (i : ℕ) (lo : 309 ≤ i) (hi : i ≤ 320) : Row i := by
  interval_cases i
  · exact ⟨0, 0, by norm_num⟩
  · exact ⟨0, 1, by norm_num⟩
  · exact ⟨0, 6, by norm_num⟩
  · exact ⟨0, 2, by norm_num⟩
  · exact ⟨0, 0, by norm_num⟩
  · exact ⟨0, 0, by norm_num⟩
  · exact ⟨0, 1, by norm_num⟩
  · exact ⟨0, 0, by norm_num⟩
  · exact ⟨0, 1, by norm_num⟩
  · exact ⟨0, 0, by norm_num⟩
  · exact ⟨0, 0, by norm_num⟩
  · exact ⟨0, 0, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases321 (i : ℕ) (lo : 321 ≤ i) (hi : i ≤ 332) : Row i := by
  interval_cases i
  · exact ⟨0, 1, by norm_num⟩
  · exact ⟨0, 2, by norm_num⟩
  · exact ⟨0, 0, by norm_num⟩
  · exact ⟨0, 1, by norm_num⟩
  · exact ⟨0, 3, by norm_num⟩
  · exact ⟨0, 0, by norm_num⟩
  · exact ⟨0, 1, by norm_num⟩
  · exact ⟨0, 4, by norm_num⟩
  · exact ⟨0, 2, by norm_num⟩
  · exact ⟨0, 0, by norm_num⟩
  · exact ⟨0, 0, by norm_num⟩
  · exact ⟨0, 1, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases333 (i : ℕ) (lo : 333 ≤ i) (hi : i ≤ 344) : Row i := by
  interval_cases i
  · exact ⟨0, 2, by norm_num⟩
  · exact ⟨0, 0, by norm_num⟩
  · exact ⟨0, 0, by norm_num⟩
  · exact ⟨0, 1, by norm_num⟩
  · exact ⟨0, 2, by norm_num⟩
  · exact ⟨0, 2, by norm_num⟩
  · exact ⟨0, 0, by norm_num⟩
  · exact ⟨0, 1, by norm_num⟩
  · exact ⟨0, 0, by norm_num⟩
  · exact ⟨0, 1, by norm_num⟩
  · exact ⟨0, 7, by norm_num⟩
  · exact ⟨0, 2, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases345 (i : ℕ) (lo : 345 ≤ i) (hi : i ≤ 350) : Row i := by
  interval_cases i
  · exact ⟨0, 0, by norm_num⟩
  · exact ⟨0, 0, by norm_num⟩
  · exact ⟨0, 1, by norm_num⟩
  · exact ⟨0, 0, by norm_num⟩
  · exact ⟨0, 0, by norm_num⟩
  · exact ⟨0, 1, by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 201 ≤ i) (hi : i ≤ 350) : Row i := by
  by_cases hb201 : i ≤ 212
  · exact cases201 i (by omega) hb201
  by_cases hb213 : i ≤ 224
  · exact cases213 i (by omega) hb213
  by_cases hb225 : i ≤ 236
  · exact cases225 i (by omega) hb225
  by_cases hb237 : i ≤ 248
  · exact cases237 i (by omega) hb237
  by_cases hb249 : i ≤ 260
  · exact cases249 i (by omega) hb249
  by_cases hb261 : i ≤ 272
  · exact cases261 i (by omega) hb261
  by_cases hb273 : i ≤ 284
  · exact cases273 i (by omega) hb273
  by_cases hb285 : i ≤ 296
  · exact cases285 i (by omega) hb285
  by_cases hb297 : i ≤ 308
  · exact cases297 i (by omega) hb297
  by_cases hb309 : i ≤ 320
  · exact cases309 i (by omega) hb309
  by_cases hb321 : i ≤ 332
  · exact cases321 i (by omega) hb321
  by_cases hb333 : i ≤ 344
  · exact cases333 i (by omega) hb333
  exact cases345 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a155860_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hl hu _
  exact allCases n (by omega) hu
