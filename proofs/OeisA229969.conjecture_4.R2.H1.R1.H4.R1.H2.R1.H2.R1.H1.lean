import OMAReductions.R_OeisA229969_conjecture_4_R2_H1_R1_H4_R1_H2_R1_H2_R1

-- Explicit witnesses for OeisA229969.conjecture_4.R2.H1.R1.H4.R1.H2.R1.H2.R1.H1.
private abbrev Row (i : ℕ) : Prop :=
  let n := i
  n % 5 ≠ 3 → ∃ y : ℕ, 0 < y ∧ y < n - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (n - 3 - y) - 1).Prime ∧ (6 * y * (n - 3 - y) + 1).Prime

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2251 (i : ℕ) (lo : 2251 ≤ i) (hi : i ≤ 2265) : Row i := by
  interval_cases i
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ => ⟨14, by norm_num⟩
  · exact fun _ => ⟨5, by norm_num⟩
  · exact fun _ => ⟨20, by norm_num⟩
  · exact fun _ => ⟨68, by norm_num⟩
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ => ⟨30, by norm_num⟩
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨36, by norm_num⟩
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨8, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2266 (i : ℕ) (lo : 2266 ≤ i) (hi : i ≤ 2280) : Row i := by
  interval_cases i
  · exact fun _ => ⟨35, by norm_num⟩
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ => ⟨81, by norm_num⟩
  · exact fun _ => ⟨14, by norm_num⟩
  · exact fun _ => ⟨75, by norm_num⟩
  · exact fun _ => ⟨9, by norm_num⟩
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ => ⟨9, by norm_num⟩
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨96, by norm_num⟩
  · exact fun _ => ⟨6, by norm_num⟩
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨350, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2281 (i : ℕ) (lo : 2281 ≤ i) (hi : i ≤ 2295) : Row i := by
  interval_cases i
  · exact fun _ => ⟨8, by norm_num⟩
  · exact fun _ => ⟨21, by norm_num⟩
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ => ⟨1, by norm_num⟩
  · exact fun _ => ⟨9, by norm_num⟩
  · exact fun _ => ⟨1, by norm_num⟩
  · exact fun _ => ⟨6, by norm_num⟩
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ => ⟨1, by norm_num⟩
  · exact fun _ => ⟨54, by norm_num⟩
  · exact fun _ => ⟨1, by norm_num⟩
  · exact fun _ => ⟨39, by norm_num⟩
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ => ⟨44, by norm_num⟩
  · exact fun _ => ⟨2, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2296 (i : ℕ) (lo : 2296 ≤ i) (hi : i ≤ 2310) : Row i := by
  interval_cases i
  · exact fun _ => ⟨20, by norm_num⟩
  · exact fun _ => ⟨1, by norm_num⟩
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨135, by norm_num⟩
  · exact fun _ => ⟨5, by norm_num⟩
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ => ⟨5, by norm_num⟩
  · exact fun _ => ⟨14, by norm_num⟩
  · exact fun _ => ⟨56, by norm_num⟩
  · exact fun _ => ⟨6, by norm_num⟩
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ => ⟨1, by norm_num⟩
  · exact fun _ => ⟨14, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2311 (i : ℕ) (lo : 2311 ≤ i) (hi : i ≤ 2325) : Row i := by
  interval_cases i
  · exact fun _ => ⟨53, by norm_num⟩
  · exact fun _ => ⟨36, by norm_num⟩
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ => ⟨15, by norm_num⟩
  · exact fun _ => ⟨23, by norm_num⟩
  · exact fun _ => ⟨15, by norm_num⟩
  · exact fun _ => ⟨1, by norm_num⟩
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ => ⟨21, by norm_num⟩
  · exact fun _ => ⟨18, by norm_num⟩
  · exact fun _ => ⟨1, by norm_num⟩
  · exact fun _ => ⟨6, by norm_num⟩
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ => ⟨6, by norm_num⟩
  · exact fun _ => ⟨14, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2326 (i : ℕ) (lo : 2326 ≤ i) (hi : i ≤ 2340) : Row i := by
  interval_cases i
  · exact fun _ => ⟨1, by norm_num⟩
  · exact fun _ => ⟨81, by norm_num⟩
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ => ⟨9, by norm_num⟩
  · exact fun _ => ⟨29, by norm_num⟩
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun _ => ⟨39, by norm_num⟩
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ => ⟨200, by norm_num⟩
  · exact fun _ => ⟨29, by norm_num⟩
  · exact fun _ => ⟨83, by norm_num⟩
  · exact fun _ => ⟨1, by norm_num⟩
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ => ⟨1, by norm_num⟩
  · exact fun _ => ⟨105, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2341 (i : ℕ) (lo : 2341 ≤ i) (hi : i ≤ 2355) : Row i := by
  interval_cases i
  · exact fun _ => ⟨65, by norm_num⟩
  · exact fun _ => ⟨39, by norm_num⟩
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ => ⟨6, by norm_num⟩
  · exact fun _ => ⟨95, by norm_num⟩
  · exact fun _ => ⟨5, by norm_num⟩
  · exact fun _ => ⟨20, by norm_num⟩
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ => ⟨20, by norm_num⟩
  · exact fun _ => ⟨14, by norm_num⟩
  · exact fun _ => ⟨1, by norm_num⟩
  · exact fun _ => ⟨6, by norm_num⟩
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ => ⟨5, by norm_num⟩
  · exact fun _ => ⟨3, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2356 (i : ℕ) (lo : 2356 ≤ i) (hi : i ≤ 2370) : Row i := by
  interval_cases i
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨303, by norm_num⟩
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ => ⟨81, by norm_num⟩
  · exact fun _ => ⟨29, by norm_num⟩
  · exact fun _ => ⟨35, by norm_num⟩
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun _ => ⟨8, by norm_num⟩
  · exact fun _ => ⟨18, by norm_num⟩
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ => ⟨14, by norm_num⟩
  · exact fun _ => ⟨23, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2371 (i : ℕ) (lo : 2371 ≤ i) (hi : i ≤ 2385) : Row i := by
  interval_cases i
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun _ => ⟨5, by norm_num⟩
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ => ⟨5, by norm_num⟩
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨9, by norm_num⟩
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ => ⟨1, by norm_num⟩
  · exact fun _ => ⟨89, by norm_num⟩
  · exact fun _ => ⟨8, by norm_num⟩
  · exact fun _ => ⟨6, by norm_num⟩
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨23, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2386 (i : ℕ) (lo : 2386 ≤ i) (hi : i ≤ 2400) : Row i := by
  interval_cases i
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨41, by norm_num⟩
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ => ⟨21, by norm_num⟩
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨1, by norm_num⟩
  · exact fun _ => ⟨9, by norm_num⟩
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ => ⟨35, by norm_num⟩
  · exact fun _ => ⟨14, by norm_num⟩
  · exact fun _ => ⟨6, by norm_num⟩
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ => ⟨20, by norm_num⟩
  · exact fun _ => ⟨29, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2401 (i : ℕ) (lo : 2401 ≤ i) (hi : i ≤ 2415) : Row i := by
  interval_cases i
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨1, by norm_num⟩
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ => ⟨5, by norm_num⟩
  · exact fun _ => ⟨9, by norm_num⟩
  · exact fun _ => ⟨6, by norm_num⟩
  · exact fun _ => ⟨18, by norm_num⟩
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ => ⟨14, by norm_num⟩
  · exact fun _ => ⟨8, by norm_num⟩
  · exact fun _ => ⟨5, by norm_num⟩
  · exact fun _ => ⟨1, by norm_num⟩
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ => ⟨26, by norm_num⟩
  · exact fun _ => ⟨29, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2416 (i : ℕ) (lo : 2416 ≤ i) (hi : i ≤ 2430) : Row i := by
  interval_cases i
  · exact fun _ => ⟨155, by norm_num⟩
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ => ⟨14, by norm_num⟩
  · exact fun _ => ⟨30, by norm_num⟩
  · exact fun _ => ⟨135, by norm_num⟩
  · exact fun _ => ⟨68, by norm_num⟩
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ => ⟨174, by norm_num⟩
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun _ => ⟨6, by norm_num⟩
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ => ⟨1, by norm_num⟩
  · exact fun _ => ⟨39, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2431 (i : ℕ) (lo : 2431 ≤ i) (hi : i ≤ 2445) : Row i := by
  interval_cases i
  · exact fun _ => ⟨1, by norm_num⟩
  · exact fun _ => ⟨53, by norm_num⟩
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ => ⟨44, by norm_num⟩
  · exact fun _ => ⟨9, by norm_num⟩
  · exact fun _ => ⟨1, by norm_num⟩
  · exact fun _ => ⟨5, by norm_num⟩
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨9, by norm_num⟩
  · exact fun _ => ⟨23, by norm_num⟩
  · exact fun _ => ⟨1, by norm_num⟩
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ => ⟨140, by norm_num⟩
  · exact fun _ => ⟨83, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2446 (i : ℕ) (lo : 2446 ≤ i) (hi : i ≤ 2460) : Row i := by
  interval_cases i
  · exact fun _ => ⟨140, by norm_num⟩
  · exact fun _ => ⟨8, by norm_num⟩
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨23, by norm_num⟩
  · exact fun _ => ⟨15, by norm_num⟩
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨35, by norm_num⟩
  · exact fun _ => ⟨20, by norm_num⟩
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ => ⟨69, by norm_num⟩
  · exact fun _ => ⟨14, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2461 (i : ℕ) (lo : 2461 ≤ i) (hi : i ≤ 2475) : Row i := by
  interval_cases i
  · exact fun _ => ⟨18, by norm_num⟩
  · exact fun _ => ⟨21, by norm_num⟩
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ => ⟨5, by norm_num⟩
  · exact fun _ => ⟨18, by norm_num⟩
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun _ => ⟨18, by norm_num⟩
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨39, by norm_num⟩
  · exact fun _ => ⟨18, by norm_num⟩
  · exact fun _ => ⟨15, by norm_num⟩
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ => ⟨9, by norm_num⟩
  · exact fun _ => ⟨39, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2476 (i : ℕ) (lo : 2476 ≤ i) (hi : i ≤ 2490) : Row i := by
  interval_cases i
  · exact fun _ => ⟨6, by norm_num⟩
  · exact fun _ => ⟨14, by norm_num⟩
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ => ⟨75, by norm_num⟩
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨1, by norm_num⟩
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨8, by norm_num⟩
  · exact fun _ => ⟨14, by norm_num⟩
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ => ⟨39, by norm_num⟩
  · exact fun _ => ⟨9, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2491 (i : ℕ) (lo : 2491 ≤ i) (hi : i ≤ 2505) : Row i := by
  interval_cases i
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨8, by norm_num⟩
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ => ⟨15, by norm_num⟩
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨18, by norm_num⟩
  · exact fun _ => ⟨48, by norm_num⟩
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ => ⟨5, by norm_num⟩
  · exact fun _ => ⟨5, by norm_num⟩
  · exact fun _ => ⟨320, by norm_num⟩
  · exact fun _ => ⟨89, by norm_num⟩
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ => ⟨6, by norm_num⟩
  · exact fun _ => ⟨14, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2506 (i : ℕ) (lo : 2506 ≤ i) (hi : i ≤ 2520) : Row i := by
  interval_cases i
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨176, by norm_num⟩
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ => ⟨9, by norm_num⟩
  · exact fun _ => ⟨18, by norm_num⟩
  · exact fun _ => ⟨6, by norm_num⟩
  · exact fun _ => ⟨8, by norm_num⟩
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨5, by norm_num⟩
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun _ => ⟨15, by norm_num⟩
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ => ⟨44, by norm_num⟩
  · exact fun _ => ⟨9, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2521 (i : ℕ) (lo : 2521 ≤ i) (hi : i ≤ 2535) : Row i := by
  interval_cases i
  · exact fun _ => ⟨5, by norm_num⟩
  · exact fun _ => ⟨29, by norm_num⟩
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ => ⟨9, by norm_num⟩
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun _ => ⟨5, by norm_num⟩
  · exact fun _ => ⟨1, by norm_num⟩
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ => ⟨20, by norm_num⟩
  · exact fun _ => ⟨33, by norm_num⟩
  · exact fun _ => ⟨21, by norm_num⟩
  · exact fun _ => ⟨51, by norm_num⟩
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ => ⟨81, by norm_num⟩
  · exact fun _ => ⟨75, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2536 (i : ℕ) (lo : 2536 ≤ i) (hi : i ≤ 2550) : Row i := by
  interval_cases i
  · exact fun _ => ⟨48, by norm_num⟩
  · exact fun _ => ⟨26, by norm_num⟩
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ => ⟨6, by norm_num⟩
  · exact fun _ => ⟨14, by norm_num⟩
  · exact fun _ => ⟨5, by norm_num⟩
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨8, by norm_num⟩
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨6, by norm_num⟩
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ => ⟨1, by norm_num⟩
  · exact fun _ => ⟨5, by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 2251 ≤ i) (hi : i ≤ 2550) : Row i := by
  by_cases hb2251 : i ≤ 2265
  · exact cases2251 i (by omega) hb2251
  by_cases hb2266 : i ≤ 2280
  · exact cases2266 i (by omega) hb2266
  by_cases hb2281 : i ≤ 2295
  · exact cases2281 i (by omega) hb2281
  by_cases hb2296 : i ≤ 2310
  · exact cases2296 i (by omega) hb2296
  by_cases hb2311 : i ≤ 2325
  · exact cases2311 i (by omega) hb2311
  by_cases hb2326 : i ≤ 2340
  · exact cases2326 i (by omega) hb2326
  by_cases hb2341 : i ≤ 2355
  · exact cases2341 i (by omega) hb2341
  by_cases hb2356 : i ≤ 2370
  · exact cases2356 i (by omega) hb2356
  by_cases hb2371 : i ≤ 2385
  · exact cases2371 i (by omega) hb2371
  by_cases hb2386 : i ≤ 2400
  · exact cases2386 i (by omega) hb2386
  by_cases hb2401 : i ≤ 2415
  · exact cases2401 i (by omega) hb2401
  by_cases hb2416 : i ≤ 2430
  · exact cases2416 i (by omega) hb2416
  by_cases hb2431 : i ≤ 2445
  · exact cases2431 i (by omega) hb2431
  by_cases hb2446 : i ≤ 2460
  · exact cases2446 i (by omega) hb2446
  by_cases hb2461 : i ≤ 2475
  · exact cases2461 i (by omega) hb2461
  by_cases hb2476 : i ≤ 2490
  · exact cases2476 i (by omega) hb2476
  by_cases hb2491 : i ≤ 2505
  · exact cases2491 i (by omega) hb2491
  by_cases hb2506 : i ≤ 2520
  · exact cases2506 i (by omega) hb2506
  by_cases hb2521 : i ≤ 2535
  · exact cases2521 i (by omega) hb2521
  exact cases2536 i (by omega) hi

theorem OMA.solution : OMA.R_OeisA229969_conjecture_4_R2_H1_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro n hl hu
  exact allCases n (by omega) hu
