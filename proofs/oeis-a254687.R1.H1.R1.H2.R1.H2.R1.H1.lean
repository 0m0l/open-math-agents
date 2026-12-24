import OMAReductions.R_oeis_a254687_R1_H1_R1_H2_R1_H2_R1

-- Each case supplies the index j of the offset 6j + 3.
private abbrev Row (i : ℕ) : Prop :=
  ∃ j : ℕ, 0 < 6 * j + 3 ∧ 6 * j + 3 < 6 * i + 4 ∧
    (6 * i + 4 - (6 * j + 3)).Prime ∧ (6 * i + 4 + (6 * j + 3)).Prime ∧
    (2 * (6 * j + 3) - 1).Prime

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases256 (i : ℕ) (lo : 256 ≤ i) (hi : i ≤ 275) : Row i := by
  interval_cases i
  · exact ⟨1, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨9, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨24, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨7, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases276 (i : ℕ) (lo : 276 ≤ i) (hi : i ≤ 295) : Row i := by
  interval_cases i
  · exact ⟨0, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨8, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨2, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases296 (i : ℕ) (lo : 296 ≤ i) (hi : i ≤ 315) : Row i := by
  interval_cases i
  · exact ⟨0, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨12, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨24, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨12, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨8, by norm_num⟩
  · exact ⟨16, by norm_num⟩
  · exact ⟨19, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases316 (i : ℕ) (lo : 316 ≤ i) (hi : i ≤ 335) : Row i := by
  interval_cases i
  · exact ⟨16, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨63, by norm_num⟩
  · exact ⟨22, by norm_num⟩
  · exact ⟨42, by norm_num⟩
  · exact ⟨9, by norm_num⟩
  · exact ⟨9, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨12, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨14, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨33, by norm_num⟩
  · exact ⟨32, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨0, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases336 (i : ℕ) (lo : 336 ≤ i) (hi : i ≤ 355) : Row i := by
  interval_cases i
  · exact ⟨1, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨43, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨8, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨9, by norm_num⟩
  · exact ⟨8, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨26, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨12, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨0, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases356 (i : ℕ) (lo : 356 ≤ i) (hi : i ≤ 375) : Row i := by
  interval_cases i
  · exact ⟨0, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨12, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨8, by norm_num⟩
  · exact ⟨9, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨12, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨16, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨2, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases376 (i : ℕ) (lo : 376 ≤ i) (hi : i ≤ 395) : Row i := by
  interval_cases i
  · exact ⟨1, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨49, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨0, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases396 (i : ℕ) (lo : 396 ≤ i) (hi : i ≤ 415) : Row i := by
  interval_cases i
  · exact ⟨0, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨26, by norm_num⟩
  · exact ⟨19, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨22, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨14, by norm_num⟩
  · exact ⟨16, by norm_num⟩
  · exact ⟨9, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨42, by norm_num⟩
  · exact ⟨12, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨32, by norm_num⟩
  · exact ⟨22, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨4, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases416 (i : ℕ) (lo : 416 ≤ i) (hi : i ≤ 435) : Row i := by
  interval_cases i
  · exact ⟨19, by norm_num⟩
  · exact ⟨37, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨21, by norm_num⟩
  · exact ⟨22, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨12, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨9, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨23, by norm_num⟩
  · exact ⟨24, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨12, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨8, by norm_num⟩
  · exact ⟨9, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases436 (i : ℕ) (lo : 436 ≤ i) (hi : i ≤ 455) : Row i := by
  interval_cases i
  · exact ⟨4, by norm_num⟩
  · exact ⟨14, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨9, by norm_num⟩
  · exact ⟨22, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨2, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases456 (i : ℕ) (lo : 456 ≤ i) (hi : i ≤ 475) : Row i := by
  interval_cases i
  · exact ⟨1, by norm_num⟩
  · exact ⟨9, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨14, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨24, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨19, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨33, by norm_num⟩
  · exact ⟨0, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases476 (i : ℕ) (lo : 476 ≤ i) (hi : i ≤ 495) : Row i := by
  interval_cases i
  · exact ⟨4, by norm_num⟩
  · exact ⟨22, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨12, by norm_num⟩
  · exact ⟨14, by norm_num⟩
  · exact ⟨26, by norm_num⟩
  · exact ⟨37, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨23, by norm_num⟩
  · exact ⟨9, by norm_num⟩
  · exact ⟨19, by norm_num⟩
  · exact ⟨12, by norm_num⟩
  · exact ⟨21, by norm_num⟩
  · exact ⟨23, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨16, by norm_num⟩
  · exact ⟨37, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨8, by norm_num⟩
  · exact ⟨14, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases496 (i : ℕ) (lo : 496 ≤ i) (hi : i ≤ 515) : Row i := by
  interval_cases i
  · exact ⟨21, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨12, by norm_num⟩
  · exact ⟨38, by norm_num⟩
  · exact ⟨19, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨38, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨12, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨37, by norm_num⟩
  · exact ⟨37, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨2, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases516 (i : ℕ) (lo : 516 ≤ i) (hi : i ≤ 535) : Row i := by
  interval_cases i
  · exact ⟨3, by norm_num⟩
  · exact ⟨9, by norm_num⟩
  · exact ⟨8, by norm_num⟩
  · exact ⟨8, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨8, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨12, by norm_num⟩
  · exact ⟨16, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨12, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨7, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases536 (i : ℕ) (lo : 536 ≤ i) (hi : i ≤ 555) : Row i := by
  interval_cases i
  · exact ⟨8, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨8, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨4, by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 256 ≤ i) (hi : i ≤ 555) : Row i := by
  by_cases hb256 : i ≤ 275
  · exact cases256 i (by omega) hb256
  by_cases hb276 : i ≤ 295
  · exact cases276 i (by omega) hb276
  by_cases hb296 : i ≤ 315
  · exact cases296 i (by omega) hb296
  by_cases hb316 : i ≤ 335
  · exact cases316 i (by omega) hb316
  by_cases hb336 : i ≤ 355
  · exact cases336 i (by omega) hb336
  by_cases hb356 : i ≤ 375
  · exact cases356 i (by omega) hb356
  by_cases hb376 : i ≤ 395
  · exact cases376 i (by omega) hb376
  by_cases hb396 : i ≤ 415
  · exact cases396 i (by omega) hb396
  by_cases hb416 : i ≤ 435
  · exact cases416 i (by omega) hb416
  by_cases hb436 : i ≤ 455
  · exact cases436 i (by omega) hb436
  by_cases hb456 : i ≤ 475
  · exact cases456 i (by omega) hb456
  by_cases hb476 : i ≤ 495
  · exact cases476 i (by omega) hb476
  by_cases hb496 : i ≤ 515
  · exact cases496 i (by omega) hb496
  by_cases hb516 : i ≤ 535
  · exact cases516 i (by omega) hb516
  exact cases536 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a254687_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro m hlo hhi
  exact allCases m (by omega) hhi
