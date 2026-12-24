import OMAReductions.R_oeis_a245203_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Choose a symmetric prime pair about 4i + 3, in the same class modulo 4.
private abbrev Row (i : ℕ) : Prop :=
  ∃ k : ℕ, k ≤ i ∧ (4 * (i - k) + 3).Prime ∧ (4 * (i + k) + 3).Prime

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1321 (i : ℕ) (lo : 1321 ≤ i) (hi : i ≤ 1340) : Row i := by
  interval_cases i
  · exact ⟨15, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨31, by norm_num⟩
  · exact ⟨30, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨20, by norm_num⟩
  · exact ⟨33, by norm_num⟩
  · exact ⟨9, by norm_num⟩
  · exact ⟨22, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨6, by norm_num⟩
  · exact ⟨25, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨15, by norm_num⟩
  · exact ⟨16, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨8, by norm_num⟩
  · exact ⟨75, by norm_num⟩
  · exact ⟨69, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1341 (i : ℕ) (lo : 1341 ≤ i) (hi : i ≤ 1360) : Row i := by
  interval_cases i
  · exact ⟨5, by norm_num⟩
  · exact ⟨12, by norm_num⟩
  · exact ⟨6, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨9, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨10, by norm_num⟩
  · exact ⟨12, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨15, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨96, by norm_num⟩
  · exact ⟨19, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨9, by norm_num⟩
  · exact ⟨8, by norm_num⟩
  · exact ⟨0, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1361 (i : ℕ) (lo : 1361 ≤ i) (hi : i ≤ 1380) : Row i := by
  interval_cases i
  · exact ⟨15, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨6, by norm_num⟩
  · exact ⟨15, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨9, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨1, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1381 (i : ℕ) (lo : 1381 ≤ i) (hi : i ≤ 1400) : Row i := by
  interval_cases i
  · exact ⟨0, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨27, by norm_num⟩
  · exact ⟨60, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨18, by norm_num⟩
  · exact ⟨9, by norm_num⟩
  · exact ⟨8, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨21, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨12, by norm_num⟩
  · exact ⟨15, by norm_num⟩
  · exact ⟨14, by norm_num⟩
  · exact ⟨15, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨16, by norm_num⟩
  · exact ⟨45, by norm_num⟩
  · exact ⟨51, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1401 (i : ℕ) (lo : 1401 ≤ i) (hi : i ≤ 1420) : Row i := by
  interval_cases i
  · exact ⟨4, by norm_num⟩
  · exact ⟨12, by norm_num⟩
  · exact ⟨6, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨39, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨36, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨9, by norm_num⟩
  · exact ⟨8, by norm_num⟩
  · exact ⟨0, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1421 (i : ℕ) (lo : 1421 ≤ i) (hi : i ≤ 1440) : Row i := by
  interval_cases i
  · exact ⟨24, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨12, by norm_num⟩
  · exact ⟨27, by norm_num⟩
  · exact ⟨20, by norm_num⟩
  · exact ⟨21, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨16, by norm_num⟩
  · exact ⟨15, by norm_num⟩
  · exact ⟨21, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨12, by norm_num⟩
  · exact ⟨36, by norm_num⟩
  · exact ⟨22, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨9, by norm_num⟩
  · exact ⟨10, by norm_num⟩
  · exact ⟨18, by norm_num⟩
  · exact ⟨12, by norm_num⟩
  · exact ⟨5, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1441 (i : ℕ) (lo : 1441 ≤ i) (hi : i ≤ 1460) : Row i := by
  interval_cases i
  · exact ⟨6, by norm_num⟩
  · exact ⟨33, by norm_num⟩
  · exact ⟨8, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨6, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨6, by norm_num⟩
  · exact ⟨27, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨12, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨0, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1461 (i : ℕ) (lo : 1461 ≤ i) (hi : i ≤ 1480) : Row i := by
  interval_cases i
  · exact ⟨1, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨45, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨8, by norm_num⟩
  · exact ⟨12, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨10, by norm_num⟩
  · exact ⟨9, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨27, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨20, by norm_num⟩
  · exact ⟨33, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨17, by norm_num⟩
  · exact ⟨0, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1481 (i : ℕ) (lo : 1481 ≤ i) (hi : i ≤ 1500) : Row i := by
  interval_cases i
  · exact ⟨0, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨27, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨16, by norm_num⟩
  · exact ⟨24, by norm_num⟩
  · exact ⟨78, by norm_num⟩
  · exact ⟨8, by norm_num⟩
  · exact ⟨27, by norm_num⟩
  · exact ⟨6, by norm_num⟩
  · exact ⟨10, by norm_num⟩
  · exact ⟨30, by norm_num⟩
  · exact ⟨9, by norm_num⟩
  · exact ⟨25, by norm_num⟩
  · exact ⟨15, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨18, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨16, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1501 (i : ℕ) (lo : 1501 ≤ i) (hi : i ≤ 1520) : Row i := by
  interval_cases i
  · exact ⟨0, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨45, by norm_num⟩
  · exact ⟨30, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨45, by norm_num⟩
  · exact ⟨24, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨10, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨18, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨15, by norm_num⟩
  · exact ⟨17, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨45, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1521 (i : ℕ) (lo : 1521 ≤ i) (hi : i ≤ 1540) : Row i := by
  interval_cases i
  · exact ⟨11, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨12, by norm_num⟩
  · exact ⟨8, by norm_num⟩
  · exact ⟨15, by norm_num⟩
  · exact ⟨24, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨9, by norm_num⟩
  · exact ⟨45, by norm_num⟩
  · exact ⟨19, by norm_num⟩
  · exact ⟨9, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨17, by norm_num⟩
  · exact ⟨15, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨27, by norm_num⟩
  · exact ⟨28, by norm_num⟩
  · exact ⟨0, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1541 (i : ℕ) (lo : 1541 ≤ i) (hi : i ≤ 1560) : Row i := by
  interval_cases i
  · exact ⟨9, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨6, by norm_num⟩
  · exact ⟨33, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨6, by norm_num⟩
  · exact ⟨102, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨18, by norm_num⟩
  · exact ⟨17, by norm_num⟩
  · exact ⟨6, by norm_num⟩
  · exact ⟨21, by norm_num⟩
  · exact ⟨8, by norm_num⟩
  · exact ⟨9, by norm_num⟩
  · exact ⟨63, by norm_num⟩
  · exact ⟨11, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1561 (i : ℕ) (lo : 1561 ≤ i) (hi : i ≤ 1580) : Row i := by
  interval_cases i
  · exact ⟨0, by norm_num⟩
  · exact ⟨12, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨21, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨12, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨10, by norm_num⟩
  · exact ⟨9, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨12, by norm_num⟩
  · exact ⟨0, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1581 (i : ℕ) (lo : 1581 ≤ i) (hi : i ≤ 1600) : Row i := by
  interval_cases i
  · exact ⟨4, by norm_num⟩
  · exact ⟨30, by norm_num⟩
  · exact ⟨6, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨36, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨57, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨45, by norm_num⟩
  · exact ⟨16, by norm_num⟩
  · exact ⟨45, by norm_num⟩
  · exact ⟨24, by norm_num⟩
  · exact ⟨38, by norm_num⟩
  · exact ⟨6, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1601 (i : ℕ) (lo : 1601 ≤ i) (hi : i ≤ 1620) : Row i := by
  interval_cases i
  · exact ⟨21, by norm_num⟩
  · exact ⟨35, by norm_num⟩
  · exact ⟨9, by norm_num⟩
  · exact ⟨33, by norm_num⟩
  · exact ⟨31, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨30, by norm_num⟩
  · exact ⟨14, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨30, by norm_num⟩
  · exact ⟨26, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨24, by norm_num⟩
  · exact ⟨8, by norm_num⟩
  · exact ⟨21, by norm_num⟩
  · exact ⟨81, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨24, by norm_num⟩
  · exact ⟨30, by norm_num⟩
  · exact ⟨29, by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 1321 ≤ i) (hi : i ≤ 1620) : Row i := by
  by_cases hb1321 : i ≤ 1340
  · exact cases1321 i (by omega) hb1321
  by_cases hb1341 : i ≤ 1360
  · exact cases1341 i (by omega) hb1341
  by_cases hb1361 : i ≤ 1380
  · exact cases1361 i (by omega) hb1361
  by_cases hb1381 : i ≤ 1400
  · exact cases1381 i (by omega) hb1381
  by_cases hb1401 : i ≤ 1420
  · exact cases1401 i (by omega) hb1401
  by_cases hb1421 : i ≤ 1440
  · exact cases1421 i (by omega) hb1421
  by_cases hb1441 : i ≤ 1460
  · exact cases1441 i (by omega) hb1441
  by_cases hb1461 : i ≤ 1480
  · exact cases1461 i (by omega) hb1461
  by_cases hb1481 : i ≤ 1500
  · exact cases1481 i (by omega) hb1481
  by_cases hb1501 : i ≤ 1520
  · exact cases1501 i (by omega) hb1501
  by_cases hb1521 : i ≤ 1540
  · exact cases1521 i (by omega) hb1521
  by_cases hb1541 : i ≤ 1560
  · exact cases1541 i (by omega) hb1541
  by_cases hb1561 : i ≤ 1580
  · exact cases1561 i (by omega) hb1561
  by_cases hb1581 : i ≤ 1600
  · exact cases1581 i (by omega) hb1581
  exact cases1601 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a245203_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi
  exact allCases n (by omega) hhi
