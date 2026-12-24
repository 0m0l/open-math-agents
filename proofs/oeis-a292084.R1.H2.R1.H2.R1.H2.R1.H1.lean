import OMAReductions.R_oeis_a292084_R1_H2_R1_H2_R1_H2_R1

-- Explicit witnesses for oeis-a292084.R1.H2.R1.H2.R1.H2.R1.H1.
private abbrev Row (i : ℕ) : Prop :=
  let n := 2 * i + 1
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * n - 3 ∧ 2 * p + 1 = (2 * n - 1) * q

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases226 (i : ℕ) (lo : 226 ≤ i) (hi : i ≤ 240) : Row i := by
  interval_cases i
  · exact ⟨3167, 7, by norm_num⟩
  · exact ⟨3181, 7, by norm_num⟩
  · exact ⟨5021, 11, by norm_num⟩
  · exact ⟨3209, 7, by norm_num⟩
  · exact ⟨1381, 3, by norm_num⟩
  · exact ⟨5087, 11, by norm_num⟩
  · exact ⟨3251, 7, by norm_num⟩
  · exact ⟨1399, 3, by norm_num⟩
  · exact ⟨5153, 11, by norm_num⟩
  · exact ⟨20231, 43, by norm_num⟩
  · exact ⟨3307, 7, by norm_num⟩
  · exact ⟨1423, 3, by norm_num⟩
  · exact ⟨1429, 3, by norm_num⟩
  · exact ⟨9091, 19, by norm_num⟩
  · exact ⟨28349, 59, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases241 (i : ℕ) (lo : 241 ≤ i) (hi : i ≤ 255) : Row i := by
  interval_cases i
  · exact ⟨1447, 3, by norm_num⟩
  · exact ⟨1453, 3, by norm_num⟩
  · exact ⟨1459, 3, by norm_num⟩
  · exact ⟨9281, 19, by norm_num⟩
  · exact ⟨1471, 3, by norm_num⟩
  · exact ⟨5417, 11, by norm_num⟩
  · exact ⟨1483, 3, by norm_num⟩
  · exact ⟨1489, 3, by norm_num⟩
  · exact ⟨5483, 11, by norm_num⟩
  · exact ⟨21521, 43, by norm_num⟩
  · exact ⟨3517, 7, by norm_num⟩
  · exact ⟨66089, 131, by norm_num⟩
  · exact ⟨9623, 19, by norm_num⟩
  · exact ⟨3559, 7, by norm_num⟩
  · exact ⟨1531, 3, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases256 (i : ℕ) (lo : 256 ≤ i) (hi : i ≤ 270) : Row i := by
  interval_cases i
  · exact ⟨15887, 31, by norm_num⟩
  · exact ⟨1543, 3, by norm_num⟩
  · exact ⟨1549, 3, by norm_num⟩
  · exact ⟨9851, 19, by norm_num⟩
  · exact ⟨3643, 7, by norm_num⟩
  · exact ⟨1567, 3, by norm_num⟩
  · exact ⟨3671, 7, by norm_num⟩
  · exact ⟨1579, 3, by norm_num⟩
  · exact ⟨5813, 11, by norm_num⟩
  · exact ⟨10079, 19, by norm_num⟩
  · exact ⟨1597, 3, by norm_num⟩
  · exact ⟨5879, 11, by norm_num⟩
  · exact ⟨1609, 3, by norm_num⟩
  · exact ⟨3769, 7, by norm_num⟩
  · exact ⟨1621, 3, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases271 (i : ℕ) (lo : 271 ≤ i) (hi : i ≤ 285) : Row i := by
  interval_cases i
  · exact ⟨1627, 3, by norm_num⟩
  · exact ⟨16879, 31, by norm_num⟩
  · exact ⟨6011, 11, by norm_num⟩
  · exact ⟨36749, 67, by norm_num⟩
  · exact ⟨3853, 7, by norm_num⟩
  · exact ⟨1657, 3, by norm_num⟩
  · exact ⟨1663, 3, by norm_num⟩
  · exact ⟨1669, 3, by norm_num⟩
  · exact ⟨6143, 11, by norm_num⟩
  · exact ⟨3923, 7, by norm_num⟩
  · exact ⟨10687, 19, by norm_num⟩
  · exact ⟨1693, 3, by norm_num⟩
  · exact ⟨1699, 3, by norm_num⟩
  · exact ⟨17623, 31, by norm_num⟩
  · exact ⟨13121, 23, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases286 (i : ℕ) (lo : 286 ≤ i) (hi : i ≤ 300) : Row i := by
  interval_cases i
  · exact ⟨4007, 7, by norm_num⟩
  · exact ⟨1723, 3, by norm_num⟩
  · exact ⟨13259, 23, by norm_num⟩
  · exact ⟨4049, 7, by norm_num⟩
  · exact ⟨1741, 3, by norm_num⟩
  · exact ⟨1747, 3, by norm_num⟩
  · exact ⟨1753, 3, by norm_num⟩
  · exact ⟨1759, 3, by norm_num⟩
  · exact ⟨6473, 11, by norm_num⟩
  · exact ⟨4133, 7, by norm_num⟩
  · exact ⟨1777, 3, by norm_num⟩
  · exact ⟨1783, 3, by norm_num⟩
  · exact ⟨1789, 3, by norm_num⟩
  · exact ⟨18553, 31, by norm_num⟩
  · exact ⟨1801, 3, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases301 (i : ℕ) (lo : 301 ≤ i) (hi : i ≤ 315) : Row i := by
  interval_cases i
  · exact ⟨4217, 7, by norm_num⟩
  · exact ⟨4231, 7, by norm_num⟩
  · exact ⟨79451, 131, by norm_num⟩
  · exact ⟨4259, 7, by norm_num⟩
  · exact ⟨1831, 3, by norm_num⟩
  · exact ⟨6737, 11, by norm_num⟩
  · exact ⟨26423, 43, by norm_num⟩
  · exact ⟨6781, 11, by norm_num⟩
  · exact ⟨6803, 11, by norm_num⟩
  · exact ⟨1861, 3, by norm_num⟩
  · exact ⟨1867, 3, by norm_num⟩
  · exact ⟨1873, 3, by norm_num⟩
  · exact ⟨1879, 3, by norm_num⟩
  · exact ⟨11941, 19, by norm_num⟩
  · exact ⟨29633, 47, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases316 (i : ℕ) (lo : 316 ≤ i) (hi : i ≤ 330) : Row i := by
  interval_cases i
  · exact ⟨27197, 43, by norm_num⟩
  · exact ⟨4441, 7, by norm_num⟩
  · exact ⟨7001, 11, by norm_num⟩
  · exact ⟨19793, 31, by norm_num⟩
  · exact ⟨4483, 7, by norm_num⟩
  · exact ⟨30197, 47, by norm_num⟩
  · exact ⟨1933, 3, by norm_num⟩
  · exact ⟨14869, 23, by norm_num⟩
  · exact ⟨38261, 59, by norm_num⟩
  · exact ⟨1951, 3, by norm_num⟩
  · exact ⟨4567, 7, by norm_num⟩
  · exact ⟨15053, 23, by norm_num⟩
  · exact ⟨12473, 19, by norm_num⟩
  · exact ⟨7243, 11, by norm_num⟩
  · exact ⟨252971, 383, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases331 (i : ℕ) (lo : 331 ≤ i) (hi : i ≤ 345) : Row i := by
  interval_cases i
  · exact ⟨1987, 3, by norm_num⟩
  · exact ⟨1993, 3, by norm_num⟩
  · exact ⟨1999, 3, by norm_num⟩
  · exact ⟨4679, 7, by norm_num⟩
  · exact ⟨2011, 3, by norm_num⟩
  · exact ⟨2017, 3, by norm_num⟩
  · exact ⟨4721, 7, by norm_num⟩
  · exact ⟨2029, 3, by norm_num⟩
  · exact ⟨40031, 59, by norm_num⟩
  · exact ⟨53759, 79, by norm_num⟩
  · exact ⟨7507, 11, by norm_num⟩
  · exact ⟨2053, 3, by norm_num⟩
  · exact ⟨13043, 19, by norm_num⟩
  · exact ⟨7573, 11, by norm_num⟩
  · exact ⟨15881, 23, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases346 (i : ℕ) (lo : 346 ≤ i) (hi : i ≤ 360) : Row i := by
  interval_cases i
  · exact ⟨21467, 31, by norm_num⟩
  · exact ⟨2083, 3, by norm_num⟩
  · exact ⟨2089, 3, by norm_num⟩
  · exact ⟨4889, 7, by norm_num⟩
  · exact ⟨4903, 7, by norm_num⟩
  · exact ⟨7727, 11, by norm_num⟩
  · exact ⟨2113, 3, by norm_num⟩
  · exact ⟨16249, 23, by norm_num⟩
  · exact ⟨7793, 11, by norm_num⟩
  · exact ⟨2131, 3, by norm_num⟩
  · exact ⟨2137, 3, by norm_num⟩
  · exact ⟨2143, 3, by norm_num⟩
  · exact ⟨13613, 19, by norm_num⟩
  · exact ⟨22273, 31, by norm_num⟩
  · exact ⟨2161, 3, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases361 (i : ℕ) (lo : 361 ≤ i) (hi : i ≤ 375) : Row i := by
  interval_cases i
  · exact ⟨22397, 31, by norm_num⟩
  · exact ⟨31153, 43, by norm_num⟩
  · exact ⟨2179, 3, by norm_num⟩
  · exact ⟨5099, 7, by norm_num⟩
  · exact ⟨5113, 7, by norm_num⟩
  · exact ⟨95957, 131, by norm_num⟩
  · exact ⟨2203, 3, by norm_num⟩
  · exact ⟨8101, 11, by norm_num⟩
  · exact ⟨8123, 11, by norm_num⟩
  · exact ⟨2221, 3, by norm_num⟩
  · exact ⟨5197, 7, by norm_num⟩
  · exact ⟨17123, 23, by norm_num⟩
  · exact ⟨2239, 3, by norm_num⟩
  · exact ⟨8233, 11, by norm_num⟩
  · exact ⟨2251, 3, by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 226 ≤ i) (hi : i ≤ 375) : Row i := by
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
  exact cases361 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a292084_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hl hu h0
  have h := allCases (n / 2) (by omega) (by omega)
  unfold Row at h
  rwa [← show n = 2 * (n / 2) + 1 by omega] at h
