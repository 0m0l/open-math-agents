import OMAReductions.R_oeis_a057368_R1_H2_R1_H2_R1_H2_R1

-- For each odd n, search even positive b. This also covers prime n.
private abbrev Row (i : ℕ) : Prop :=
  ∃ b : ℕ, 1 ≤ b ∧ b ≤ 2 * i + 1 ∧ ((2 * i + 1) ^ 2 + b ^ 2).Prime

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1575 (i : ℕ) (lo : 1575 ≤ i) (hi : i ≤ 1584) : Row i := by
  interval_cases i
  · exact ⟨16, by norm_num⟩
  · exact ⟨10, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨30, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨14, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨10, by norm_num⟩
  · exact ⟨14, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1585 (i : ℕ) (lo : 1585 ≤ i) (hi : i ≤ 1594) : Row i := by
  interval_cases i
  · exact ⟨10, by norm_num⟩
  · exact ⟨32, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨22, by norm_num⟩
  · exact ⟨6, by norm_num⟩
  · exact ⟨24, by norm_num⟩
  · exact ⟨22, by norm_num⟩
  · exact ⟨8, by norm_num⟩
  · exact ⟨8, by norm_num⟩
  · exact ⟨10, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1595 (i : ℕ) (lo : 1595 ≤ i) (hi : i ≤ 1604) : Row i := by
  interval_cases i
  · exact ⟨10, by norm_num⟩
  · exact ⟨20, by norm_num⟩
  · exact ⟨22, by norm_num⟩
  · exact ⟨22, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨8, by norm_num⟩
  · exact ⟨12, by norm_num⟩
  · exact ⟨22, by norm_num⟩
  · exact ⟨30, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1605 (i : ℕ) (lo : 1605 ≤ i) (hi : i ≤ 1614) : Row i := by
  interval_cases i
  · exact ⟨30, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨8, by norm_num⟩
  · exact ⟨20, by norm_num⟩
  · exact ⟨6, by norm_num⟩
  · exact ⟨30, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨8, by norm_num⟩
  · exact ⟨10, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1615 (i : ℕ) (lo : 1615 ≤ i) (hi : i ≤ 1624) : Row i := by
  interval_cases i
  · exact ⟨14, by norm_num⟩
  · exact ⟨8, by norm_num⟩
  · exact ⟨12, by norm_num⟩
  · exact ⟨20, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨20, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨18, by norm_num⟩
  · exact ⟨4, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1625 (i : ℕ) (lo : 1625 ≤ i) (hi : i ≤ 1634) : Row i := by
  interval_cases i
  · exact ⟨20, by norm_num⟩
  · exact ⟨22, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨12, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨26, by norm_num⟩
  · exact ⟨8, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨10, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1635 (i : ℕ) (lo : 1635 ≤ i) (hi : i ≤ 1644) : Row i := by
  interval_cases i
  · exact ⟨20, by norm_num⟩
  · exact ⟨8, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨20, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨6, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨20, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1645 (i : ℕ) (lo : 1645 ≤ i) (hi : i ≤ 1654) : Row i := by
  interval_cases i
  · exact ⟨4, by norm_num⟩
  · exact ⟨10, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨10, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨10, by norm_num⟩
  · exact ⟨8, by norm_num⟩
  · exact ⟨20, by norm_num⟩
  · exact ⟨16, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1655 (i : ℕ) (lo : 1655 ≤ i) (hi : i ≤ 1664) : Row i := by
  interval_cases i
  · exact ⟨10, by norm_num⟩
  · exact ⟨12, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨28, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨16, by norm_num⟩
  · exact ⟨8, by norm_num⟩
  · exact ⟨8, by norm_num⟩
  · exact ⟨10, by norm_num⟩
  · exact ⟨4, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1665 (i : ℕ) (lo : 1665 ≤ i) (hi : i ≤ 1674) : Row i := by
  interval_cases i
  · exact ⟨16, by norm_num⟩
  · exact ⟨10, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨10, by norm_num⟩
  · exact ⟨34, by norm_num⟩
  · exact ⟨6, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨10, by norm_num⟩
  · exact ⟨16, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1675 (i : ℕ) (lo : 1675 ≤ i) (hi : i ≤ 1684) : Row i := by
  interval_cases i
  · exact ⟨4, by norm_num⟩
  · exact ⟨12, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨8, by norm_num⟩
  · exact ⟨20, by norm_num⟩
  · exact ⟨10, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨6, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨4, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1685 (i : ℕ) (lo : 1685 ≤ i) (hi : i ≤ 1694) : Row i := by
  interval_cases i
  · exact ⟨16, by norm_num⟩
  · exact ⟨10, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨20, by norm_num⟩
  · exact ⟨10, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨10, by norm_num⟩
  · exact ⟨6, by norm_num⟩
  · exact ⟨32, by norm_num⟩
  · exact ⟨14, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1695 (i : ℕ) (lo : 1695 ≤ i) (hi : i ≤ 1704) : Row i := by
  interval_cases i
  · exact ⟨44, by norm_num⟩
  · exact ⟨22, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨10, by norm_num⟩
  · exact ⟨6, by norm_num⟩
  · exact ⟨10, by norm_num⟩
  · exact ⟨16, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨26, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1705 (i : ℕ) (lo : 1705 ≤ i) (hi : i ≤ 1714) : Row i := by
  interval_cases i
  · exact ⟨26, by norm_num⟩
  · exact ⟨12, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨28, by norm_num⟩
  · exact ⟨6, by norm_num⟩
  · exact ⟨24, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨18, by norm_num⟩
  · exact ⟨8, by norm_num⟩
  · exact ⟨34, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1715 (i : ℕ) (lo : 1715 ≤ i) (hi : i ≤ 1724) : Row i := by
  interval_cases i
  · exact ⟨20, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨8, by norm_num⟩
  · exact ⟨8, by norm_num⟩
  · exact ⟨10, by norm_num⟩
  · exact ⟨10, by norm_num⟩
  · exact ⟨18, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨22, by norm_num⟩
  · exact ⟨50, by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 1575 ≤ i) (hi : i ≤ 1724) : Row i := by
  by_cases hb1575 : i ≤ 1584
  · exact cases1575 i (by omega) hb1575
  by_cases hb1585 : i ≤ 1594
  · exact cases1585 i (by omega) hb1585
  by_cases hb1595 : i ≤ 1604
  · exact cases1595 i (by omega) hb1595
  by_cases hb1605 : i ≤ 1614
  · exact cases1605 i (by omega) hb1605
  by_cases hb1615 : i ≤ 1624
  · exact cases1615 i (by omega) hb1615
  by_cases hb1625 : i ≤ 1634
  · exact cases1625 i (by omega) hb1625
  by_cases hb1635 : i ≤ 1644
  · exact cases1635 i (by omega) hb1635
  by_cases hb1645 : i ≤ 1654
  · exact cases1645 i (by omega) hb1645
  by_cases hb1655 : i ≤ 1664
  · exact cases1655 i (by omega) hb1655
  by_cases hb1665 : i ≤ 1674
  · exact cases1665 i (by omega) hb1665
  by_cases hb1675 : i ≤ 1684
  · exact cases1675 i (by omega) hb1675
  by_cases hb1685 : i ≤ 1694
  · exact cases1685 i (by omega) hb1685
  by_cases hb1695 : i ≤ 1704
  · exact cases1695 i (by omega) hb1695
  by_cases hb1705 : i ≤ 1714
  · exact cases1705 i (by omega) hb1705
  exact cases1715 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a057368_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi ho _ _
  obtain ⟨i, rfl⟩ := ho
  exact allCases i (by omega) (by omega)
