import OMAReductions.R_oeis_a057368_R1_H1_R1_H2_R1_H2_R1

-- The even inputs are twice the integers 1576 through 1725.
private abbrev Row (i : ℕ) : Prop :=
  ∃ b : ℕ, 1 ≤ b ∧ b ≤ 2 * i ∧ ((2 * i) ^ 2 + b ^ 2).Prime

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1576 (i : ℕ) (lo : 1576 ≤ i) (hi : i ≤ 1585) : Row i := by
  interval_cases i
  · exact ⟨7, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨19, by norm_num⟩
  · exact ⟨23, by norm_num⟩
  · exact ⟨7, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1586 (i : ℕ) (lo : 1586 ≤ i) (hi : i ≤ 1595) : Row i := by
  interval_cases i
  · exact ⟨3, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨23, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨35, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨3, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1596 (i : ℕ) (lo : 1596 ≤ i) (hi : i ≤ 1605) : Row i := by
  interval_cases i
  · exact ⟨25, by norm_num⟩
  · exact ⟨15, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨17, by norm_num⟩
  · exact ⟨13, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1606 (i : ℕ) (lo : 1606 ≤ i) (hi : i ≤ 1615) : Row i := by
  interval_cases i
  · exact ⟨7, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨31, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨9, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨3, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1616 (i : ℕ) (lo : 1616 ≤ i) (hi : i ≤ 1625) : Row i := by
  interval_cases i
  · exact ⟨5, by norm_num⟩
  · exact ⟨25, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨27, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨35, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨25, by norm_num⟩
  · exact ⟨9, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1626 (i : ℕ) (lo : 1626 ≤ i) (hi : i ≤ 1635) : Row i := by
  interval_cases i
  · exact ⟨5, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨9, by norm_num⟩
  · exact ⟨33, by norm_num⟩
  · exact ⟨19, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨11, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1636 (i : ℕ) (lo : 1636 ≤ i) (hi : i ≤ 1645) : Row i := by
  interval_cases i
  · exact ⟨3, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨25, by norm_num⟩
  · exact ⟨27, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨25, by norm_num⟩
  · exact ⟨9, by norm_num⟩
  · exact ⟨9, by norm_num⟩
  · exact ⟨17, by norm_num⟩
  · exact ⟨1, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1646 (i : ℕ) (lo : 1646 ≤ i) (hi : i ≤ 1655) : Row i := by
  interval_cases i
  · exact ⟨5, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨53, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨11, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1656 (i : ℕ) (lo : 1656 ≤ i) (hi : i ≤ 1665) : Row i := by
  interval_cases i
  · exact ⟨13, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨9, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1666 (i : ℕ) (lo : 1666 ≤ i) (hi : i ≤ 1675) : Row i := by
  interval_cases i
  · exact ⟨3, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨35, by norm_num⟩
  · exact ⟨75, by norm_num⟩
  · exact ⟨25, by norm_num⟩
  · exact ⟨1, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1676 (i : ℕ) (lo : 1676 ≤ i) (hi : i ≤ 1685) : Row i := by
  interval_cases i
  · exact ⟨13, by norm_num⟩
  · exact ⟨55, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨27, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨17, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨19, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨7, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1686 (i : ℕ) (lo : 1686 ≤ i) (hi : i ≤ 1695) : Row i := by
  interval_cases i
  · exact ⟨5, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨21, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨23, by norm_num⟩
  · exact ⟨17, by norm_num⟩
  · exact ⟨29, by norm_num⟩
  · exact ⟨15, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨1, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1696 (i : ℕ) (lo : 1696 ≤ i) (hi : i ≤ 1705) : Row i := by
  interval_cases i
  · exact ⟨27, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨19, by norm_num⟩
  · exact ⟨23, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨9, by norm_num⟩
  · exact ⟨17, by norm_num⟩
  · exact ⟨9, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1706 (i : ℕ) (lo : 1706 ≤ i) (hi : i ≤ 1715) : Row i := by
  interval_cases i
  · exact ⟨27, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨17, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨15, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨13, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1716 (i : ℕ) (lo : 1716 ≤ i) (hi : i ≤ 1725) : Row i := by
  interval_cases i
  · exact ⟨23, by norm_num⟩
  · exact ⟨25, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨65, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨23, by norm_num⟩
  · exact ⟨19, by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 1576 ≤ i) (hi : i ≤ 1725) : Row i := by
  by_cases hb1576 : i ≤ 1585
  · exact cases1576 i (by omega) hb1576
  by_cases hb1586 : i ≤ 1595
  · exact cases1586 i (by omega) hb1586
  by_cases hb1596 : i ≤ 1605
  · exact cases1596 i (by omega) hb1596
  by_cases hb1606 : i ≤ 1615
  · exact cases1606 i (by omega) hb1606
  by_cases hb1616 : i ≤ 1625
  · exact cases1616 i (by omega) hb1616
  by_cases hb1626 : i ≤ 1635
  · exact cases1626 i (by omega) hb1626
  by_cases hb1636 : i ≤ 1645
  · exact cases1636 i (by omega) hb1636
  by_cases hb1646 : i ≤ 1655
  · exact cases1646 i (by omega) hb1646
  by_cases hb1656 : i ≤ 1665
  · exact cases1656 i (by omega) hb1656
  by_cases hb1666 : i ≤ 1675
  · exact cases1666 i (by omega) hb1666
  by_cases hb1676 : i ≤ 1685
  · exact cases1676 i (by omega) hb1676
  by_cases hb1686 : i ≤ 1695
  · exact cases1686 i (by omega) hb1686
  by_cases hb1696 : i ≤ 1705
  · exact cases1696 i (by omega) hb1696
  by_cases hb1706 : i ≤ 1715
  · exact cases1706 i (by omega) hb1706
  exact cases1716 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a057368_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi he _
  obtain ⟨i, rfl⟩ := he
  rw [← two_mul]
  exact allCases i (by omega) (by omega)
