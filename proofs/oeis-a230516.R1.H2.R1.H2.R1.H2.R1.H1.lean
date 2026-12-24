import OMAReductions.R_oeis_a230516_R1_H2_R1_H2_R1_H2_R1

-- Choose the three twin-pair indices in nondecreasing order.
private abbrev Row (i : ℕ) : Prop :=
  ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a+b+c=i ∧ OMA.S_oeis_a230516.IsTwinPair a ∧ OMA.S_oeis_a230516.IsTwinPair b ∧ OMA.S_oeis_a230516.IsTwinPair c

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1501 (i : ℕ) (lo : 1501 ≤ i) (hi : i ≤ 1506) : Row i := by
  interval_cases i
  · exact ⟨2, 5, 1494, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 6, 1494, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 206, 1295, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 8, 1494, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 138, 1365, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 209, 1295, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1507 (i : ℕ) (lo : 1507 ≤ i) (hi : i ≤ 1512) : Row i := by
  interval_cases i
  · exact ⟨2, 141, 1364, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 141, 1365, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 164, 1343, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 378, 1130, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 15, 1494, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 89, 1421, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1513 (i : ℕ) (lo : 1513 ≤ i) (hi : i ≤ 1518) : Row i := by
  interval_cases i
  · exact ⟨2, 131, 1380, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨3, 131, 1380, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 218, 1295, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 20, 1494, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 21, 1494, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 500, 1016, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1519 (i : ℕ) (lo : 1519 ≤ i) (hi : i ≤ 1524) : Row i := by
  interval_cases i
  · exact ⟨2, 153, 1364, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 24, 1494, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 155, 1364, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 155, 1365, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 141, 1380, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 101, 1421, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1525 (i : ℕ) (lo : 1525 ≤ i) (hi : i ≤ 1530) : Row i := by
  interval_cases i
  · exact ⟨2, 215, 1308, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨3, 215, 1308, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 395, 1130, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 218, 1308, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 378, 1149, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 2, 1526, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1531 (i : ℕ) (lo : 1531 ≤ i) (hi : i ≤ 1536) : Row i := by
  interval_cases i
  · exact ⟨2, 3, 1526, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨3, 3, 1526, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 2, 1529, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 3, 1529, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 153, 1380, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 5, 1529, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1537 (i : ℕ) (lo : 1537 ≤ i) (hi : i ≤ 1542) : Row i := by
  interval_cases i
  · exact ⟨2, 6, 1529, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨3, 6, 1529, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 8, 1529, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨3, 8, 1529, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 231, 1308, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 176, 1364, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1543 (i : ℕ) (lo : 1543 ≤ i) (hi : i ≤ 1548) : Row i := by
  interval_cases i
  · exact ⟨2, 15, 1526, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨3, 15, 1526, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨5, 176, 1364, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 15, 1529, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 720, 825, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 20, 1526, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1549 (i : ℕ) (lo : 1549 ≤ i) (hi : i ≤ 1554) : Row i := by
  interval_cases i
  · exact ⟨2, 21, 1526, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 54, 1494, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 20, 1529, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 2, 1548, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 3, 1548, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 131, 1421, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1555 (i : ℕ) (lo : 1555 ≤ i) (hi : i ≤ 1560) : Row i := by
  interval_cases i
  · exact ⟨2, 5, 1548, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 6, 1548, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨3, 6, 1548, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 8, 1548, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨3, 8, 1548, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 215, 1343, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1561 (i : ℕ) (lo : 1561 ≤ i) (hi : i ≤ 1566) : Row i := by
  interval_cases i
  · exact ⟨2, 138, 1421, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 66, 1494, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 218, 1343, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 141, 1421, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 15, 1548, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 38, 1526, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1567 (i : ℕ) (lo : 1567 ≤ i) (hi : i ≤ 1572) : Row i := by
  interval_cases i
  · exact ⟨3, 38, 1526, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨5, 15, 1548, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 38, 1529, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 2, 1566, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 3, 1566, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 41, 1529, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1573 (i : ℕ) (lo : 1573 ≤ i) (hi : i ≤ 1578) : Row i := by
  interval_cases i
  · exact ⟨2, 5, 1566, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 6, 1566, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 209, 1364, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 8, 1566, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨3, 8, 1566, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 50, 1526, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1579 (i : ℕ) (lo : 1579 ≤ i) (hi : i ≤ 1584) : Row i := by
  interval_cases i
  · exact ⟨3, 50, 1526, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 378, 1200, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 50, 1529, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 54, 1526, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 15, 1566, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 218, 1364, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1585 (i : ℕ) (lo : 1585 ≤ i) (hi : i ≤ 1590) : Row i := by
  interval_cases i
  · exact ⟨2, 54, 1529, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨3, 54, 1529, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 59, 1526, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 20, 1566, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 21, 1566, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 59, 1529, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1591 (i : ℕ) (lo : 1591 ≤ i) (hi : i ≤ 1596) : Row i := by
  interval_cases i
  · exact ⟨2, 41, 1548, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 24, 1566, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨3, 24, 1566, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 2, 1590, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 3, 1590, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 644, 950, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1597 (i : ℕ) (lo : 1597 ≤ i) (hi : i ≤ 1602) : Row i := by
  interval_cases i
  · exact ⟨2, 5, 1590, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 6, 1590, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 176, 1421, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 8, 1590, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨3, 8, 1590, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 236, 1364, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1603 (i : ℕ) (lo : 1603 ≤ i) (hi : i ≤ 1608) : Row i := by
  interval_cases i
  · exact ⟨2, 236, 1365, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 54, 1548, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨3, 54, 1548, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 38, 1566, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 15, 1590, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨3, 15, 1590, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1609 (i : ℕ) (lo : 1609 ≤ i) (hi : i ≤ 1614) : Row i := by
  interval_cases i
  · exact ⟨2, 41, 1566, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨3, 41, 1566, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 188, 1421, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 20, 1590, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 21, 1590, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨3, 21, 1590, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1615 (i : ℕ) (lo : 1615 ≤ i) (hi : i ≤ 1620) : Row i := by
  interval_cases i
  · exact ⟨5, 20, 1590, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 24, 1590, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 89, 1526, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 50, 1566, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 309, 1308, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 89, 1529, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1621 (i : ℕ) (lo : 1621 ≤ i) (hi : i ≤ 1626) : Row i := by
  interval_cases i
  · exact ⟨3, 89, 1529, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 54, 1566, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨3, 54, 1566, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 314, 1308, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 798, 825, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 203, 1421, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1627 (i : ℕ) (lo : 1627 ≤ i) (hi : i ≤ 1632) : Row i := by
  interval_cases i
  · exact ⟨2, 59, 1566, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 246, 1380, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 101, 1526, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 38, 1590, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨3, 38, 1590, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 101, 1529, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1633 (i : ℕ) (lo : 1633 ≤ i) (hi : i ≤ 1638) : Row i := by
  interval_cases i
  · exact ⟨2, 41, 1590, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 66, 1566, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 290, 1343, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨3, 290, 1343, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 141, 1494, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 215, 1421, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1639 (i : ℕ) (lo : 1639 ≤ i) (hi : i ≤ 1644) : Row i := by
  interval_cases i
  · exact ⟨2, 89, 1548, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 378, 1260, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 218, 1421, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 50, 1590, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨3, 50, 1590, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 668, 974, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1645 (i : ℕ) (lo : 1645 ≤ i) (hi : i ≤ 1650) : Row i := by
  interval_cases i
  · exact ⟨2, 728, 915, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 54, 1590, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 644, 1001, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 351, 1295, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 153, 1494, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 455, 1193, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1651 (i : ℕ) (lo : 1651 ≤ i) (hi : i ≤ 1656) : Row i := by
  interval_cases i
  · exact ⟨2, 59, 1590, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 825, 825, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 761, 890, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 231, 1421, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 288, 1365, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 290, 1364, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1657 (i : ℕ) (lo : 1657 ≤ i) (hi : i ≤ 1662) : Row i := by
  interval_cases i
  · exact ⟨2, 89, 1566, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 66, 1590, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 131, 1526, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 164, 1494, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 351, 1308, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 131, 1529, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1663 (i : ℕ) (lo : 1663 ≤ i) (hi : i ≤ 1668) : Row i := by
  interval_cases i
  · exact ⟨2, 2, 1659, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 3, 1659, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨3, 3, 1659, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 5, 1659, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 6, 1659, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨3, 6, 1659, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1669 (i : ℕ) (lo : 1669 ≤ i) (hi : i ≤ 1674) : Row i := by
  interval_cases i
  · exact ⟨2, 8, 1659, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 288, 1380, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 395, 1274, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 141, 1529, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨3, 141, 1529, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨5, 395, 1274, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1675 (i : ℕ) (lo : 1675 ≤ i) (hi : i ≤ 1680) : Row i := by
  interval_cases i
  · exact ⟨2, 309, 1364, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 15, 1659, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨3, 15, 1659, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 761, 915, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨3, 761, 915, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 314, 1364, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1681 (i : ℕ) (lo : 1681 ≤ i) (hi : i ≤ 1686) : Row i := by
  interval_cases i
  · exact ⟨2, 20, 1659, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 21, 1659, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 155, 1526, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 153, 1529, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 24, 1659, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 155, 1529, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1687 (i : ℕ) (lo : 1687 ≤ i) (hi : i ≤ 1692) : Row i := by
  interval_cases i
  · exact ⟨3, 155, 1529, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 138, 1548, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 686, 1001, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 495, 1193, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 141, 1548, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 164, 1526, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1693 (i : ℕ) (lo : 1693 ≤ i) (hi : i ≤ 1698) : Row i := by
  interval_cases i
  · exact ⟨2, 101, 1590, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨3, 101, 1590, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 164, 1529, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 314, 1380, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 495, 1200, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨3, 495, 1200, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1699 (i : ℕ) (lo : 1699 ≤ i) (hi : i ≤ 1704) : Row i := by
  interval_cases i
  · exact ⟨2, 38, 1659, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨3, 38, 1659, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨6, 495, 1200, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 41, 1659, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 153, 1548, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 176, 1526, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1705 (i : ℕ) (lo : 1705 ≤ i) (hi : i ≤ 1710) : Row i := by
  interval_cases i
  · exact ⟨2, 155, 1548, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 138, 1566, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 176, 1529, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨3, 176, 1529, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 141, 1566, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨3, 141, 1566, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1711 (i : ℕ) (lo : 1711 ≤ i) (hi : i ≤ 1716) : Row i := by
  interval_cases i
  · exact ⟨2, 50, 1659, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨3, 50, 1659, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 290, 1421, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 164, 1548, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 54, 1659, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 188, 1526, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1717 (i : ℕ) (lo : 1717 ≤ i) (hi : i ≤ 1722) : Row i := by
  interval_cases i
  · exact ⟨2, 351, 1364, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 351, 1365, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 188, 1529, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 59, 1659, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 153, 1566, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨3, 153, 1566, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1723 (i : ℕ) (lo : 1723 ≤ i) (hi : i ≤ 1728) : Row i := by
  interval_cases i
  · exact ⟨2, 131, 1590, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 624, 1098, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 530, 1193, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 176, 1548, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 66, 1659, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨3, 66, 1659, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1729 (i : ℕ) (lo : 1729 ≤ i) (hi : i ≤ 1734) : Row i := by
  interval_cases i
  · exact ⟨2, 453, 1274, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 138, 1590, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 203, 1526, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 164, 1566, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 141, 1590, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 203, 1529, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1735 (i : ℕ) (lo : 1735 ≤ i) (hi : i ≤ 1740) : Row i := by
  interval_cases i
  · exact ⟨3, 203, 1529, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨5, 141, 1590, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 206, 1529, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 188, 1548, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨3, 188, 1548, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 209, 1529, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1741 (i : ℕ) (lo : 1741 ≤ i) (hi : i ≤ 1746) : Row i := by
  interval_cases i
  · exact ⟨3, 209, 1529, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 246, 1494, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 215, 1526, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 176, 1566, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 153, 1590, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 215, 1529, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1747 (i : ℕ) (lo : 1747 ≤ i) (hi : i ≤ 1752) : Row i := by
  interval_cases i
  · exact ⟨2, 155, 1590, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨3, 155, 1590, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 218, 1529, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 2, 1746, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 3, 1746, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 455, 1295, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1753 (i : ℕ) (lo : 1753 ≤ i) (hi : i ≤ 1758) : Row i := by
  interval_cases i
  · exact ⟨2, 5, 1746, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 6, 1746, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 560, 1193, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 8, 1746, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 495, 1260, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨3, 495, 1260, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1759 (i : ℕ) (lo : 1759 ≤ i) (hi : i ≤ 1764) : Row i := by
  interval_cases i
  · exact ⟨2, 209, 1548, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 378, 1380, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 395, 1364, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 101, 1659, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 15, 1746, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 236, 1526, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1765 (i : ℕ) (lo : 1765 ≤ i) (hi : i ≤ 1770) : Row i := by
  interval_cases i
  · exact ⟨2, 215, 1548, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 456, 1308, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 236, 1529, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 20, 1746, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 21, 1746, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨3, 21, 1746, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1771 (i : ℕ) (lo : 1771 ≤ i) (hi : i ≤ 1776) : Row i := by
  interval_cases i
  · exact ⟨2, 203, 1566, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 24, 1746, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨3, 24, 1746, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 206, 1566, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 624, 1149, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 500, 1274, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1777 (i : ℕ) (lo : 1777 ≤ i) (hi : i ≤ 1782) : Row i := by
  interval_cases i
  · exact ⟨2, 209, 1566, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨3, 209, 1566, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 761, 1016, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 188, 1590, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 231, 1548, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 890, 890, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1783 (i : ℕ) (lo : 1783 ≤ i) (hi : i ≤ 1788) : Row i := by
  interval_cases i
  · exact ⟨2, 215, 1566, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 288, 1494, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨3, 288, 1494, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 38, 1746, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 405, 1380, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨3, 405, 1380, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1789 (i : ℕ) (lo : 1789 ≤ i) (hi : i ≤ 1794) : Row i := by
  interval_cases i
  · exact ⟨2, 41, 1746, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨3, 41, 1746, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨6, 405, 1380, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 2, 1788, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 3, 1788, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 518, 1274, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1795 (i : ℕ) (lo : 1795 ≤ i) (hi : i ≤ 1800) : Row i := by
  interval_cases i
  · exact ⟨2, 5, 1788, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 6, 1788, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 500, 1295, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 8, 1788, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 138, 1659, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩
  · exact ⟨2, 455, 1343, by norm_num [OMA.S_oeis_a230516.IsTwinPair]⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 1501 ≤ i) (hi : i ≤ 1800) : Row i := by
  by_cases hb1501 : i ≤ 1506
  · exact cases1501 i (by omega) hb1501
  by_cases hb1507 : i ≤ 1512
  · exact cases1507 i (by omega) hb1507
  by_cases hb1513 : i ≤ 1518
  · exact cases1513 i (by omega) hb1513
  by_cases hb1519 : i ≤ 1524
  · exact cases1519 i (by omega) hb1519
  by_cases hb1525 : i ≤ 1530
  · exact cases1525 i (by omega) hb1525
  by_cases hb1531 : i ≤ 1536
  · exact cases1531 i (by omega) hb1531
  by_cases hb1537 : i ≤ 1542
  · exact cases1537 i (by omega) hb1537
  by_cases hb1543 : i ≤ 1548
  · exact cases1543 i (by omega) hb1543
  by_cases hb1549 : i ≤ 1554
  · exact cases1549 i (by omega) hb1549
  by_cases hb1555 : i ≤ 1560
  · exact cases1555 i (by omega) hb1555
  by_cases hb1561 : i ≤ 1566
  · exact cases1561 i (by omega) hb1561
  by_cases hb1567 : i ≤ 1572
  · exact cases1567 i (by omega) hb1567
  by_cases hb1573 : i ≤ 1578
  · exact cases1573 i (by omega) hb1573
  by_cases hb1579 : i ≤ 1584
  · exact cases1579 i (by omega) hb1579
  by_cases hb1585 : i ≤ 1590
  · exact cases1585 i (by omega) hb1585
  by_cases hb1591 : i ≤ 1596
  · exact cases1591 i (by omega) hb1591
  by_cases hb1597 : i ≤ 1602
  · exact cases1597 i (by omega) hb1597
  by_cases hb1603 : i ≤ 1608
  · exact cases1603 i (by omega) hb1603
  by_cases hb1609 : i ≤ 1614
  · exact cases1609 i (by omega) hb1609
  by_cases hb1615 : i ≤ 1620
  · exact cases1615 i (by omega) hb1615
  by_cases hb1621 : i ≤ 1626
  · exact cases1621 i (by omega) hb1621
  by_cases hb1627 : i ≤ 1632
  · exact cases1627 i (by omega) hb1627
  by_cases hb1633 : i ≤ 1638
  · exact cases1633 i (by omega) hb1633
  by_cases hb1639 : i ≤ 1644
  · exact cases1639 i (by omega) hb1639
  by_cases hb1645 : i ≤ 1650
  · exact cases1645 i (by omega) hb1645
  by_cases hb1651 : i ≤ 1656
  · exact cases1651 i (by omega) hb1651
  by_cases hb1657 : i ≤ 1662
  · exact cases1657 i (by omega) hb1657
  by_cases hb1663 : i ≤ 1668
  · exact cases1663 i (by omega) hb1663
  by_cases hb1669 : i ≤ 1674
  · exact cases1669 i (by omega) hb1669
  by_cases hb1675 : i ≤ 1680
  · exact cases1675 i (by omega) hb1675
  by_cases hb1681 : i ≤ 1686
  · exact cases1681 i (by omega) hb1681
  by_cases hb1687 : i ≤ 1692
  · exact cases1687 i (by omega) hb1687
  by_cases hb1693 : i ≤ 1698
  · exact cases1693 i (by omega) hb1693
  by_cases hb1699 : i ≤ 1704
  · exact cases1699 i (by omega) hb1699
  by_cases hb1705 : i ≤ 1710
  · exact cases1705 i (by omega) hb1705
  by_cases hb1711 : i ≤ 1716
  · exact cases1711 i (by omega) hb1711
  by_cases hb1717 : i ≤ 1722
  · exact cases1717 i (by omega) hb1717
  by_cases hb1723 : i ≤ 1728
  · exact cases1723 i (by omega) hb1723
  by_cases hb1729 : i ≤ 1734
  · exact cases1729 i (by omega) hb1729
  by_cases hb1735 : i ≤ 1740
  · exact cases1735 i (by omega) hb1735
  by_cases hb1741 : i ≤ 1746
  · exact cases1741 i (by omega) hb1741
  by_cases hb1747 : i ≤ 1752
  · exact cases1747 i (by omega) hb1747
  by_cases hb1753 : i ≤ 1758
  · exact cases1753 i (by omega) hb1753
  by_cases hb1759 : i ≤ 1764
  · exact cases1759 i (by omega) hb1759
  by_cases hb1765 : i ≤ 1770
  · exact cases1765 i (by omega) hb1765
  by_cases hb1771 : i ≤ 1776
  · exact cases1771 i (by omega) hb1771
  by_cases hb1777 : i ≤ 1782
  · exact cases1777 i (by omega) hb1777
  by_cases hb1783 : i ≤ 1788
  · exact cases1783 i (by omega) hb1783
  by_cases hb1789 : i ≤ 1794
  · exact cases1789 i (by omega) hb1789
  exact cases1795 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a230516_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi
  exact allCases n (by omega) hhi
