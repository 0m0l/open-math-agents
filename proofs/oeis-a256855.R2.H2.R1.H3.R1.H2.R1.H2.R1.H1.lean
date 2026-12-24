import OMAReductions.R_oeis_a256855_R2_H2_R1_H3_R1_H2_R1_H2_R1

-- The third variable is an integer and may be negative.
private abbrev Row (i : ℕ) : Prop :=
  ∃ x y : ℕ, ∃ z : ℤ, (i : ℤ) = (x : ℤ)*(3*x+1)/2 + 3*(y : ℤ)*(3*y+1)/2 + z*(3*z+1)/2

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1451 (i : ℕ) (lo : 1451 ≤ i) (hi : i ≤ 1465) : Row i := by
  interval_cases i
  · exact ⟨25, 6, -15, by decide +kernel⟩
  · exact ⟨29, 6, -2, by decide +kernel⟩
  · exact ⟨29, 5, 6, by decide +kernel⟩
  · exact ⟨29, 6, 2, by decide +kernel⟩
  · exact ⟨30, 4, -3, by decide +kernel⟩
  · exact ⟨30, 2, -7, by decide +kernel⟩
  · exact ⟨31, 0, 0, by decide +kernel⟩
  · exact ⟨31, 0, -1, by decide +kernel⟩
  · exact ⟨31, 0, 1, by decide +kernel⟩
  · exact ⟨25, 8, -12, by decide +kernel⟩
  · exact ⟨30, 3, -6, by decide +kernel⟩
  · exact ⟨31, 0, -2, by decide +kernel⟩
  · exact ⟨31, 1, 0, by decide +kernel⟩
  · exact ⟨31, 1, -1, by decide +kernel⟩
  · exact ⟨31, 1, 1, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1466 (i : ℕ) (lo : 1466 ≤ i) (hi : i ≤ 1480) : Row i := by
  interval_cases i
  · exact ⟨29, 5, -7, by decide +kernel⟩
  · exact ⟨30, 3, 6, by decide +kernel⟩
  · exact ⟨31, 1, -2, by decide +kernel⟩
  · exact ⟨31, 0, -3, by decide +kernel⟩
  · exact ⟨31, 1, 2, by decide +kernel⟩
  · exact ⟨30, 1, 8, by decide +kernel⟩
  · exact ⟨31, 0, 3, by decide +kernel⟩
  · exact ⟨29, 6, 4, by decide +kernel⟩
  · exact ⟨27, 5, -13, by decide +kernel⟩
  · exact ⟨31, 1, -3, by decide +kernel⟩
  · exact ⟨29, 3, 10, by decide +kernel⟩
  · exact ⟨28, 0, -14, by decide +kernel⟩
  · exact ⟨31, 2, 0, by decide +kernel⟩
  · exact ⟨31, 2, -1, by decide +kernel⟩
  · exact ⟨31, 2, 1, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1481 (i : ℕ) (lo : 1481 ≤ i) (hi : i ≤ 1495) : Row i := by
  interval_cases i
  · exact ⟨26, 4, -16, by decide +kernel⟩
  · exact ⟨30, 0, -9, by decide +kernel⟩
  · exact ⟨31, 2, -2, by decide +kernel⟩
  · exact ⟨29, 2, 11, by decide +kernel⟩
  · exact ⟨31, 2, 2, by decide +kernel⟩
  · exact ⟨30, 5, -1, by decide +kernel⟩
  · exact ⟨30, 5, 1, by decide +kernel⟩
  · exact ⟨30, 1, -9, by decide +kernel⟩
  · exact ⟨31, 1, 4, by decide +kernel⟩
  · exact ⟨31, 2, -3, by decide +kernel⟩
  · exact ⟨30, 0, 9, by decide +kernel⟩
  · exact ⟨31, 0, -5, by decide +kernel⟩
  · exact ⟨31, 2, 3, by decide +kernel⟩
  · exact ⟨30, 4, -6, by decide +kernel⟩
  · exact ⟨28, 8, -2, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1496 (i : ℕ) (lo : 1496 ≤ i) (hi : i ≤ 1510) : Row i := by
  interval_cases i
  · exact ⟨29, 5, 8, by decide +kernel⟩
  · exact ⟨31, 0, 5, by decide +kernel⟩
  · exact ⟨31, 1, -5, by decide +kernel⟩
  · exact ⟨29, 4, -10, by decide +kernel⟩
  · exact ⟨31, 2, -4, by decide +kernel⟩
  · exact ⟨25, 0, 19, by decide +kernel⟩
  · exact ⟨31, 3, 0, by decide +kernel⟩
  · exact ⟨31, 3, -1, by decide +kernel⟩
  · exact ⟨31, 3, 1, by decide +kernel⟩
  · exact ⟨28, 8, 3, by decide +kernel⟩
  · exact ⟨28, 6, -10, by decide +kernel⟩
  · exact ⟨31, 3, -2, by decide +kernel⟩
  · exact ⟨31, 0, -6, by decide +kernel⟩
  · exact ⟨31, 3, 2, by decide +kernel⟩
  · exact ⟨30, 3, 8, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1511 (i : ℕ) (lo : 1511 ≤ i) (hi : i ≤ 1525) : Row i := by
  interval_cases i
  · exact ⟨30, 5, 4, by decide +kernel⟩
  · exact ⟨30, 2, 9, by decide +kernel⟩
  · exact ⟨31, 2, -5, by decide +kernel⟩
  · exact ⟨31, 3, -3, by decide +kernel⟩
  · exact ⟨28, 4, -13, by decide +kernel⟩
  · exact ⟨30, 1, -10, by decide +kernel⟩
  · exact ⟨31, 3, 3, by decide +kernel⟩
  · exact ⟨31, 2, 5, by decide +kernel⟩
  · exact ⟨29, 7, -3, by decide +kernel⟩
  · exact ⟨31, 1, 6, by decide +kernel⟩
  · exact ⟨28, 7, 8, by decide +kernel⟩
  · exact ⟨29, 7, 3, by decide +kernel⟩
  · exact ⟨29, 0, -13, by decide +kernel⟩
  · exact ⟨31, 3, -4, by decide +kernel⟩
  · exact ⟨30, 5, 5, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1526 (i : ℕ) (lo : 1526 ≤ i) (hi : i ≤ 1540) : Row i := by
  interval_cases i
  · exact ⟨30, 1, 10, by decide +kernel⟩
  · exact ⟨31, 0, -7, by decide +kernel⟩
  · exact ⟨31, 3, 4, by decide +kernel⟩
  · exact ⟨31, 2, -6, by decide +kernel⟩
  · exact ⟨29, 4, -11, by decide +kernel⟩
  · exact ⟨30, 2, -10, by decide +kernel⟩
  · exact ⟨28, 5, 12, by decide +kernel⟩
  · exact ⟨31, 1, -7, by decide +kernel⟩
  · exact ⟨31, 0, 7, by decide +kernel⟩
  · exact ⟨31, 4, 0, by decide +kernel⟩
  · exact ⟨31, 4, -1, by decide +kernel⟩
  · exact ⟨31, 4, 1, by decide +kernel⟩
  · exact ⟨30, 6, 1, by decide +kernel⟩
  · exact ⟨29, 6, -8, by decide +kernel⟩
  · exact ⟨31, 4, -2, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1541 (i : ℕ) (lo : 1541 ≤ i) (hi : i ≤ 1555) : Row i := by
  interval_cases i
  · exact ⟨30, 6, -2, by decide +kernel⟩
  · exact ⟨31, 4, 2, by decide +kernel⟩
  · exact ⟨30, 6, 2, by decide +kernel⟩
  · exact ⟨29, 2, -13, by decide +kernel⟩
  · exact ⟨26, 7, -14, by decide +kernel⟩
  · exact ⟨25, 11, -5, by decide +kernel⟩
  · exact ⟨31, 4, -3, by decide +kernel⟩
  · exact ⟨31, 2, -7, by decide +kernel⟩
  · exact ⟨31, 0, -8, by decide +kernel⟩
  · exact ⟨31, 4, 3, by decide +kernel⟩
  · exact ⟨30, 6, 3, by decide +kernel⟩
  · exact ⟨32, 0, 0, by decide +kernel⟩
  · exact ⟨32, 0, -1, by decide +kernel⟩
  · exact ⟨32, 0, 1, by decide +kernel⟩
  · exact ⟨31, 2, 7, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1556 (i : ℕ) (lo : 1556 ≤ i) (hi : i ≤ 1570) : Row i := by
  interval_cases i
  · exact ⟨28, 2, 15, by decide +kernel⟩
  · exact ⟨32, 0, -2, by decide +kernel⟩
  · exact ⟨32, 1, 0, by decide +kernel⟩
  · exact ⟨32, 1, -1, by decide +kernel⟩
  · exact ⟨32, 1, 1, by decide +kernel⟩
  · exact ⟨31, 4, 4, by decide +kernel⟩
  · exact ⟨30, 6, 4, by decide +kernel⟩
  · exact ⟨32, 1, -2, by decide +kernel⟩
  · exact ⟨32, 0, -3, by decide +kernel⟩
  · exact ⟨32, 1, 2, by decide +kernel⟩
  · exact ⟨28, 7, -10, by decide +kernel⟩
  · exact ⟨32, 0, 3, by decide +kernel⟩
  · exact ⟨29, 3, -13, by decide +kernel⟩
  · exact ⟨30, 4, 9, by decide +kernel⟩
  · exact ⟨32, 1, -3, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1571 (i : ℕ) (lo : 1571 ≤ i) (hi : i ≤ 1585) : Row i := by
  interval_cases i
  · exact ⟨30, 6, -5, by decide +kernel⟩
  · exact ⟨31, 3, -7, by decide +kernel⟩
  · exact ⟨32, 2, 0, by decide +kernel⟩
  · exact ⟨32, 2, -1, by decide +kernel⟩
  · exact ⟨32, 2, 1, by decide +kernel⟩
  · exact ⟨30, 6, 5, by decide +kernel⟩
  · exact ⟨31, 5, 0, by decide +kernel⟩
  · exact ⟨32, 2, -2, by decide +kernel⟩
  · exact ⟨31, 5, 1, by decide +kernel⟩
  · exact ⟨32, 2, 2, by decide +kernel⟩
  · exact ⟨30, 1, -12, by decide +kernel⟩
  · exact ⟨31, 5, -2, by decide +kernel⟩
  · exact ⟨31, 0, 9, by decide +kernel⟩
  · exact ⟨32, 1, 4, by decide +kernel⟩
  · exact ⟨32, 2, -3, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1586 (i : ℕ) (lo : 1586 ≤ i) (hi : i ≤ 1600) : Row i := by
  interval_cases i
  · exact ⟨31, 4, -6, by decide +kernel⟩
  · exact ⟨32, 0, -5, by decide +kernel⟩
  · exact ⟨32, 2, 3, by decide +kernel⟩
  · exact ⟨31, 5, -3, by decide +kernel⟩
  · exact ⟨28, 9, -4, by decide +kernel⟩
  · exact ⟨29, 8, 3, by decide +kernel⟩
  · exact ⟨32, 0, 5, by decide +kernel⟩
  · exact ⟨32, 1, -5, by decide +kernel⟩
  · exact ⟨31, 3, -8, by decide +kernel⟩
  · exact ⟨32, 2, -4, by decide +kernel⟩
  · exact ⟨30, 7, 0, by decide +kernel⟩
  · exact ⟨32, 3, 0, by decide +kernel⟩
  · exact ⟨32, 3, -1, by decide +kernel⟩
  · exact ⟨32, 3, 1, by decide +kernel⟩
  · exact ⟨26, 11, -3, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1601 (i : ℕ) (lo : 1601 ≤ i) (hi : i ≤ 1615) : Row i := by
  interval_cases i
  · exact ⟨30, 7, -2, by decide +kernel⟩
  · exact ⟨32, 3, -2, by decide +kernel⟩
  · exact ⟨32, 0, -6, by decide +kernel⟩
  · exact ⟨32, 3, 2, by decide +kernel⟩
  · exact ⟨31, 4, -7, by decide +kernel⟩
  · exact ⟨30, 6, -7, by decide +kernel⟩
  · exact ⟨29, 7, 8, by decide +kernel⟩
  · exact ⟨32, 2, -5, by decide +kernel⟩
  · exact ⟨32, 3, -3, by decide +kernel⟩
  · exact ⟨27, 4, -17, by decide +kernel⟩
  · exact ⟨30, 7, 3, by decide +kernel⟩
  · exact ⟨32, 3, 3, by decide +kernel⟩
  · exact ⟨32, 2, 5, by decide +kernel⟩
  · exact ⟨29, 4, 13, by decide +kernel⟩
  · exact ⟨32, 1, 6, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1616 (i : ℕ) (lo : 1616 ≤ i) (hi : i ≤ 1630) : Row i := by
  interval_cases i
  · exact ⟨29, 8, 5, by decide +kernel⟩
  · exact ⟨31, 5, 5, by decide +kernel⟩
  · exact ⟨31, 1, 10, by decide +kernel⟩
  · exact ⟨32, 3, -4, by decide +kernel⟩
  · exact ⟨30, 3, -12, by decide +kernel⟩
  · exact ⟨29, 0, 15, by decide +kernel⟩
  · exact ⟨32, 0, -7, by decide +kernel⟩
  · exact ⟨32, 3, 4, by decide +kernel⟩
  · exact ⟨32, 2, -6, by decide +kernel⟩
  · exact ⟨30, 0, 13, by decide +kernel⟩
  · exact ⟨25, 8, -16, by decide +kernel⟩
  · exact ⟨31, 4, -8, by decide +kernel⟩
  · exact ⟨32, 1, -7, by decide +kernel⟩
  · exact ⟨32, 0, 7, by decide +kernel⟩
  · exact ⟨32, 4, 0, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1631 (i : ℕ) (lo : 1631 ≤ i) (hi : i ≤ 1645) : Row i := by
  interval_cases i
  · exact ⟨32, 4, -1, by decide +kernel⟩
  · exact ⟨32, 4, 1, by decide +kernel⟩
  · exact ⟨31, 6, -2, by decide +kernel⟩
  · exact ⟨31, 5, 6, by decide +kernel⟩
  · exact ⟨32, 4, -2, by decide +kernel⟩
  · exact ⟨30, 7, 5, by decide +kernel⟩
  · exact ⟨32, 4, 2, by decide +kernel⟩
  · exact ⟨28, 9, -7, by decide +kernel⟩
  · exact ⟨31, 1, -11, by decide +kernel⟩
  · exact ⟨31, 6, -3, by decide +kernel⟩
  · exact ⟨29, 4, -14, by decide +kernel⟩
  · exact ⟨32, 4, -3, by decide +kernel⟩
  · exact ⟨32, 2, -7, by decide +kernel⟩
  · exact ⟨32, 0, -8, by decide +kernel⟩
  · exact ⟨32, 4, 3, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1646 (i : ℕ) (lo : 1646 ≤ i) (hi : i ≤ 1660) : Row i := by
  interval_cases i
  · exact ⟨30, 2, 13, by decide +kernel⟩
  · exact ⟨31, 5, -7, by decide +kernel⟩
  · exact ⟨32, 3, -6, by decide +kernel⟩
  · exact ⟨27, 10, 7, by decide +kernel⟩
  · exact ⟨33, 0, 0, by decide +kernel⟩
  · exact ⟨33, 0, -1, by decide +kernel⟩
  · exact ⟨33, 0, 1, by decide +kernel⟩
  · exact ⟨30, 7, 6, by decide +kernel⟩
  · exact ⟨32, 3, 6, by decide +kernel⟩
  · exact ⟨33, 0, -2, by decide +kernel⟩
  · exact ⟨33, 1, 0, by decide +kernel⟩
  · exact ⟨33, 1, -1, by decide +kernel⟩
  · exact ⟨33, 1, 1, by decide +kernel⟩
  · exact ⟨29, 9, -2, by decide +kernel⟩
  · exact ⟨28, 10, -2, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1661 (i : ℕ) (lo : 1661 ≤ i) (hi : i ≤ 1675) : Row i := by
  interval_cases i
  · exact ⟨33, 1, -2, by decide +kernel⟩
  · exact ⟨33, 0, -3, by decide +kernel⟩
  · exact ⟨33, 1, 2, by decide +kernel⟩
  · exact ⟨27, 10, -8, by decide +kernel⟩
  · exact ⟨33, 0, 3, by decide +kernel⟩
  · exact ⟨30, 8, -1, by decide +kernel⟩
  · exact ⟨32, 3, -7, by decide +kernel⟩
  · exact ⟨33, 1, -3, by decide +kernel⟩
  · exact ⟨32, 0, -9, by decide +kernel⟩
  · exact ⟨32, 4, 5, by decide +kernel⟩
  · exact ⟨33, 2, 0, by decide +kernel⟩
  · exact ⟨33, 2, -1, by decide +kernel⟩
  · exact ⟨33, 2, 1, by decide +kernel⟩
  · exact ⟨32, 5, 1, by decide +kernel⟩
  · exact ⟨32, 1, -9, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1676 (i : ℕ) (lo : 1676 ≤ i) (hi : i ≤ 1690) : Row i := by
  interval_cases i
  · exact ⟨33, 2, -2, by decide +kernel⟩
  · exact ⟨32, 5, -2, by decide +kernel⟩
  · exact ⟨33, 2, 2, by decide +kernel⟩
  · exact ⟨32, 5, 2, by decide +kernel⟩
  · exact ⟨31, 4, -10, by decide +kernel⟩
  · exact ⟨32, 4, -6, by decide +kernel⟩
  · exact ⟨33, 1, 4, by decide +kernel⟩
  · exact ⟨33, 2, -3, by decide +kernel⟩
  · exact ⟨32, 5, -3, by decide +kernel⟩
  · exact ⟨33, 0, -5, by decide +kernel⟩
  · exact ⟨33, 2, 3, by decide +kernel⟩
  · exact ⟨32, 5, 3, by decide +kernel⟩
  · exact ⟨31, 7, 0, by decide +kernel⟩
  · exact ⟨32, 3, -8, by decide +kernel⟩
  · exact ⟨33, 0, 5, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1691 (i : ℕ) (lo : 1691 ≤ i) (hi : i ≤ 1705) : Row i := by
  interval_cases i
  · exact ⟨33, 1, -5, by decide +kernel⟩
  · exact ⟨26, 9, -14, by decide +kernel⟩
  · exact ⟨33, 2, -4, by decide +kernel⟩
  · exact ⟨32, 5, -4, by decide +kernel⟩
  · exact ⟨33, 3, 0, by decide +kernel⟩
  · exact ⟨33, 3, -1, by decide +kernel⟩
  · exact ⟨33, 3, 1, by decide +kernel⟩
  · exact ⟨32, 5, 4, by decide +kernel⟩
  · exact ⟨32, 2, 9, by decide +kernel⟩
  · exact ⟨33, 3, -2, by decide +kernel⟩
  · exact ⟨33, 0, -6, by decide +kernel⟩
  · exact ⟨33, 3, 2, by decide +kernel⟩
  · exact ⟨32, 1, -10, by decide +kernel⟩
  · exact ⟨31, 0, -13, by decide +kernel⟩
  · exact ⟨31, 6, 7, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1706 (i : ℕ) (lo : 1706 ≤ i) (hi : i ≤ 1720) : Row i := by
  interval_cases i
  · exact ⟨33, 2, -5, by decide +kernel⟩
  · exact ⟨33, 3, -3, by decide +kernel⟩
  · exact ⟨28, 7, -14, by decide +kernel⟩
  · exact ⟨23, 14, -1, by decide +kernel⟩
  · exact ⟨33, 3, 3, by decide +kernel⟩
  · exact ⟨33, 2, 5, by decide +kernel⟩
  · exact ⟨32, 5, 5, by decide +kernel⟩
  · exact ⟨33, 1, 6, by decide +kernel⟩
  · exact ⟨32, 3, -9, by decide +kernel⟩
  · exact ⟨26, 12, -4, by decide +kernel⟩
  · exact ⟨30, 8, -6, by decide +kernel⟩
  · exact ⟨33, 3, -4, by decide +kernel⟩
  · exact ⟨32, 2, -10, by decide +kernel⟩
  · exact ⟨27, 11, -6, by decide +kernel⟩
  · exact ⟨33, 0, -7, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1721 (i : ℕ) (lo : 1721 ≤ i) (hi : i ≤ 1735) : Row i := by
  interval_cases i
  · exact ⟨33, 3, 4, by decide +kernel⟩
  · exact ⟨33, 2, -6, by decide +kernel⟩
  · exact ⟨32, 6, 0, by decide +kernel⟩
  · exact ⟨32, 6, -1, by decide +kernel⟩
  · exact ⟨32, 6, 1, by decide +kernel⟩
  · exact ⟨33, 1, -7, by decide +kernel⟩
  · exact ⟨33, 0, 7, by decide +kernel⟩
  · exact ⟨33, 4, 0, by decide +kernel⟩
  · exact ⟨33, 4, -1, by decide +kernel⟩
  · exact ⟨33, 4, 1, by decide +kernel⟩
  · exact ⟨30, 2, 15, by decide +kernel⟩
  · exact ⟨31, 5, 10, by decide +kernel⟩
  · exact ⟨33, 4, -2, by decide +kernel⟩
  · exact ⟨32, 1, -11, by decide +kernel⟩
  · exact ⟨33, 4, 2, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1736 (i : ℕ) (lo : 1736 ≤ i) (hi : i ≤ 1750) : Row i := by
  interval_cases i
  · exact ⟨27, 4, 19, by decide +kernel⟩
  · exact ⟨28, 8, -13, by decide +kernel⟩
  · exact ⟨32, 6, 3, by decide +kernel⟩
  · exact ⟨32, 0, 11, by decide +kernel⟩
  · exact ⟨33, 4, -3, by decide +kernel⟩
  · exact ⟨33, 2, -7, by decide +kernel⟩
  · exact ⟨33, 0, -8, by decide +kernel⟩
  · exact ⟨33, 4, 3, by decide +kernel⟩
  · exact ⟨31, 0, -14, by decide +kernel⟩
  · exact ⟨32, 6, -4, by decide +kernel⟩
  · exact ⟨33, 3, -6, by decide +kernel⟩
  · exact ⟨32, 4, -9, by decide +kernel⟩
  · exact ⟨33, 2, 7, by decide +kernel⟩
  · exact ⟨32, 6, 4, by decide +kernel⟩
  · exact ⟨33, 4, -4, by decide +kernel⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 1451 ≤ i) (hi : i ≤ 1750) : Row i := by
  by_cases hb1451 : i ≤ 1465
  · exact cases1451 i (by omega) hb1451
  by_cases hb1466 : i ≤ 1480
  · exact cases1466 i (by omega) hb1466
  by_cases hb1481 : i ≤ 1495
  · exact cases1481 i (by omega) hb1481
  by_cases hb1496 : i ≤ 1510
  · exact cases1496 i (by omega) hb1496
  by_cases hb1511 : i ≤ 1525
  · exact cases1511 i (by omega) hb1511
  by_cases hb1526 : i ≤ 1540
  · exact cases1526 i (by omega) hb1526
  by_cases hb1541 : i ≤ 1555
  · exact cases1541 i (by omega) hb1541
  by_cases hb1556 : i ≤ 1570
  · exact cases1556 i (by omega) hb1556
  by_cases hb1571 : i ≤ 1585
  · exact cases1571 i (by omega) hb1571
  by_cases hb1586 : i ≤ 1600
  · exact cases1586 i (by omega) hb1586
  by_cases hb1601 : i ≤ 1615
  · exact cases1601 i (by omega) hb1601
  by_cases hb1616 : i ≤ 1630
  · exact cases1616 i (by omega) hb1616
  by_cases hb1631 : i ≤ 1645
  · exact cases1631 i (by omega) hb1631
  by_cases hb1646 : i ≤ 1660
  · exact cases1646 i (by omega) hb1646
  by_cases hb1661 : i ≤ 1675
  · exact cases1661 i (by omega) hb1661
  by_cases hb1676 : i ≤ 1690
  · exact cases1676 i (by omega) hb1676
  by_cases hb1691 : i ≤ 1705
  · exact cases1691 i (by omega) hb1691
  by_cases hb1706 : i ≤ 1720
  · exact cases1706 i (by omega) hb1706
  by_cases hb1721 : i ≤ 1735
  · exact cases1721 i (by omega) hb1721
  exact cases1736 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a256855_R2_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi
  exact allCases n (by omega) hhi
