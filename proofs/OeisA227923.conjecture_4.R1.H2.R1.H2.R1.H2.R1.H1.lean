import OMAReductions.R_OeisA227923_conjecture_4_R1_H2_R1_H2_R1_H2_R1

-- Explicit witnesses for OeisA227923.conjecture_4.R1.H2.R1.H2.R1.H2.R1.H1.
private abbrev Row (i : ℕ) : Prop :=
  let n := i
  ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1452 (i : ℕ) (lo : 1452 ≤ i) (hi : i ≤ 1466) : Row i := by
  interval_cases i
  · exact ⟨29, 1423, by norm_num⟩
  · exact ⟨4, 1449, by norm_num⟩
  · exact ⟨5, 1449, by norm_num⟩
  · exact ⟨32, 1423, by norm_num⟩
  · exact ⟨7, 1449, by norm_num⟩
  · exact ⟨85, 1372, by norm_num⟩
  · exact ⟨9, 1449, by norm_num⟩
  · exact ⟨2, 1457, by norm_num⟩
  · exact ⟨2, 1458, by norm_num⟩
  · exact ⟨4, 1457, by norm_num⟩
  · exact ⟨4, 1458, by norm_num⟩
  · exact ⟨5, 1458, by norm_num⟩
  · exact ⟨7, 1457, by norm_num⟩
  · exact ⟨7, 1458, by norm_num⟩
  · exact ⟨9, 1457, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1467 (i : ℕ) (lo : 1467 ≤ i) (hi : i ≤ 1481) : Row i := by
  interval_cases i
  · exact ⟨9, 1458, by norm_num⟩
  · exact ⟨19, 1449, by norm_num⟩
  · exact ⟨152, 1317, by norm_num⟩
  · exact ⟨47, 1423, by norm_num⟩
  · exact ⟨14, 1457, by norm_num⟩
  · exact ⟨14, 1458, by norm_num⟩
  · exact ⟨15, 1458, by norm_num⟩
  · exact ⟨2, 1472, by norm_num⟩
  · exact ⟨127, 1348, by norm_num⟩
  · exact ⟨4, 1472, by norm_num⟩
  · exact ⟨5, 1472, by norm_num⟩
  · exact ⟨29, 1449, by norm_num⟩
  · exact ⟨2, 1477, by norm_num⟩
  · exact ⟨22, 1458, by norm_num⟩
  · exact ⟨4, 1477, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1482 (i : ℕ) (lo : 1482 ≤ i) (hi : i ≤ 1496) : Row i := by
  interval_cases i
  · exact ⟨5, 1477, by norm_num⟩
  · exact ⟨39, 1444, by norm_num⟩
  · exact ⟨7, 1477, by norm_num⟩
  · exact ⟨172, 1313, by norm_num⟩
  · exact ⟨9, 1477, by norm_num⟩
  · exact ⟨15, 1472, by norm_num⟩
  · exact ⟨30, 1458, by norm_num⟩
  · exact ⟨32, 1457, by norm_num⟩
  · exact ⟨32, 1458, by norm_num⟩
  · exact ⟨14, 1477, by norm_num⟩
  · exact ⟨15, 1477, by norm_num⟩
  · exact ⟨49, 1444, by norm_num⟩
  · exact ⟨22, 1472, by norm_num⟩
  · exact ⟨72, 1423, by norm_num⟩
  · exact ⟨2, 1494, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1497 (i : ℕ) (lo : 1497 ≤ i) (hi : i ≤ 1511) : Row i := by
  interval_cases i
  · exact ⟨39, 1458, by norm_num⟩
  · exact ⟨4, 1494, by norm_num⟩
  · exact ⟨5, 1494, by norm_num⟩
  · exact ⟨42, 1458, by norm_num⟩
  · exact ⟨7, 1494, by norm_num⟩
  · exact ⟨30, 1472, by norm_num⟩
  · exact ⟨9, 1494, by norm_num⟩
  · exact ⟨32, 1472, by norm_num⟩
  · exact ⟨47, 1458, by norm_num⟩
  · exact ⟨29, 1477, by norm_num⟩
  · exact ⟨30, 1477, by norm_num⟩
  · exact ⟨14, 1494, by norm_num⟩
  · exact ⟨15, 1494, by norm_num⟩
  · exact ⟨247, 1263, by norm_num⟩
  · exact ⟨39, 1472, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1512 (i : ℕ) (lo : 1512 ≤ i) (hi : i ≤ 1526) : Row i := by
  interval_cases i
  · exact ⟨40, 1472, by norm_num⟩
  · exact ⟨19, 1494, by norm_num⟩
  · exact ⟨42, 1472, by norm_num⟩
  · exact ⟨252, 1263, by norm_num⟩
  · exact ⟨22, 1494, by norm_num⟩
  · exact ⟨40, 1477, by norm_num⟩
  · exact ⟨60, 1458, by norm_num⟩
  · exact ⟨42, 1477, by norm_num⟩
  · exact ⟨172, 1348, by norm_num⟩
  · exact ⟨49, 1472, by norm_num⟩
  · exact ⟨99, 1423, by norm_num⟩
  · exact ⟨29, 1494, by norm_num⟩
  · exact ⟨30, 1494, by norm_num⟩
  · exact ⟨152, 1373, by norm_num⟩
  · exact ⟨32, 1494, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1527 (i : ℕ) (lo : 1527 ≤ i) (hi : i ≤ 1541) : Row i := by
  interval_cases i
  · exact ⟨70, 1457, by norm_num⟩
  · exact ⟨70, 1458, by norm_num⟩
  · exact ⟨72, 1457, by norm_num⟩
  · exact ⟨72, 1458, by norm_num⟩
  · exact ⟨74, 1457, by norm_num⟩
  · exact ⟨60, 1472, by norm_num⟩
  · exact ⟨39, 1494, by norm_num⟩
  · exact ⟨40, 1494, by norm_num⟩
  · exact ⟨392, 1143, by norm_num⟩
  · exact ⟨2, 1534, by norm_num⟩
  · exact ⟨60, 1477, by norm_num⟩
  · exact ⟨4, 1534, by norm_num⟩
  · exact ⟨2, 1537, by norm_num⟩
  · exact ⟨82, 1458, by norm_num⟩
  · exact ⟨4, 1537, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1542 (i : ℕ) (lo : 1542 ≤ i) (hi : i ≤ 1556) : Row i := by
  interval_cases i
  · exact ⟨5, 1537, by norm_num⟩
  · exact ⟨9, 1534, by norm_num⟩
  · exact ⟨7, 1537, by norm_num⟩
  · exact ⟨172, 1373, by norm_num⟩
  · exact ⟨9, 1537, by norm_num⟩
  · exact ⟨70, 1477, by norm_num⟩
  · exact ⟨14, 1534, by norm_num⟩
  · exact ⟨15, 1534, by norm_num⟩
  · exact ⟨127, 1423, by norm_num⟩
  · exact ⟨14, 1537, by norm_num⟩
  · exact ⟨15, 1537, by norm_num⟩
  · exact ⟨19, 1534, by norm_num⟩
  · exact ⟨60, 1494, by norm_num⟩
  · exact ⟨242, 1313, by norm_num⟩
  · exact ⟨19, 1537, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1557 (i : ℕ) (lo : 1557 ≤ i) (hi : i ≤ 1571) : Row i := by
  interval_cases i
  · exact ⟨85, 1472, by norm_num⟩
  · exact ⟨109, 1449, by norm_num⟩
  · exact ⟨22, 1537, by norm_num⟩
  · exact ⟨247, 1313, by norm_num⟩
  · exact ⟨392, 1169, by norm_num⟩
  · exact ⟨85, 1477, by norm_num⟩
  · exact ⟨29, 1534, by norm_num⟩
  · exact ⟨2, 1562, by norm_num⟩
  · exact ⟨107, 1458, by norm_num⟩
  · exact ⟨4, 1562, by norm_num⟩
  · exact ⟨5, 1562, by norm_num⟩
  · exact ⟨74, 1494, by norm_num⟩
  · exact ⟨7, 1562, by norm_num⟩
  · exact ⟨267, 1303, by norm_num⟩
  · exact ⟨2, 1569, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1572 (i : ℕ) (lo : 1572 ≤ i) (hi : i ≤ 1586) : Row i := by
  interval_cases i
  · exact ⟨114, 1458, by norm_num⟩
  · exact ⟨4, 1569, by norm_num⟩
  · exact ⟨2, 1572, by norm_num⟩
  · exact ⟨152, 1423, by norm_num⟩
  · exact ⟨4, 1572, by norm_num⟩
  · exact ⟨5, 1572, by norm_num⟩
  · exact ⟨9, 1569, by norm_num⟩
  · exact ⟨2, 1577, by norm_num⟩
  · exact ⟨2, 1578, by norm_num⟩
  · exact ⟨2, 1579, by norm_num⟩
  · exact ⟨4, 1578, by norm_num⟩
  · exact ⟨4, 1579, by norm_num⟩
  · exact ⟨2, 1582, by norm_num⟩
  · exact ⟨7, 1578, by norm_num⟩
  · exact ⟨4, 1582, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1587 (i : ℕ) (lo : 1587 ≤ i) (hi : i ≤ 1601) : Row i := by
  interval_cases i
  · exact ⟨5, 1582, by norm_num⟩
  · exact ⟨9, 1579, by norm_num⟩
  · exact ⟨7, 1582, by norm_num⟩
  · exact ⟨242, 1348, by norm_num⟩
  · exact ⟨2, 1589, by norm_num⟩
  · exact ⟨14, 1578, by norm_num⟩
  · exact ⟨4, 1589, by norm_num⟩
  · exact ⟨5, 1589, by norm_num⟩
  · exact ⟨172, 1423, by norm_num⟩
  · exact ⟨7, 1589, by norm_num⟩
  · exact ⟨15, 1582, by norm_num⟩
  · exact ⟨9, 1589, by norm_num⟩
  · exact ⟨22, 1577, by norm_num⟩
  · exact ⟨22, 1578, by norm_num⟩
  · exact ⟨19, 1582, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1602 (i : ℕ) (lo : 1602 ≤ i) (hi : i ≤ 1616) : Row i := by
  interval_cases i
  · exact ⟨30, 1572, by norm_num⟩
  · exact ⟨14, 1589, by norm_num⟩
  · exact ⟨15, 1589, by norm_num⟩
  · exact ⟨252, 1353, by norm_num⟩
  · exact ⟨2, 1604, by norm_num⟩
  · exact ⟨29, 1578, by norm_num⟩
  · exact ⟨4, 1604, by norm_num⟩
  · exact ⟨5, 1604, by norm_num⟩
  · exact ⟨32, 1578, by norm_num⟩
  · exact ⟨7, 1604, by norm_num⟩
  · exact ⟨30, 1582, by norm_num⟩
  · exact ⟨9, 1604, by norm_num⟩
  · exact ⟨32, 1582, by norm_num⟩
  · exact ⟨242, 1373, by norm_num⟩
  · exact ⟨39, 1577, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1617 (i : ℕ) (lo : 1617 ≤ i) (hi : i ≤ 1631) : Row i := by
  interval_cases i
  · exact ⟨39, 1578, by norm_num⟩
  · exact ⟨14, 1604, by norm_num⟩
  · exact ⟨15, 1604, by norm_num⟩
  · exact ⟨42, 1578, by norm_num⟩
  · exact ⟨32, 1589, by norm_num⟩
  · exact ⟨40, 1582, by norm_num⟩
  · exact ⟨19, 1604, by norm_num⟩
  · exact ⟨42, 1582, by norm_num⟩
  · exact ⟨47, 1578, by norm_num⟩
  · exact ⟨2, 1624, by norm_num⟩
  · exact ⟨49, 1578, by norm_num⟩
  · exact ⟨4, 1624, by norm_num⟩
  · exact ⟨5, 1624, by norm_num⟩
  · exact ⟨172, 1458, by norm_num⟩
  · exact ⟨7, 1624, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1632 (i : ℕ) (lo : 1632 ≤ i) (hi : i ≤ 1646) : Row i := by
  interval_cases i
  · exact ⟨60, 1572, by norm_num⟩
  · exact ⟨9, 1624, by norm_num⟩
  · exact ⟨30, 1604, by norm_num⟩
  · exact ⟨322, 1313, by norm_num⟩
  · exact ⟨32, 1604, by norm_num⟩
  · exact ⟨60, 1577, by norm_num⟩
  · exact ⟨14, 1624, by norm_num⟩
  · exact ⟨15, 1624, by norm_num⟩
  · exact ⟨267, 1373, by norm_num⟩
  · exact ⟨2, 1639, by norm_num⟩
  · exact ⟨60, 1582, by norm_num⟩
  · exact ⟨4, 1639, by norm_num⟩
  · exact ⟨2, 1642, by norm_num⟩
  · exact ⟨392, 1253, by norm_num⟩
  · exact ⟨4, 1642, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1647 (i : ℕ) (lo : 1647 ≤ i) (hi : i ≤ 1661) : Row i := by
  interval_cases i
  · exact ⟨5, 1642, by norm_num⟩
  · exact ⟨9, 1639, by norm_num⟩
  · exact ⟨7, 1642, by norm_num⟩
  · exact ⟨72, 1578, by norm_num⟩
  · exact ⟨9, 1642, by norm_num⟩
  · exact ⟨70, 1582, by norm_num⟩
  · exact ⟨14, 1639, by norm_num⟩
  · exact ⟨15, 1639, by norm_num⟩
  · exact ⟨302, 1353, by norm_num⟩
  · exact ⟨2, 1654, by norm_num⟩
  · exact ⟨15, 1642, by norm_num⟩
  · exact ⟨4, 1654, by norm_num⟩
  · exact ⟨5, 1654, by norm_num⟩
  · exact ⟨82, 1578, by norm_num⟩
  · exact ⟨7, 1654, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1662 (i : ℕ) (lo : 1662 ≤ i) (hi : i ≤ 1676) : Row i := by
  interval_cases i
  · exact ⟨85, 1577, by norm_num⟩
  · exact ⟨9, 1654, by norm_num⟩
  · exact ⟨22, 1642, by norm_num⟩
  · exact ⟨242, 1423, by norm_num⟩
  · exact ⟨42, 1624, by norm_num⟩
  · exact ⟨85, 1582, by norm_num⟩
  · exact ⟨14, 1654, by norm_num⟩
  · exact ⟨15, 1654, by norm_num⟩
  · exact ⟨247, 1423, by norm_num⟩
  · exact ⟨29, 1642, by norm_num⟩
  · exact ⟨30, 1642, by norm_num⟩
  · exact ⟨19, 1654, by norm_num⟩
  · exact ⟨32, 1642, by norm_num⟩
  · exact ⟨252, 1423, by norm_num⟩
  · exact ⟨22, 1654, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1677 (i : ℕ) (lo : 1677 ≤ i) (hi : i ≤ 1691) : Row i := by
  interval_cases i
  · exact ⟨99, 1578, by norm_num⟩
  · exact ⟨39, 1639, by norm_num⟩
  · exact ⟨2, 1677, by norm_num⟩
  · exact ⟨627, 1053, by norm_num⟩
  · exact ⟨4, 1677, by norm_num⟩
  · exact ⟨5, 1677, by norm_num⟩
  · exact ⟨29, 1654, by norm_num⟩
  · exact ⟨7, 1677, by norm_num⟩
  · exact ⟨107, 1578, by norm_num⟩
  · exact ⟨9, 1677, by norm_num⟩
  · exact ⟨109, 1578, by norm_num⟩
  · exact ⟨49, 1639, by norm_num⟩
  · exact ⟨47, 1642, by norm_num⟩
  · exact ⟨267, 1423, by norm_num⟩
  · exact ⟨2, 1689, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1692 (i : ℕ) (lo : 1692 ≤ i) (hi : i ≤ 1706) : Row i := by
  interval_cases i
  · exact ⟨15, 1677, by norm_num⟩
  · exact ⟨4, 1689, by norm_num⟩
  · exact ⟨5, 1689, by norm_num⟩
  · exact ⟨322, 1373, by norm_num⟩
  · exact ⟨2, 1694, by norm_num⟩
  · exact ⟨120, 1577, by norm_num⟩
  · exact ⟨4, 1694, by norm_num⟩
  · exact ⟨5, 1694, by norm_num⟩
  · exact ⟨242, 1458, by norm_num⟩
  · exact ⟨7, 1694, by norm_num⟩
  · exact ⟨60, 1642, by norm_num⟩
  · exact ⟨9, 1694, by norm_num⟩
  · exact ⟨15, 1689, by norm_num⟩
  · exact ⟨127, 1578, by norm_num⟩
  · exact ⟨29, 1677, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1707 (i : ℕ) (lo : 1707 ≤ i) (hi : i ≤ 1721) : Row i := by
  interval_cases i
  · exact ⟨30, 1677, by norm_num⟩
  · exact ⟨14, 1694, by norm_num⟩
  · exact ⟨15, 1694, by norm_num⟩
  · exact ⟨2, 1708, by norm_num⟩
  · exact ⟨2, 1709, by norm_num⟩
  · exact ⟨4, 1708, by norm_num⟩
  · exact ⟨4, 1709, by norm_num⟩
  · exact ⟨5, 1709, by norm_num⟩
  · exact ⟨7, 1708, by norm_num⟩
  · exact ⟨7, 1709, by norm_num⟩
  · exact ⟨9, 1708, by norm_num⟩
  · exact ⟨9, 1709, by norm_num⟩
  · exact ⟨30, 1689, by norm_num⟩
  · exact ⟨457, 1263, by norm_num⟩
  · exact ⟨32, 1689, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1722 (i : ℕ) (lo : 1722 ≤ i) (hi : i ≤ 1736) : Row i := by
  interval_cases i
  · exact ⟨14, 1708, by norm_num⟩
  · exact ⟨14, 1709, by norm_num⟩
  · exact ⟨2, 1722, by norm_num⟩
  · exact ⟨2, 1723, by norm_num⟩
  · exact ⟨4, 1722, by norm_num⟩
  · exact ⟨4, 1723, by norm_num⟩
  · exact ⟨5, 1723, by norm_num⟩
  · exact ⟨7, 1722, by norm_num⟩
  · exact ⟨7, 1723, by norm_num⟩
  · exact ⟨9, 1722, by norm_num⟩
  · exact ⟨9, 1723, by norm_num⟩
  · exact ⟨39, 1694, by norm_num⟩
  · exact ⟨40, 1694, by norm_num⟩
  · exact ⟨702, 1033, by norm_num⟩
  · exact ⟨14, 1722, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1737 (i : ℕ) (lo : 1737 ≤ i) (hi : i ≤ 1751) : Row i := by
  interval_cases i
  · exact ⟨14, 1723, by norm_num⟩
  · exact ⟨15, 1723, by norm_num⟩
  · exact ⟨30, 1709, by norm_num⟩
  · exact ⟨2, 1738, by norm_num⟩
  · exact ⟨19, 1722, by norm_num⟩
  · exact ⟨4, 1738, by norm_num⟩
  · exact ⟨5, 1738, by norm_num⟩
  · exact ⟨22, 1722, by norm_num⟩
  · exact ⟨2, 1743, by norm_num⟩
  · exact ⟨107, 1639, by norm_num⟩
  · exact ⟨4, 1743, by norm_num⟩
  · exact ⟨5, 1743, by norm_num⟩
  · exact ⟨40, 1709, by norm_num⟩
  · exact ⟨7, 1743, by norm_num⟩
  · exact ⟨29, 1722, by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 1452 ≤ i) (hi : i ≤ 1751) : Row i := by
  by_cases hb1452 : i ≤ 1466
  · exact cases1452 i (by omega) hb1452
  by_cases hb1467 : i ≤ 1481
  · exact cases1467 i (by omega) hb1467
  by_cases hb1482 : i ≤ 1496
  · exact cases1482 i (by omega) hb1482
  by_cases hb1497 : i ≤ 1511
  · exact cases1497 i (by omega) hb1497
  by_cases hb1512 : i ≤ 1526
  · exact cases1512 i (by omega) hb1512
  by_cases hb1527 : i ≤ 1541
  · exact cases1527 i (by omega) hb1527
  by_cases hb1542 : i ≤ 1556
  · exact cases1542 i (by omega) hb1542
  by_cases hb1557 : i ≤ 1571
  · exact cases1557 i (by omega) hb1557
  by_cases hb1572 : i ≤ 1586
  · exact cases1572 i (by omega) hb1572
  by_cases hb1587 : i ≤ 1601
  · exact cases1587 i (by omega) hb1587
  by_cases hb1602 : i ≤ 1616
  · exact cases1602 i (by omega) hb1602
  by_cases hb1617 : i ≤ 1631
  · exact cases1617 i (by omega) hb1617
  by_cases hb1632 : i ≤ 1646
  · exact cases1632 i (by omega) hb1632
  by_cases hb1647 : i ≤ 1661
  · exact cases1647 i (by omega) hb1647
  by_cases hb1662 : i ≤ 1676
  · exact cases1662 i (by omega) hb1662
  by_cases hb1677 : i ≤ 1691
  · exact cases1677 i (by omega) hb1677
  by_cases hb1692 : i ≤ 1706
  · exact cases1692 i (by omega) hb1692
  by_cases hb1707 : i ≤ 1721
  · exact cases1707 i (by omega) hb1707
  by_cases hb1722 : i ≤ 1736
  · exact cases1722 i (by omega) hb1722
  exact cases1737 i (by omega) hi

theorem OMA.solution : OMA.R_OeisA227923_conjecture_4_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hl hu h0
  exact allCases n (by omega) hu
