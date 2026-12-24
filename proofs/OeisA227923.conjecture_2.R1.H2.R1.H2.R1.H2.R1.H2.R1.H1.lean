import OMAReductions.R_OeisA227923_conjecture_2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Explicit witnesses for OeisA227923.conjecture_2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.
private abbrev Row (i : ℕ) : Prop :=
  let n := i
  ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1605 (i : ℕ) (lo : 1605 ≤ i) (hi : i ≤ 1619) : Row i := by
  interval_cases i
  · exact ⟨32, 1573, by norm_num⟩
  · exact ⟨29, 1577, by norm_num⟩
  · exact ⟨2, 1605, by norm_num⟩
  · exact ⟨135, 1473, by norm_num⟩
  · exact ⟨4, 1605, by norm_num⟩
  · exact ⟨5, 1605, by norm_num⟩
  · exact ⟨39, 1572, by norm_num⟩
  · exact ⟨7, 1605, by norm_num⟩
  · exact ⟨40, 1573, by norm_num⟩
  · exact ⟨9, 1605, by norm_num⟩
  · exact ⟨2, 1613, by norm_num⟩
  · exact ⟨39, 1577, by norm_num⟩
  · exact ⟨4, 1613, by norm_num⟩
  · exact ⟨5, 1613, by norm_num⟩
  · exact ⟨14, 1605, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1620 (i : ℕ) (lo : 1620 ≤ i) (hi : i ≤ 1634) : Row i := by
  interval_cases i
  · exact ⟨7, 1613, by norm_num⟩
  · exact ⟨49, 1572, by norm_num⟩
  · exact ⟨2, 1620, by norm_num⟩
  · exact ⟨590, 1033, by norm_num⟩
  · exact ⟨4, 1620, by norm_num⟩
  · exact ⟨5, 1620, by norm_num⟩
  · exact ⟨49, 1577, by norm_num⟩
  · exact ⟨7, 1620, by norm_num⟩
  · exact ⟨15, 1613, by norm_num⟩
  · exact ⟨9, 1620, by norm_num⟩
  · exact ⟨2, 1628, by norm_num⟩
  · exact ⟨74, 1557, by norm_num⟩
  · exact ⟨4, 1628, by norm_num⟩
  · exact ⟨5, 1628, by norm_num⟩
  · exact ⟨14, 1620, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1635 (i : ℕ) (lo : 1635 ≤ i) (hi : i ≤ 1649) : Row i := by
  interval_cases i
  · exact ⟨7, 1628, by norm_num⟩
  · exact ⟨159, 1477, by norm_num⟩
  · exact ⟨9, 1628, by norm_num⟩
  · exact ⟨205, 1433, by norm_num⟩
  · exact ⟨19, 1620, by norm_num⟩
  · exact ⟨70, 1570, by norm_num⟩
  · exact ⟨1029, 612, by norm_num⟩
  · exact ⟨14, 1628, by norm_num⟩
  · exact ⟨15, 1628, by norm_num⟩
  · exact ⟨39, 1605, by norm_num⟩
  · exact ⟨2, 1643, by norm_num⟩
  · exact ⟨74, 1572, by norm_num⟩
  · exact ⟨4, 1643, by norm_num⟩
  · exact ⟨5, 1643, by norm_num⟩
  · exact ⟨29, 1620, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1650 (i : ℕ) (lo : 1650 ≤ i) (hi : i ≤ 1664) : Row i := by
  interval_cases i
  · exact ⟨7, 1643, by norm_num⟩
  · exact ⟨74, 1577, by norm_num⟩
  · exact ⟨9, 1643, by norm_num⟩
  · exact ⟨40, 1613, by norm_num⟩
  · exact ⟨49, 1605, by norm_num⟩
  · exact ⟨42, 1613, by norm_num⟩
  · exact ⟨99, 1557, by norm_num⟩
  · exact ⟨2, 1655, by norm_num⟩
  · exact ⟨15, 1643, by norm_num⟩
  · exact ⟨4, 1655, by norm_num⟩
  · exact ⟨5, 1655, by norm_num⟩
  · exact ⟨114, 1547, by norm_num⟩
  · exact ⟨7, 1655, by norm_num⟩
  · exact ⟨240, 1423, by norm_num⟩
  · exact ⟨9, 1655, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1665 (i : ℕ) (lo : 1665 ≤ i) (hi : i ≤ 1679) : Row i := by
  interval_cases i
  · exact ⟨22, 1643, by norm_num⟩
  · exact ⟨109, 1557, by norm_num⟩
  · exact ⟨39, 1628, by norm_num⟩
  · exact ⟨40, 1628, by norm_num⟩
  · exact ⟨14, 1655, by norm_num⟩
  · exact ⟨2, 1668, by norm_num⟩
  · exact ⟨99, 1572, by norm_num⟩
  · exact ⟨4, 1668, by norm_num⟩
  · exact ⟨5, 1668, by norm_num⟩
  · exact ⟨19, 1655, by norm_num⟩
  · exact ⟨2, 1673, by norm_num⟩
  · exact ⟨99, 1577, by norm_num⟩
  · exact ⟨4, 1673, by norm_num⟩
  · exact ⟨5, 1673, by norm_num⟩
  · exact ⟨74, 1605, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1680 (i : ℕ) (lo : 1680 ≤ i) (hi : i ≤ 1694) : Row i := by
  interval_cases i
  · exact ⟨2, 1678, by norm_num⟩
  · exact ⟨109, 1572, by norm_num⟩
  · exact ⟨4, 1678, by norm_num⟩
  · exact ⟨5, 1678, by norm_num⟩
  · exact ⟨2, 1682, by norm_num⟩
  · exact ⟨7, 1678, by norm_num⟩
  · exact ⟨4, 1682, by norm_num⟩
  · exact ⟨5, 1682, by norm_num⟩
  · exact ⟨15, 1673, by norm_num⟩
  · exact ⟨7, 1682, by norm_num⟩
  · exact ⟨22, 1668, by norm_num⟩
  · exact ⟨9, 1682, by norm_num⟩
  · exact ⟨2, 1690, by norm_num⟩
  · exact ⟨15, 1678, by norm_num⟩
  · exact ⟨4, 1690, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1695 (i : ℕ) (lo : 1695 ≤ i) (hi : i ≤ 1709) : Row i := by
  interval_cases i
  · exact ⟨5, 1690, by norm_num⟩
  · exact ⟨14, 1682, by norm_num⟩
  · exact ⟨7, 1690, by norm_num⟩
  · exact ⟨30, 1668, by norm_num⟩
  · exact ⟨9, 1690, by norm_num⟩
  · exact ⟨22, 1678, by norm_num⟩
  · exact ⟨19, 1682, by norm_num⟩
  · exact ⟨29, 1673, by norm_num⟩
  · exact ⟨30, 1673, by norm_num⟩
  · exact ⟨14, 1690, by norm_num⟩
  · exact ⟨15, 1690, by norm_num⟩
  · exact ⟨159, 1547, by norm_num⟩
  · exact ⟨29, 1678, by norm_num⟩
  · exact ⟨30, 1678, by norm_num⟩
  · exact ⟨19, 1690, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1710 (i : ℕ) (lo : 1710 ≤ i) (hi : i ≤ 1724) : Row i := by
  interval_cases i
  · exact ⟨32, 1678, by norm_num⟩
  · exact ⟨29, 1682, by norm_num⟩
  · exact ⟨22, 1690, by norm_num⟩
  · exact ⟨40, 1673, by norm_num⟩
  · exact ⟨2, 1712, by norm_num⟩
  · exact ⟨42, 1673, by norm_num⟩
  · exact ⟨4, 1712, by norm_num⟩
  · exact ⟨5, 1712, by norm_num⟩
  · exact ⟨40, 1678, by norm_num⟩
  · exact ⟨2, 1717, by norm_num⟩
  · exact ⟨30, 1690, by norm_num⟩
  · exact ⟨4, 1717, by norm_num⟩
  · exact ⟨5, 1717, by norm_num⟩
  · exact ⟨110, 1613, by norm_num⟩
  · exact ⟨2, 1722, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1725 (i : ℕ) (lo : 1725 ≤ i) (hi : i ≤ 1739) : Row i := by
  interval_cases i
  · exact ⟨47, 1678, by norm_num⟩
  · exact ⟨4, 1722, by norm_num⟩
  · exact ⟨5, 1722, by norm_num⟩
  · exact ⟨60, 1668, by norm_num⟩
  · exact ⟨7, 1722, by norm_num⟩
  · exact ⟨40, 1690, by norm_num⟩
  · exact ⟨9, 1722, by norm_num⟩
  · exact ⟨15, 1717, by norm_num⟩
  · exact ⟨60, 1673, by norm_num⟩
  · exact ⟨22, 1712, by norm_num⟩
  · exact ⟨107, 1628, by norm_num⟩
  · exact ⟨14, 1722, by norm_num⟩
  · exact ⟨15, 1722, by norm_num⟩
  · exact ⟨60, 1678, by norm_num⟩
  · exact ⟨22, 1717, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1740 (i : ℕ) (lo : 1740 ≤ i) (hi : i ≤ 1754) : Row i := by
  interval_cases i
  · exact ⟨2, 1738, by norm_num⟩
  · exact ⟨19, 1722, by norm_num⟩
  · exact ⟨4, 1738, by norm_num⟩
  · exact ⟨5, 1738, by norm_num⟩
  · exact ⟨22, 1722, by norm_num⟩
  · exact ⟨2, 1743, by norm_num⟩
  · exact ⟨29, 1717, by norm_num⟩
  · exact ⟨4, 1743, by norm_num⟩
  · exact ⟨5, 1743, by norm_num⟩
  · exact ⟨32, 1717, by norm_num⟩
  · exact ⟨7, 1743, by norm_num⟩
  · exact ⟨29, 1722, by norm_num⟩
  · exact ⟨2, 1750, by norm_num⟩
  · exact ⟨15, 1738, by norm_num⟩
  · exact ⟨4, 1750, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1755 (i : ℕ) (lo : 1755 ≤ i) (hi : i ≤ 1769) : Row i := by
  interval_cases i
  · exact ⟨5, 1750, by norm_num⟩
  · exact ⟨39, 1717, by norm_num⟩
  · exact ⟨2, 1755, by norm_num⟩
  · exact ⟨15, 1743, by norm_num⟩
  · exact ⟨4, 1755, by norm_num⟩
  · exact ⟨5, 1755, by norm_num⟩
  · exact ⟨39, 1722, by norm_num⟩
  · exact ⟨7, 1755, by norm_num⟩
  · exact ⟨85, 1678, by norm_num⟩
  · exact ⟨9, 1755, by norm_num⟩
  · exact ⟨15, 1750, by norm_num⟩
  · exact ⟨49, 1717, by norm_num⟩
  · exact ⟨29, 1738, by norm_num⟩
  · exact ⟨30, 1738, by norm_num⟩
  · exact ⟨14, 1755, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1770 (i : ℕ) (lo : 1770 ≤ i) (hi : i ≤ 1784) : Row i := by
  interval_cases i
  · exact ⟨15, 1755, by norm_num⟩
  · exact ⟨49, 1722, by norm_num⟩
  · exact ⟨22, 1750, by norm_num⟩
  · exact ⟨30, 1743, by norm_num⟩
  · exact ⟨19, 1755, by norm_num⟩
  · exact ⟨32, 1743, by norm_num⟩
  · exact ⟨204, 1572, by norm_num⟩
  · exact ⟨22, 1755, by norm_num⟩
  · exact ⟨40, 1738, by norm_num⟩
  · exact ⟨29, 1750, by norm_num⟩
  · exact ⟨30, 1750, by norm_num⟩
  · exact ⟨99, 1682, by norm_num⟩
  · exact ⟨32, 1750, by norm_num⟩
  · exact ⟨40, 1743, by norm_num⟩
  · exact ⟨29, 1755, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1785 (i : ℕ) (lo : 1785 ≤ i) (hi : i ≤ 1799) : Row i := by
  interval_cases i
  · exact ⟨30, 1755, by norm_num⟩
  · exact ⟨74, 1712, by norm_num⟩
  · exact ⟨2, 1785, by norm_num⟩
  · exact ⟨110, 1678, by norm_num⟩
  · exact ⟨4, 1785, by norm_num⟩
  · exact ⟨5, 1785, by norm_num⟩
  · exact ⟨74, 1717, by norm_num⟩
  · exact ⟨7, 1785, by norm_num⟩
  · exact ⟨120, 1673, by norm_num⟩
  · exact ⟨9, 1785, by norm_num⟩
  · exact ⟨40, 1755, by norm_num⟩
  · exact ⟨74, 1722, by norm_num⟩
  · exact ⟨42, 1755, by norm_num⟩
  · exact ⟨60, 1738, by norm_num⟩
  · exact ⟨14, 1785, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1800 (i : ℕ) (lo : 1800 ≤ i) (hi : i ≤ 1814) : Row i := by
  interval_cases i
  · exact ⟨15, 1785, by norm_num⟩
  · exact ⟨599, 1202, by norm_num⟩
  · exact ⟨47, 1755, by norm_num⟩
  · exact ⟨60, 1743, by norm_num⟩
  · exact ⟨19, 1785, by norm_num⟩
  · exact ⟨127, 1678, by norm_num⟩
  · exact ⟨124, 1682, by norm_num⟩
  · exact ⟨22, 1785, by norm_num⟩
  · exact ⟨70, 1738, by norm_num⟩
  · exact ⟨127, 1682, by norm_num⟩
  · exact ⟨60, 1750, by norm_num⟩
  · exact ⟨99, 1712, by norm_num⟩
  · exact ⟨2, 1810, by norm_num⟩
  · exact ⟨70, 1743, by norm_num⟩
  · exact ⟨4, 1810, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1815 (i : ℕ) (lo : 1815 ≤ i) (hi : i ≤ 1829) : Row i := by
  interval_cases i
  · exact ⟨5, 1810, by norm_num⟩
  · exact ⟨99, 1717, by norm_num⟩
  · exact ⟨2, 1815, by norm_num⟩
  · exact ⟨175, 1643, by norm_num⟩
  · exact ⟨4, 1815, by norm_num⟩
  · exact ⟨5, 1815, by norm_num⟩
  · exact ⟨99, 1722, by norm_num⟩
  · exact ⟨7, 1815, by norm_num⟩
  · exact ⟨85, 1738, by norm_num⟩
  · exact ⟨9, 1815, by norm_num⟩
  · exact ⟨2, 1823, by norm_num⟩
  · exact ⟨109, 1717, by norm_num⟩
  · exact ⟨4, 1823, by norm_num⟩
  · exact ⟨5, 1823, by norm_num⟩
  · exact ⟨14, 1815, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1830 (i : ℕ) (lo : 1830 ≤ i) (hi : i ≤ 1844) : Row i := by
  interval_cases i
  · exact ⟨7, 1823, by norm_num⟩
  · exact ⟨109, 1722, by norm_num⟩
  · exact ⟨9, 1823, by norm_num⟩
  · exact ⟨205, 1628, by norm_num⟩
  · exact ⟨19, 1815, by norm_num⟩
  · exact ⟨85, 1750, by norm_num⟩
  · exact ⟨114, 1722, by norm_num⟩
  · exact ⟨14, 1823, by norm_num⟩
  · exact ⟨15, 1823, by norm_num⟩
  · exact ⟨29, 1810, by norm_num⟩
  · exact ⟨30, 1810, by norm_num⟩
  · exact ⟨124, 1717, by norm_num⟩
  · exact ⟨19, 1823, by norm_num⟩
  · exact ⟨170, 1673, by norm_num⟩
  · exact ⟨29, 1815, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1845 (i : ℕ) (lo : 1845 ≤ i) (hi : i ≤ 1859) : Row i := by
  interval_cases i
  · exact ⟨2, 1843, by norm_num⟩
  · exact ⟨124, 1722, by norm_num⟩
  · exact ⟨2, 1845, by norm_num⟩
  · exact ⟨5, 1843, by norm_num⟩
  · exact ⟨4, 1845, by norm_num⟩
  · exact ⟨5, 1845, by norm_num⟩
  · exact ⟨169, 1682, by norm_num⟩
  · exact ⟨7, 1845, by norm_num⟩
  · exact ⟨30, 1823, by norm_num⟩
  · exact ⟨9, 1845, by norm_num⟩
  · exact ⟨2, 1853, by norm_num⟩
  · exact ⟨379, 1477, by norm_num⟩
  · exact ⟨4, 1853, by norm_num⟩
  · exact ⟨5, 1853, by norm_num⟩
  · exact ⟨14, 1845, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1860 (i : ℕ) (lo : 1860 ≤ i) (hi : i ≤ 1874) : Row i := by
  interval_cases i
  · exact ⟨7, 1853, by norm_num⟩
  · exact ⟨289, 1572, by norm_num⟩
  · exact ⟨2, 1860, by norm_num⟩
  · exact ⟨40, 1823, by norm_num⟩
  · exact ⟨2, 1862, by norm_num⟩
  · exact ⟨5, 1860, by norm_num⟩
  · exact ⟨4, 1862, by norm_num⟩
  · exact ⟨5, 1862, by norm_num⟩
  · exact ⟨15, 1853, by norm_num⟩
  · exact ⟨7, 1862, by norm_num⟩
  · exact ⟨47, 1823, by norm_num⟩
  · exact ⟨9, 1862, by norm_num⟩
  · exact ⟨19, 1853, by norm_num⟩
  · exact ⟨30, 1843, by norm_num⟩
  · exact ⟨14, 1860, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1875 (i : ℕ) (lo : 1875 ≤ i) (hi : i ≤ 1889) : Row i := by
  interval_cases i
  · exact ⟨15, 1860, by norm_num⟩
  · exact ⟨14, 1862, by norm_num⟩
  · exact ⟨15, 1862, by norm_num⟩
  · exact ⟨135, 1743, by norm_num⟩
  · exact ⟨19, 1860, by norm_num⟩
  · exact ⟨70, 1810, by norm_num⟩
  · exact ⟨19, 1862, by norm_num⟩
  · exact ⟨22, 1860, by norm_num⟩
  · exact ⟨30, 1853, by norm_num⟩
  · exact ⟨22, 1862, by norm_num⟩
  · exact ⟨32, 1853, by norm_num⟩
  · exact ⟨169, 1717, by norm_num⟩
  · exact ⟨42, 1845, by norm_num⟩
  · exact ⟨215, 1673, by norm_num⟩
  · exact ⟨29, 1860, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1890 (i : ℕ) (lo : 1890 ≤ i) (hi : i ≤ 1904) : Row i := by
  interval_cases i
  · exact ⟨30, 1860, by norm_num⟩
  · exact ⟨29, 1862, by norm_num⟩
  · exact ⟨30, 1862, by norm_num⟩
  · exact ⟨40, 1853, by norm_num⟩
  · exact ⟨2, 1892, by norm_num⟩
  · exact ⟨42, 1853, by norm_num⟩
  · exact ⟨4, 1892, by norm_num⟩
  · exact ⟨5, 1892, by norm_num⟩
  · exact ⟨425, 1473, by norm_num⟩
  · exact ⟨7, 1892, by norm_num⟩
  · exact ⟨40, 1860, by norm_num⟩
  · exact ⟨9, 1892, by norm_num⟩
  · exact ⟨40, 1862, by norm_num⟩
  · exact ⟨60, 1843, by norm_num⟩
  · exact ⟨42, 1862, by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 1605 ≤ i) (hi : i ≤ 1904) : Row i := by
  by_cases hb1605 : i ≤ 1619
  · exact cases1605 i (by omega) hb1605
  by_cases hb1620 : i ≤ 1634
  · exact cases1620 i (by omega) hb1620
  by_cases hb1635 : i ≤ 1649
  · exact cases1635 i (by omega) hb1635
  by_cases hb1650 : i ≤ 1664
  · exact cases1650 i (by omega) hb1650
  by_cases hb1665 : i ≤ 1679
  · exact cases1665 i (by omega) hb1665
  by_cases hb1680 : i ≤ 1694
  · exact cases1680 i (by omega) hb1680
  by_cases hb1695 : i ≤ 1709
  · exact cases1695 i (by omega) hb1695
  by_cases hb1710 : i ≤ 1724
  · exact cases1710 i (by omega) hb1710
  by_cases hb1725 : i ≤ 1739
  · exact cases1725 i (by omega) hb1725
  by_cases hb1740 : i ≤ 1754
  · exact cases1740 i (by omega) hb1740
  by_cases hb1755 : i ≤ 1769
  · exact cases1755 i (by omega) hb1755
  by_cases hb1770 : i ≤ 1784
  · exact cases1770 i (by omega) hb1770
  by_cases hb1785 : i ≤ 1799
  · exact cases1785 i (by omega) hb1785
  by_cases hb1800 : i ≤ 1814
  · exact cases1800 i (by omega) hb1800
  by_cases hb1815 : i ≤ 1829
  · exact cases1815 i (by omega) hb1815
  by_cases hb1830 : i ≤ 1844
  · exact cases1830 i (by omega) hb1830
  by_cases hb1845 : i ≤ 1859
  · exact cases1845 i (by omega) hb1845
  by_cases hb1860 : i ≤ 1874
  · exact cases1860 i (by omega) hb1860
  by_cases hb1875 : i ≤ 1889
  · exact cases1875 i (by omega) hb1875
  exact cases1890 i (by omega) hi

theorem OMA.solution : OMA.R_OeisA227923_conjecture_2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hl hu h0 h1
  exact allCases n (by omega) hu
