import OMAReductions.R_oeis_a218825_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Search the prime q first, then set p = 2i − 2q − 1.
private abbrev Row (i : ℕ) : Prop :=
  ∃ p q : ℕ, p + 2 * q + 1 = 2 * i ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + 60 * q ^ 2).Prime

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases800 (i : ℕ) (lo : 800 ≤ i) (hi : i ≤ 814) : Row i := by
  interval_cases i
  · exact ⟨1433, 83, by norm_num⟩
  · exact ⟨1483, 59, by norm_num⟩
  · exact ⟨1597, 3, by norm_num⟩
  · exact ⟨1601, 2, by norm_num⟩
  · exact ⟨1549, 29, by norm_num⟩
  · exact ⟨1523, 43, by norm_num⟩
  · exact ⟨1601, 5, by norm_num⟩
  · exact ⟨1609, 2, by norm_num⟩
  · exact ⟨1601, 7, by norm_num⟩
  · exact ⟨1613, 2, by norm_num⟩
  · exact ⟨1609, 5, by norm_num⟩
  · exact ⟨1607, 7, by norm_num⟩
  · exact ⟨1613, 5, by norm_num⟩
  · exact ⟨1543, 41, by norm_num⟩
  · exact ⟨1553, 37, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases815 (i : ℕ) (lo : 815 ≤ i) (hi : i ≤ 829) : Row i := by
  interval_cases i
  · exact ⟨1571, 29, by norm_num⟩
  · exact ⟨1597, 17, by norm_num⟩
  · exact ⟨1607, 13, by norm_num⟩
  · exact ⟨1613, 11, by norm_num⟩
  · exact ⟨1627, 5, by norm_num⟩
  · exact ⟨1613, 13, by norm_num⟩
  · exact ⟨1637, 2, by norm_num⟩
  · exact ⟨1609, 17, by norm_num⟩
  · exact ⟨1571, 37, by norm_num⟩
  · exact ⟨1553, 47, by norm_num⟩
  · exact ⟨1627, 11, by norm_num⟩
  · exact ⟨1613, 19, by norm_num⟩
  · exact ⟨1619, 17, by norm_num⟩
  · exact ⟨1621, 17, by norm_num⟩
  · exact ⟨1619, 19, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases830 (i : ℕ) (lo : 830 ≤ i) (hi : i ≤ 844) : Row i := by
  interval_cases i
  · exact ⟨1637, 11, by norm_num⟩
  · exact ⟨1483, 89, by norm_num⟩
  · exact ⟨1657, 3, by norm_num⟩
  · exact ⟨1571, 47, by norm_num⟩
  · exact ⟨1213, 227, by norm_num⟩
  · exact ⟨1663, 3, by norm_num⟩
  · exact ⟨1667, 2, by norm_num⟩
  · exact ⟨1663, 5, by norm_num⟩
  · exact ⟨1601, 37, by norm_num⟩
  · exact ⟨1531, 73, by norm_num⟩
  · exact ⟨1669, 5, by norm_num⟩
  · exact ⟨1607, 37, by norm_num⟩
  · exact ⟨1657, 13, by norm_num⟩
  · exact ⟨1663, 11, by norm_num⟩
  · exact ⟨821, 433, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases845 (i : ℕ) (lo : 845 ≤ i) (hi : i ≤ 859) : Row i := by
  interval_cases i
  · exact ⟨1627, 31, by norm_num⟩
  · exact ⟨1597, 47, by norm_num⟩
  · exact ⟨1607, 43, by norm_num⟩
  · exact ⟨1637, 29, by norm_num⟩
  · exact ⟨1483, 107, by norm_num⟩
  · exact ⟨1613, 43, by norm_num⟩
  · exact ⟨1697, 2, by norm_num⟩
  · exact ⟨1669, 17, by norm_num⟩
  · exact ⟨1699, 3, by norm_num⟩
  · exact ⟨1493, 107, by norm_num⟩
  · exact ⟨1663, 23, by norm_num⟩
  · exact ⟨1409, 151, by norm_num⟩
  · exact ⟨1627, 43, by norm_num⟩
  · exact ⟨1709, 3, by norm_num⟩
  · exact ⟨1571, 73, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases860 (i : ℕ) (lo : 860 ≤ i) (hi : i ≤ 874) : Row i := by
  interval_cases i
  · exact ⟨1693, 13, by norm_num⟩
  · exact ⟨1699, 11, by norm_num⟩
  · exact ⟨1601, 61, by norm_num⟩
  · exact ⟨1699, 13, by norm_num⟩
  · exact ⟨1721, 3, by norm_num⟩
  · exact ⟨1667, 31, by norm_num⟩
  · exact ⟨1709, 11, by norm_num⟩
  · exact ⟨1723, 5, by norm_num⟩
  · exact ⟨1697, 19, by norm_num⟩
  · exact ⟨1733, 2, by norm_num⟩
  · exact ⟨1693, 23, by norm_num⟩
  · exact ⟨1619, 61, by norm_num⟩
  · exact ⟨1709, 17, by norm_num⟩
  · exact ⟨1663, 41, by norm_num⟩
  · exact ⟨1553, 97, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases875 (i : ℕ) (lo : 875 ≤ i) (hi : i ≤ 889) : Row i := by
  interval_cases i
  · exact ⟨1723, 13, by norm_num⟩
  · exact ⟨1747, 2, by norm_num⟩
  · exact ⟨1747, 3, by norm_num⟩
  · exact ⟨1709, 23, by norm_num⟩
  · exact ⟨1753, 2, by norm_num⟩
  · exact ⟨1697, 31, by norm_num⟩
  · exact ⟨1747, 7, by norm_num⟩
  · exact ⟨1753, 5, by norm_num⟩
  · exact ⟨1451, 157, by norm_num⟩
  · exact ⟨1753, 7, by norm_num⟩
  · exact ⟨1723, 23, by norm_num⟩
  · exact ⟨1697, 37, by norm_num⟩
  · exact ⟨1759, 7, by norm_num⟩
  · exact ⟨1753, 11, by norm_num⟩
  · exact ⟨1583, 97, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases890 (i : ℕ) (lo : 890 ≤ i) (hi : i ≤ 904) : Row i := by
  interval_cases i
  · exact ⟨1733, 23, by norm_num⟩
  · exact ⟨1327, 227, by norm_num⟩
  · exact ⟨1721, 31, by norm_num⟩
  · exact ⟨1759, 13, by norm_num⟩
  · exact ⟨1741, 23, by norm_num⟩
  · exact ⟨1367, 211, by norm_num⟩
  · exact ⟨1753, 19, by norm_num⟩
  · exact ⟨1783, 5, by norm_num⟩
  · exact ⟨1637, 79, by norm_num⟩
  · exact ⟨1783, 7, by norm_num⟩
  · exact ⟨1777, 11, by norm_num⟩
  · exact ⟨1583, 109, by norm_num⟩
  · exact ⟨1789, 7, by norm_num⟩
  · exact ⟨1801, 2, by norm_num⟩
  · exact ⟨1601, 103, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases905 (i : ℕ) (lo : 905 ≤ i) (hi : i ≤ 919) : Row i := by
  interval_cases i
  · exact ⟨1787, 11, by norm_num⟩
  · exact ⟨1801, 5, by norm_num⟩
  · exact ⟨1559, 127, by norm_num⟩
  · exact ⟨1789, 13, by norm_num⟩
  · exact ⟨1783, 17, by norm_num⟩
  · exact ⟨1613, 103, by norm_num⟩
  · exact ⟨1787, 17, by norm_num⟩
  · exact ⟨1657, 83, by norm_num⟩
  · exact ⟨1607, 109, by norm_num⟩
  · exact ⟨1741, 43, by norm_num⟩
  · exact ⟨1823, 3, by norm_num⟩
  · exact ⟨1433, 199, by norm_num⟩
  · exact ⟨1759, 37, by norm_num⟩
  · exact ⟨1693, 71, by norm_num⟩
  · exact ⟨1811, 13, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases920 (i : ℕ) (lo : 920 ≤ i) (hi : i ≤ 934) : Row i := by
  interval_cases i
  · exact ⟨1613, 113, by norm_num⟩
  · exact ⟨1759, 41, by norm_num⟩
  · exact ⟨1721, 61, by norm_num⟩
  · exact ⟨1811, 17, by norm_num⟩
  · exact ⟨1621, 113, by norm_num⟩
  · exact ⟨1823, 13, by norm_num⟩
  · exact ⟨1847, 2, by norm_num⟩
  · exact ⟨1847, 3, by norm_num⟩
  · exact ⟨1697, 79, by norm_num⟩
  · exact ⟨1847, 5, by norm_num⟩
  · exact ⟨1753, 53, by norm_num⟩
  · exact ⟨1847, 7, by norm_num⟩
  · exact ⟨1741, 61, by norm_num⟩
  · exact ⟨1783, 41, by norm_num⟩
  · exact ⟨1861, 3, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases935 (i : ℕ) (lo : 935 ≤ i) (hi : i ≤ 949) : Row i := by
  interval_cases i
  · exact ⟨1847, 11, by norm_num⟩
  · exact ⟨1669, 101, by norm_num⟩
  · exact ⟨1811, 31, by norm_num⟩
  · exact ⟨1733, 71, by norm_num⟩
  · exact ⟨1867, 5, by norm_num⟩
  · exact ⟨1873, 3, by norm_num⟩
  · exact ⟨1867, 7, by norm_num⟩
  · exact ⟨1861, 11, by norm_num⟩
  · exact ⟨1879, 3, by norm_num⟩
  · exact ⟨1873, 7, by norm_num⟩
  · exact ⟨1831, 29, by norm_num⟩
  · exact ⟨1697, 97, by norm_num⟩
  · exact ⟨1879, 7, by norm_num⟩
  · exact ⟨1801, 47, by norm_num⟩
  · exact ⟨1811, 43, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases950 (i : ℕ) (lo : 950 ≤ i) (hi : i ≤ 964) : Row i := by
  interval_cases i
  · exact ⟨1877, 11, by norm_num⟩
  · exact ⟨1867, 17, by norm_num⟩
  · exact ⟨1889, 7, by norm_num⟩
  · exact ⟨1901, 2, by norm_num⟩
  · exact ⟨1801, 53, by norm_num⟩
  · exact ⟨1871, 19, by norm_num⟩
  · exact ⟨1889, 11, by norm_num⟩
  · exact ⟨1867, 23, by norm_num⟩
  · exact ⟨1901, 7, by norm_num⟩
  · exact ⟨1907, 5, by norm_num⟩
  · exact ⟨1913, 3, by norm_num⟩
  · exact ⟨1523, 199, by norm_num⟩
  · exact ⟨1697, 113, by norm_num⟩
  · exact ⟨1879, 23, by norm_num⟩
  · exact ⟨1889, 19, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases965 (i : ℕ) (lo : 965 ≤ i) (hi : i ≤ 979) : Row i := by
  interval_cases i
  · exact ⟨1871, 29, by norm_num⟩
  · exact ⟨1873, 29, by norm_num⟩
  · exact ⟨1571, 181, by norm_num⟩
  · exact ⟨1901, 17, by norm_num⟩
  · exact ⟨1831, 53, by norm_num⟩
  · exact ⟨1933, 3, by norm_num⟩
  · exact ⟨1907, 17, by norm_num⟩
  · exact ⟨1933, 5, by norm_num⟩
  · exact ⟨1931, 7, by norm_num⟩
  · exact ⟨1933, 7, by norm_num⟩
  · exact ⟨1867, 41, by norm_num⟩
  · exact ⟨1697, 127, by norm_num⟩
  · exact ⟨1907, 23, by norm_num⟩
  · exact ⟨1951, 2, by norm_num⟩
  · exact ⟨1559, 199, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases980 (i : ℕ) (lo : 980 ≤ i) (hi : i ≤ 994) : Row i := by
  interval_cases i
  · exact ⟨1913, 23, by norm_num⟩
  · exact ⟨1951, 5, by norm_num⟩
  · exact ⟨1949, 7, by norm_num⟩
  · exact ⟨1951, 7, by norm_num⟩
  · exact ⟨1933, 17, by norm_num⟩
  · exact ⟨1847, 61, by norm_num⟩
  · exact ⟨1949, 11, by norm_num⟩
  · exact ⟨1831, 71, by norm_num⟩
  · exact ⟨1889, 43, by norm_num⟩
  · exact ⟨1973, 2, by norm_num⟩
  · exact ⟨1973, 3, by norm_num⟩
  · exact ⟨1907, 37, by norm_num⟩
  · exact ⟨1973, 5, by norm_num⟩
  · exact ⟨1979, 3, by norm_num⟩
  · exact ⟨1193, 397, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases995 (i : ℕ) (lo : 995 ≤ i) (hi : i ≤ 1009) : Row i := by
  interval_cases i
  · exact ⟨1951, 19, by norm_num⟩
  · exact ⟨1789, 101, by norm_num⟩
  · exact ⟨1979, 7, by norm_num⟩
  · exact ⟨1973, 11, by norm_num⟩
  · exact ⟨1987, 5, by norm_num⟩
  · exact ⟨1637, 181, by norm_num⟩
  · exact ⟨1997, 2, by norm_num⟩
  · exact ⟨1789, 107, by norm_num⟩
  · exact ⟨1999, 3, by norm_num⟩
  · exact ⟨1949, 29, by norm_num⟩
  · exact ⟨2003, 3, by norm_num⟩
  · exact ⟨1949, 31, by norm_num⟩
  · exact ⟨1979, 17, by norm_num⟩
  · exact ⟨1933, 41, by norm_num⟩
  · exact ⟨2011, 3, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1010 (i : ℕ) (lo : 1010 ≤ i) (hi : i ≤ 1024) : Row i := by
  interval_cases i
  · exact ⟨1997, 11, by norm_num⟩
  · exact ⟨2017, 2, by norm_num⟩
  · exact ⟨2017, 3, by norm_num⟩
  · exact ⟨1999, 13, by norm_num⟩
  · exact ⟨2017, 5, by norm_num⟩
  · exact ⟨1871, 79, by norm_num⟩
  · exact ⟨2027, 2, by norm_num⟩
  · exact ⟨2029, 2, by norm_num⟩
  · exact ⟨1997, 19, by norm_num⟩
  · exact ⟨2011, 13, by norm_num⟩
  · exact ⟨1693, 173, by norm_num⟩
  · exact ⟨1787, 127, by norm_num⟩
  · exact ⟨2029, 7, by norm_num⟩
  · exact ⟨2011, 17, by norm_num⟩
  · exact ⟨1889, 79, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1025 (i : ℕ) (lo : 1025 ≤ i) (hi : i ≤ 1039) : Row i := by
  interval_cases i
  · exact ⟨2011, 19, by norm_num⟩
  · exact ⟨2017, 17, by norm_num⟩
  · exact ⟨1979, 37, by norm_num⟩
  · exact ⟨2017, 19, by norm_num⟩
  · exact ⟨1879, 89, by norm_num⟩
  · exact ⟨1973, 43, by norm_num⟩
  · exact ⟨1867, 97, by norm_num⟩
  · exact ⟨1801, 131, by norm_num⟩
  · exact ⟨2039, 13, by norm_num⟩
  · exact ⟨2053, 7, by norm_num⟩
  · exact ⟨2063, 3, by norm_num⟩
  · exact ⟨1913, 79, by norm_num⟩
  · exact ⟨2063, 5, by norm_num⟩
  · exact ⟨2069, 3, by norm_num⟩
  · exact ⟨2063, 7, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1040 (i : ℕ) (lo : 1040 ≤ i) (hi : i ≤ 1054) : Row i := by
  interval_cases i
  · exact ⟨1993, 43, by norm_num⟩
  · exact ⟨1879, 101, by norm_num⟩
  · exact ⟨2069, 7, by norm_num⟩
  · exact ⟨2039, 23, by norm_num⟩
  · exact ⟨2083, 2, by norm_num⟩
  · exact ⟨2027, 31, by norm_num⟩
  · exact ⟨2069, 11, by norm_num⟩
  · exact ⟨2089, 2, by norm_num⟩
  · exact ⟨1433, 331, by norm_num⟩
  · exact ⟨2087, 5, by norm_num⟩
  · exact ⟨1993, 53, by norm_num⟩
  · exact ⟨1823, 139, by norm_num⟩
  · exact ⟨2089, 7, by norm_num⟩
  · exact ⟨2099, 3, by norm_num⟩
  · exact ⟨1973, 67, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1055 (i : ℕ) (lo : 1055 ≤ i) (hi : i ≤ 1069) : Row i := by
  interval_cases i
  · exact ⟨1987, 61, by norm_num⟩
  · exact ⟨2029, 41, by norm_num⟩
  · exact ⟨1559, 277, by norm_num⟩
  · exact ⟨2111, 2, by norm_num⟩
  · exact ⟨2113, 2, by norm_num⟩
  · exact ⟨1733, 193, by norm_num⟩
  · exact ⟨2099, 11, by norm_num⟩
  · exact ⟨1741, 191, by norm_num⟩
  · exact ⟨2099, 13, by norm_num⟩
  · exact ⟨2113, 7, by norm_num⟩
  · exact ⟨1867, 131, by norm_num⟩
  · exact ⟨1913, 109, by norm_num⟩
  · exact ⟨1907, 113, by norm_num⟩
  · exact ⟨2129, 3, by norm_num⟩
  · exact ⟨2131, 3, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1070 (i : ℕ) (lo : 1070 ≤ i) (hi : i ≤ 1084) : Row i := by
  interval_cases i
  · exact ⟨1997, 71, by norm_num⟩
  · exact ⟨1999, 71, by norm_num⟩
  · exact ⟨2069, 37, by norm_num⟩
  · exact ⟨2141, 2, by norm_num⟩
  · exact ⟨2137, 5, by norm_num⟩
  · exact ⟨2143, 3, by norm_num⟩
  · exact ⟨2113, 19, by norm_num⟩
  · exact ⟨2131, 11, by norm_num⟩
  · exact ⟨2129, 13, by norm_num⟩
  · exact ⟨2153, 2, by norm_num⟩
  · exact ⟨2137, 11, by norm_num⟩
  · exact ⟨2087, 37, by norm_num⟩
  · exact ⟨2153, 5, by norm_num⟩
  · exact ⟨2143, 11, by norm_num⟩
  · exact ⟨1973, 97, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1085 (i : ℕ) (lo : 1085 ≤ i) (hi : i ≤ 1099) : Row i := by
  interval_cases i
  · exact ⟨2143, 13, by norm_num⟩
  · exact ⟨2089, 41, by norm_num⟩
  · exact ⟨2039, 67, by norm_num⟩
  · exact ⟨2137, 19, by norm_num⟩
  · exact ⟨2011, 83, by norm_num⟩
  · exact ⟨2153, 13, by norm_num⟩
  · exact ⟨2143, 19, by norm_num⟩
  · exact ⟨2017, 83, by norm_num⟩
  · exact ⟨2179, 3, by norm_num⟩
  · exact ⟨2153, 17, by norm_num⟩
  · exact ⟨2131, 29, by norm_num⟩
  · exact ⟨1913, 139, by norm_num⟩
  · exact ⟨2131, 31, by norm_num⟩
  · exact ⟨2113, 41, by norm_num⟩
  · exact ⟨2063, 67, by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 800 ≤ i) (hi : i ≤ 1099) : Row i := by
  by_cases hb800 : i ≤ 814
  · exact cases800 i (by omega) hb800
  by_cases hb815 : i ≤ 829
  · exact cases815 i (by omega) hb815
  by_cases hb830 : i ≤ 844
  · exact cases830 i (by omega) hb830
  by_cases hb845 : i ≤ 859
  · exact cases845 i (by omega) hb845
  by_cases hb860 : i ≤ 874
  · exact cases860 i (by omega) hb860
  by_cases hb875 : i ≤ 889
  · exact cases875 i (by omega) hb875
  by_cases hb890 : i ≤ 904
  · exact cases890 i (by omega) hb890
  by_cases hb905 : i ≤ 919
  · exact cases905 i (by omega) hb905
  by_cases hb920 : i ≤ 934
  · exact cases920 i (by omega) hb920
  by_cases hb935 : i ≤ 949
  · exact cases935 i (by omega) hb935
  by_cases hb950 : i ≤ 964
  · exact cases950 i (by omega) hb950
  by_cases hb965 : i ≤ 979
  · exact cases965 i (by omega) hb965
  by_cases hb980 : i ≤ 994
  · exact cases980 i (by omega) hb980
  by_cases hb995 : i ≤ 1009
  · exact cases995 i (by omega) hb995
  by_cases hb1010 : i ≤ 1024
  · exact cases1010 i (by omega) hb1010
  by_cases hb1025 : i ≤ 1039
  · exact cases1025 i (by omega) hb1025
  by_cases hb1040 : i ≤ 1054
  · exact cases1040 i (by omega) hb1040
  by_cases hb1055 : i ≤ 1069
  · exact cases1055 i (by omega) hb1055
  by_cases hb1070 : i ≤ 1084
  · exact cases1070 i (by omega) hb1070
  exact cases1085 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a218825_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi _
  exact allCases n (by omega) hhi
