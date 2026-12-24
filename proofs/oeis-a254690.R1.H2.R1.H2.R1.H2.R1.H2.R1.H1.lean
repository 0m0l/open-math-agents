import OMAReductions.R_oeis_a254690_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- A symmetric prime pair, and a prime pair at distance six bracketing its gap.
private abbrev Row (i : ℕ) : Prop :=
  ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p < q ∧ p+q = 2*i ∧ Nat.Prime r ∧ Nat.Prime (r+6) ∧ r < q-p ∧ q-p < r+6

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases901 (i : ℕ) (lo : 901 ≤ i) (hi : i ≤ 915) : Row i := by
  interval_cases i
  · exact ⟨349, 1453, 1103, by norm_num⟩
  · exact ⟨71, 1733, 1657, by norm_num⟩
  · exact ⟨29, 1777, 1747, by norm_num⟩
  · exact ⟨31, 1777, 1741, by norm_num⟩
  · exact ⟨101, 1709, 1607, by norm_num⟩
  · exact ⟨29, 1783, 1753, by norm_num⟩
  · exact ⟨13, 1801, 1783, by norm_num⟩
  · exact ⟨29, 1787, 1753, by norm_num⟩
  · exact ⟨17, 1801, 1783, by norm_num⟩
  · exact ⟨19, 1801, 1777, by norm_num⟩
  · exact ⟨263, 1559, 1291, by norm_num⟩
  · exact ⟨23, 1801, 1777, by norm_num⟩
  · exact ⟨37, 1789, 1747, by norm_num⟩
  · exact ⟨41, 1787, 1741, by norm_num⟩
  · exact ⟨41, 1789, 1747, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases916 (i : ℕ) (lo : 916 ≤ i) (hi : i ≤ 930) : Row i := by
  interval_cases i
  · exact ⟨43, 1789, 1741, by norm_num⟩
  · exact ⟨23, 1811, 1783, by norm_num⟩
  · exact ⟨47, 1789, 1741, by norm_num⟩
  · exact ⟨271, 1567, 1291, by norm_num⟩
  · exact ⟨29, 1811, 1777, by norm_num⟩
  · exact ⟨31, 1811, 1777, by norm_num⟩
  · exact ⟨43, 1801, 1753, by norm_num⟩
  · exact ⟨149, 1697, 1543, by norm_num⟩
  · exact ⟨47, 1801, 1753, by norm_num⟩
  · exact ⟨151, 1699, 1543, by norm_num⟩
  · exact ⟨419, 1433, 1013, by norm_num⟩
  · exact ⟨53, 1801, 1747, by norm_num⟩
  · exact ⟨79, 1777, 1693, by norm_num⟩
  · exact ⟨431, 1427, 991, by norm_num⟩
  · exact ⟨37, 1823, 1783, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases931 (i : ℕ) (lo : 931 ≤ i) (hi : i ≤ 945) : Row i := by
  interval_cases i
  · exact ⟨283, 1579, 1291, by norm_num⟩
  · exact ⟨41, 1823, 1777, by norm_num⟩
  · exact ⟨43, 1823, 1777, by norm_num⟩
  · exact ⟨127, 1741, 1613, by norm_num⟩
  · exact ⟨3, 1867, 1861, by norm_num⟩
  · exact ⟨5, 1867, 1861, by norm_num⟩
  · exact ⟨3, 1871, 1867, by norm_num⟩
  · exact ⟨3, 1873, 1867, by norm_num⟩
  · exact ⟨5, 1873, 1867, by norm_num⟩
  · exact ⟨3, 1877, 1871, by norm_num⟩
  · exact ⟨3, 1879, 1871, by norm_num⟩
  · exact ⟨5, 1879, 1871, by norm_num⟩
  · exact ⟨7, 1879, 1867, by norm_num⟩
  · exact ⟨11, 1877, 1861, by norm_num⟩
  · exact ⟨11, 1879, 1867, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases946 (i : ℕ) (lo : 946 ≤ i) (hi : i ≤ 960) : Row i := by
  interval_cases i
  · exact ⟨13, 1879, 1861, by norm_num⟩
  · exact ⟨71, 1823, 1747, by norm_num⟩
  · exact ⟨17, 1879, 1861, by norm_num⟩
  · exact ⟨331, 1567, 1231, by norm_num⟩
  · exact ⟨11, 1889, 1873, by norm_num⟩
  · exact ⟨13, 1889, 1871, by norm_num⟩
  · exact ⟨73, 1831, 1753, by norm_num⟩
  · exact ⟨17, 1889, 1867, by norm_num⟩
  · exact ⟨19, 1889, 1867, by norm_num⟩
  · exact ⟨3, 1907, 1901, by norm_num⟩
  · exact ⟨5, 1907, 1901, by norm_num⟩
  · exact ⟨67, 1847, 1777, by norm_num⟩
  · exact ⟨3, 1913, 1907, by norm_num⟩
  · exact ⟨5, 1913, 1907, by norm_num⟩
  · exact ⟨7, 1913, 1901, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases961 (i : ℕ) (lo : 961 ≤ i) (hi : i ≤ 975) : Row i := by
  interval_cases i
  · exact ⟨313, 1609, 1291, by norm_num⟩
  · exact ⟨11, 1913, 1901, by norm_num⟩
  · exact ⟨313, 1613, 1297, by norm_num⟩
  · exact ⟨151, 1777, 1621, by norm_num⟩
  · exact ⟨29, 1901, 1867, by norm_num⟩
  · exact ⟨31, 1901, 1867, by norm_num⟩
  · exact ⟨73, 1861, 1783, by norm_num⟩
  · exact ⟨29, 1907, 1873, by norm_num⟩
  · exact ⟨31, 1907, 1871, by norm_num⟩
  · exact ⟨79, 1861, 1777, by norm_num⟩
  · exact ⟨359, 1583, 1223, by norm_num⟩
  · exact ⟨37, 1907, 1867, by norm_num⟩
  · exact ⟨79, 1867, 1783, by norm_num⟩
  · exact ⟨41, 1907, 1861, by norm_num⟩
  · exact ⟨19, 1931, 1907, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases976 (i : ℕ) (lo : 976 ≤ i) (hi : i ≤ 990) : Row i := by
  interval_cases i
  · exact ⟨163, 1789, 1621, by norm_num⟩
  · exact ⟨23, 1931, 1907, by norm_num⟩
  · exact ⟨23, 1933, 1907, by norm_num⟩
  · exact ⟨331, 1627, 1291, by norm_num⟩
  · exact ⟨29, 1931, 1901, by norm_num⟩
  · exact ⟨29, 1933, 1901, by norm_num⟩
  · exact ⟨31, 1933, 1901, by norm_num⟩
  · exact ⟨89, 1877, 1783, by norm_num⟩
  · exact ⟨107, 1861, 1753, by norm_num⟩
  · exact ⟨109, 1861, 1747, by norm_num⟩
  · exact ⟨239, 1733, 1493, by norm_num⟩
  · exact ⟨97, 1877, 1777, by norm_num⟩
  · exact ⟨97, 1879, 1777, by norm_num⟩
  · exact ⟨491, 1487, 991, by norm_num⟩
  · exact ⟨101, 1879, 1777, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases991 (i : ℕ) (lo : 991 ≤ i) (hi : i ≤ 1005) : Row i := by
  interval_cases i
  · exact ⟨3, 1979, 1973, by norm_num⟩
  · exact ⟨5, 1979, 1973, by norm_num⟩
  · exact ⟨37, 1949, 1907, by norm_num⟩
  · exact ⟨331, 1657, 1321, by norm_num⟩
  · exact ⟨41, 1949, 1907, by norm_num⟩
  · exact ⟨41, 1951, 1907, by norm_num⟩
  · exact ⟨43, 1951, 1907, by norm_num⟩
  · exact ⟨3, 1993, 1987, by norm_num⟩
  · exact ⟨5, 1993, 1987, by norm_num⟩
  · exact ⟨3, 1997, 1993, by norm_num⟩
  · exact ⟨3, 1999, 1993, by norm_num⟩
  · exact ⟨5, 1999, 1993, by norm_num⟩
  · exact ⟨3, 2003, 1997, by norm_num⟩
  · exact ⟨5, 2003, 1993, by norm_num⟩
  · exact ⟨7, 2003, 1993, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1006 (i : ℕ) (lo : 1006 ≤ i) (hi : i ≤ 1020) : Row i := by
  interval_cases i
  · exact ⟨19, 1993, 1973, by norm_num⟩
  · exact ⟨11, 2003, 1987, by norm_num⟩
  · exact ⟨13, 2003, 1987, by norm_num⟩
  · exact ⟨397, 1621, 1223, by norm_num⟩
  · exact ⟨3, 2017, 2011, by norm_num⟩
  · exact ⟨5, 2017, 2011, by norm_num⟩
  · exact ⟨13, 2011, 1993, by norm_num⟩
  · exact ⟨137, 1889, 1747, by norm_num⟩
  · exact ⟨17, 2011, 1993, by norm_num⟩
  · exact ⟨19, 2011, 1987, by norm_num⟩
  · exact ⟨29, 2003, 1973, by norm_num⟩
  · exact ⟨17, 2017, 1997, by norm_num⟩
  · exact ⟨19, 2017, 1993, by norm_num⟩
  · exact ⟨11, 2027, 2011, by norm_num⟩
  · exact ⟨13, 2027, 2011, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1021 (i : ℕ) (lo : 1021 ≤ i) (hi : i ≤ 1035) : Row i := by
  interval_cases i
  · exact ⟨13, 2029, 2011, by norm_num⟩
  · exact ⟨71, 1973, 1901, by norm_num⟩
  · exact ⟨17, 2029, 2011, by norm_num⟩
  · exact ⟨37, 2011, 1973, by norm_num⟩
  · exact ⟨71, 1979, 1907, by norm_num⟩
  · exact ⟨73, 1979, 1901, by norm_num⟩
  · exact ⟨193, 1861, 1663, by norm_num⟩
  · exact ⟨29, 2027, 1993, by norm_num⟩
  · exact ⟨29, 2029, 1997, by norm_num⟩
  · exact ⟨31, 2029, 1993, by norm_num⟩
  · exact ⟨23, 2039, 2011, by norm_num⟩
  · exact ⟨37, 2027, 1987, by norm_num⟩
  · exact ⟨37, 2029, 1987, by norm_num⟩
  · exact ⟨257, 1811, 1553, by norm_num⟩
  · exact ⟨41, 2029, 1987, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1036 (i : ℕ) (lo : 1036 ≤ i) (hi : i ≤ 1050) : Row i := by
  interval_cases i
  · exact ⟨3, 2069, 2063, by norm_num⟩
  · exact ⟨5, 2069, 2063, by norm_num⟩
  · exact ⟨37, 2039, 1997, by norm_num⟩
  · exact ⟨421, 1657, 1231, by norm_num⟩
  · exact ⟨41, 2039, 1993, by norm_num⟩
  · exact ⟨43, 2039, 1993, by norm_num⟩
  · exact ⟨151, 1933, 1777, by norm_num⟩
  · exact ⟨47, 2039, 1987, by norm_num⟩
  · exact ⟨89, 1999, 1907, by norm_num⟩
  · exact ⟨3, 2087, 2081, by norm_num⟩
  · exact ⟨3, 2089, 2081, by norm_num⟩
  · exact ⟨5, 2089, 2081, by norm_num⟩
  · exact ⟨7, 2089, 2081, by norm_num⟩
  · exact ⟨17, 2081, 2063, by norm_num⟩
  · exact ⟨17, 2083, 2063, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1051 (i : ℕ) (lo : 1051 ≤ i) (hi : i ≤ 1065) : Row i := by
  interval_cases i
  · exact ⟨19, 2083, 2063, by norm_num⟩
  · exact ⟨101, 2003, 1901, by norm_num⟩
  · exact ⟨19, 2087, 2063, by norm_num⟩
  · exact ⟨241, 1867, 1621, by norm_num⟩
  · exact ⟨11, 2099, 2083, by norm_num⟩
  · exact ⟨13, 2099, 2081, by norm_num⟩
  · exact ⟨61, 2053, 1987, by norm_num⟩
  · exact ⟨17, 2099, 2081, by norm_num⟩
  · exact ⟨107, 2011, 1901, by norm_num⟩
  · exact ⟨109, 2011, 1901, by norm_num⟩
  · exact ⟨53, 2069, 2011, by norm_num⟩
  · exact ⟨61, 2063, 1997, by norm_num⟩
  · exact ⟨109, 2017, 1907, by norm_num⟩
  · exact ⟨131, 1997, 1861, by norm_num⟩
  · exact ⟨31, 2099, 2063, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1066 (i : ℕ) (lo : 1066 ≤ i) (hi : i ≤ 1080) : Row i := by
  interval_cases i
  · exact ⟨79, 2053, 1973, by norm_num⟩
  · exact ⟨23, 2111, 2083, by norm_num⟩
  · exact ⟨67, 2069, 1997, by norm_num⟩
  · exact ⟨571, 1567, 991, by norm_num⟩
  · exact ⟨3, 2137, 2131, by norm_num⟩
  · exact ⟨5, 2137, 2131, by norm_num⟩
  · exact ⟨3, 2141, 2137, by norm_num⟩
  · exact ⟨3, 2143, 2137, by norm_num⟩
  · exact ⟨5, 2143, 2137, by norm_num⟩
  · exact ⟨7, 2143, 2131, by norm_num⟩
  · exact ⟨89, 2063, 1973, by norm_num⟩
  · exact ⟨11, 2143, 2131, by norm_num⟩
  · exact ⟨127, 2029, 1901, by norm_num⟩
  · exact ⟨47, 2111, 2063, by norm_num⟩
  · exact ⟨47, 2113, 2063, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1081 (i : ℕ) (lo : 1081 ≤ i) (hi : i ≤ 1095) : Row i := by
  interval_cases i
  · exact ⟨73, 2089, 2011, by norm_num⟩
  · exact ⟨11, 2153, 2137, by norm_num⟩
  · exact ⟨13, 2153, 2137, by norm_num⟩
  · exact ⟨151, 2017, 1861, by norm_num⟩
  · exact ⟨17, 2153, 2131, by norm_num⟩
  · exact ⟨19, 2153, 2131, by norm_num⟩
  · exact ⟨43, 2131, 2083, by norm_num⟩
  · exact ⟨47, 2129, 2081, by norm_num⟩
  · exact ⟨47, 2131, 2081, by norm_num⟩
  · exact ⟨19, 2161, 2137, by norm_num⟩
  · exact ⟨83, 2099, 2011, by norm_num⟩
  · exact ⟨23, 2161, 2137, by norm_num⟩
  · exact ⟨97, 2089, 1987, by norm_num⟩
  · exact ⟨107, 2081, 1973, by norm_num⟩
  · exact ⟨29, 2161, 2131, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1096 (i : ℕ) (lo : 1096 ≤ i) (hi : i ≤ 1110) : Row i := by
  interval_cases i
  · exact ⟨109, 2083, 1973, by norm_num⟩
  · exact ⟨53, 2141, 2083, by norm_num⟩
  · exact ⟨97, 2099, 1997, by norm_num⟩
  · exact ⟨67, 2131, 2063, by norm_num⟩
  · exact ⟨59, 2141, 2081, by norm_num⟩
  · exact ⟨59, 2143, 2081, by norm_num⟩
  · exact ⟨61, 2143, 2081, by norm_num⟩
  · exact ⟨107, 2099, 1987, by norm_num⟩
  · exact ⟨71, 2137, 2063, by norm_num⟩
  · exact ⟨73, 2137, 2063, by norm_num⟩
  · exact ⟨173, 2039, 1861, by norm_num⟩
  · exact ⟨73, 2141, 2063, by norm_num⟩
  · exact ⟨3, 2213, 2207, by norm_num⟩
  · exact ⟨5, 2213, 2207, by norm_num⟩
  · exact ⟨41, 2179, 2137, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1111 (i : ℕ) (lo : 1111 ≤ i) (hi : i ≤ 1125) : Row i := by
  interval_cases i
  · exact ⟨43, 2179, 2131, by norm_num⟩
  · exact ⟨71, 2153, 2081, by norm_num⟩
  · exact ⟨47, 2179, 2131, by norm_num⟩
  · exact ⟨241, 1987, 1741, by norm_num⟩
  · exact ⟨281, 1949, 1663, by norm_num⟩
  · exact ⟨11, 2221, 2207, by norm_num⟩
  · exact ⟨13, 2221, 2207, by norm_num⟩
  · exact ⟨167, 2069, 1901, by norm_num⟩
  · exact ⟨227, 2011, 1783, by norm_num⟩
  · exact ⟨79, 2161, 2081, by norm_num⟩
  · exact ⟨89, 2153, 2063, by norm_num⟩
  · exact ⟨191, 2053, 1861, by norm_num⟩
  · exact ⟨3, 2243, 2237, by norm_num⟩
  · exact ⟨5, 2243, 2237, by norm_num⟩
  · exact ⟨137, 2113, 1973, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1126 (i : ℕ) (lo : 1126 ≤ i) (hi : i ≤ 1140) : Row i := by
  interval_cases i
  · exact ⟨139, 2113, 1973, by norm_num⟩
  · exact ⟨173, 2081, 1907, by norm_num⟩
  · exact ⟨127, 2129, 1997, by norm_num⟩
  · exact ⟨97, 2161, 2063, by norm_num⟩
  · exact ⟨131, 2129, 1993, by norm_num⟩
  · exact ⟨11, 2251, 2237, by norm_num⟩
  · exact ⟨13, 2251, 2237, by norm_num⟩
  · exact ⟨29, 2237, 2207, by norm_num⟩
  · exact ⟨29, 2239, 2207, by norm_num⟩
  · exact ⟨31, 2239, 2207, by norm_num⟩
  · exact ⟨359, 1913, 1553, by norm_num⟩
  · exact ⟨31, 2243, 2207, by norm_num⟩
  · exact ⟨3, 2273, 2267, by norm_num⟩
  · exact ⟨5, 2273, 2267, by norm_num⟩
  · exact ⟨73, 2207, 2131, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1141 (i : ℕ) (lo : 1141 ≤ i) (hi : i ≤ 1155) : Row i := by
  interval_cases i
  · exact ⟨499, 1783, 1283, by norm_num⟩
  · exact ⟨71, 2213, 2137, by norm_num⟩
  · exact ⟨73, 2213, 2137, by norm_num⟩
  · exact ⟨157, 2131, 1973, by norm_num⟩
  · exact ⟨3, 2287, 2281, by norm_num⟩
  · exact ⟨5, 2287, 2281, by norm_num⟩
  · exact ⟨13, 2281, 2267, by norm_num⟩
  · exact ⟨3, 2293, 2287, by norm_num⟩
  · exact ⟨5, 2293, 2287, by norm_num⟩
  · exact ⟨7, 2293, 2281, by norm_num⟩
  · exact ⟨5, 2297, 2287, by norm_num⟩
  · exact ⟨7, 2297, 2287, by norm_num⟩
  · exact ⟨19, 2287, 2267, by norm_num⟩
  · exact ⟨11, 2297, 2281, by norm_num⟩
  · exact ⟨13, 2297, 2281, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1156 (i : ℕ) (lo : 1156 ≤ i) (hi : i ≤ 1170) : Row i := by
  interval_cases i
  · exact ⟨223, 2089, 1861, by norm_num⟩
  · exact ⟨383, 1931, 1543, by norm_num⟩
  · exact ⟨23, 2293, 2267, by norm_num⟩
  · exact ⟨541, 1777, 1231, by norm_num⟩
  · exact ⟨281, 2039, 1753, by norm_num⟩
  · exact ⟨41, 2281, 2237, by norm_num⟩
  · exact ⟨43, 2281, 2237, by norm_num⟩
  · exact ⟨17, 2309, 2287, by norm_num⟩
  · exact ⟨19, 2309, 2287, by norm_num⟩
  · exact ⟨19, 2311, 2287, by norm_num⟩
  · exact ⟨23, 2309, 2281, by norm_num⟩
  · exact ⟨23, 2311, 2287, by norm_num⟩
  · exact ⟨97, 2239, 2137, by norm_num⟩
  · exact ⟨101, 2237, 2131, by norm_num⟩
  · exact ⟨29, 2311, 2281, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1171 (i : ℕ) (lo : 1171 ≤ i) (hi : i ≤ 1185) : Row i := by
  interval_cases i
  · exact ⟨3, 2339, 2333, by norm_num⟩
  · exact ⟨3, 2341, 2333, by norm_num⟩
  · exact ⟨5, 2341, 2333, by norm_num⟩
  · exact ⟨7, 2341, 2333, by norm_num⟩
  · exact ⟨3, 2347, 2341, by norm_num⟩
  · exact ⟨5, 2347, 2341, by norm_num⟩
  · exact ⟨43, 2311, 2267, by norm_num⟩
  · exact ⟨5, 2351, 2341, by norm_num⟩
  · exact ⟨7, 2351, 2341, by norm_num⟩
  · exact ⟨3, 2357, 2351, by norm_num⟩
  · exact ⟨5, 2357, 2351, by norm_num⟩
  · exact ⟨13, 2351, 2333, by norm_num⟩
  · exact ⟨79, 2287, 2207, by norm_num⟩
  · exact ⟨11, 2357, 2341, by norm_num⟩
  · exact ⟨13, 2357, 2341, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1186 (i : ℕ) (lo : 1186 ≤ i) (hi : i ≤ 1200) : Row i := by
  interval_cases i
  · exact ⟨373, 1999, 1621, by norm_num⟩
  · exact ⟨41, 2333, 2287, by norm_num⟩
  · exact ⟨19, 2357, 2333, by norm_num⟩
  · exact ⟨157, 2221, 2063, by norm_num⟩
  · exact ⟨3, 2377, 2371, by norm_num⟩
  · exact ⟨5, 2377, 2371, by norm_num⟩
  · exact ⟨3, 2381, 2377, by norm_num⟩
  · exact ⟨3, 2383, 2377, by norm_num⟩
  · exact ⟨5, 2383, 2377, by norm_num⟩
  · exact ⟨7, 2383, 2371, by norm_num⟩
  · exact ⟨3, 2389, 2383, by norm_num⟩
  · exact ⟨5, 2389, 2383, by norm_num⟩
  · exact ⟨7, 2389, 2377, by norm_num⟩
  · exact ⟨5, 2393, 2383, by norm_num⟩
  · exact ⟨7, 2393, 2383, by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 901 ≤ i) (hi : i ≤ 1200) : Row i := by
  by_cases hb901 : i ≤ 915
  · exact cases901 i (by omega) hb901
  by_cases hb916 : i ≤ 930
  · exact cases916 i (by omega) hb916
  by_cases hb931 : i ≤ 945
  · exact cases931 i (by omega) hb931
  by_cases hb946 : i ≤ 960
  · exact cases946 i (by omega) hb946
  by_cases hb961 : i ≤ 975
  · exact cases961 i (by omega) hb961
  by_cases hb976 : i ≤ 990
  · exact cases976 i (by omega) hb976
  by_cases hb991 : i ≤ 1005
  · exact cases991 i (by omega) hb991
  by_cases hb1006 : i ≤ 1020
  · exact cases1006 i (by omega) hb1006
  by_cases hb1021 : i ≤ 1035
  · exact cases1021 i (by omega) hb1021
  by_cases hb1036 : i ≤ 1050
  · exact cases1036 i (by omega) hb1036
  by_cases hb1051 : i ≤ 1065
  · exact cases1051 i (by omega) hb1051
  by_cases hb1066 : i ≤ 1080
  · exact cases1066 i (by omega) hb1066
  by_cases hb1081 : i ≤ 1095
  · exact cases1081 i (by omega) hb1081
  by_cases hb1096 : i ≤ 1110
  · exact cases1096 i (by omega) hb1096
  by_cases hb1111 : i ≤ 1125
  · exact cases1111 i (by omega) hb1111
  by_cases hb1126 : i ≤ 1140
  · exact cases1126 i (by omega) hb1126
  by_cases hb1141 : i ≤ 1155
  · exact cases1141 i (by omega) hb1141
  by_cases hb1156 : i ≤ 1170
  · exact cases1156 i (by omega) hb1156
  by_cases hb1171 : i ≤ 1185
  · exact cases1171 i (by omega) hb1171
  exact cases1186 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a254690_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi _
  exact allCases n (by omega) hhi
