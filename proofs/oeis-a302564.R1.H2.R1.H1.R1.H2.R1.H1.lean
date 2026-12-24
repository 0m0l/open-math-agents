import OMAReductions.R_oeis_a302564_R1_H2_R1_H1_R1_H2_R1

-- The second residue class determines the search variable b.
private abbrev Row (i : ℕ) : Prop :=
  ∃ a b : ℕ, a + 2*b + 1 = i ∧ (6*a+5).Prime ∧ (6*b+1).Prime

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1867 (i : ℕ) (lo : 1867 ≤ i) (hi : i ≤ 1881) : Row i := by
  interval_cases i
  · exact ⟨1862, 2, by norm_num⟩
  · exact ⟨1861, 3, by norm_num⟩
  · exact ⟨1862, 3, by norm_num⟩
  · exact ⟨1859, 5, by norm_num⟩
  · exact ⟨1868, 1, by norm_num⟩
  · exact ⟨1861, 5, by norm_num⟩
  · exact ⟨1868, 2, by norm_num⟩
  · exact ⟨1861, 6, by norm_num⟩
  · exact ⟨1868, 3, by norm_num⟩
  · exact ⟨1873, 1, by norm_num⟩
  · exact ⟨1862, 7, by norm_num⟩
  · exact ⟨1873, 2, by norm_num⟩
  · exact ⟨1876, 1, by norm_num⟩
  · exact ⟨1873, 3, by norm_num⟩
  · exact ⟨1878, 1, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1882 (i : ℕ) (lo : 1882 ≤ i) (hi : i ≤ 1896) : Row i := by
  interval_cases i
  · exact ⟨1879, 1, by norm_num⟩
  · exact ⟨1878, 2, by norm_num⟩
  · exact ⟨1879, 2, by norm_num⟩
  · exact ⟨1878, 3, by norm_num⟩
  · exact ⟨1879, 3, by norm_num⟩
  · exact ⟨1876, 5, by norm_num⟩
  · exact ⟨1873, 7, by norm_num⟩
  · exact ⟨1886, 1, by norm_num⟩
  · exact ⟨1879, 5, by norm_num⟩
  · exact ⟨1886, 2, by norm_num⟩
  · exact ⟨1879, 6, by norm_num⟩
  · exact ⟨1886, 3, by norm_num⟩
  · exact ⟨1891, 1, by norm_num⟩
  · exact ⟨1868, 13, by norm_num⟩
  · exact ⟨1891, 2, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1897 (i : ℕ) (lo : 1897 ≤ i) (hi : i ≤ 1911) : Row i := by
  interval_cases i
  · exact ⟨1894, 1, by norm_num⟩
  · exact ⟨1891, 3, by norm_num⟩
  · exact ⟨1894, 2, by norm_num⟩
  · exact ⟨1879, 10, by norm_num⟩
  · exact ⟨1898, 1, by norm_num⟩
  · exact ⟨1899, 1, by norm_num⟩
  · exact ⟨1898, 2, by norm_num⟩
  · exact ⟨1901, 1, by norm_num⟩
  · exact ⟨1898, 3, by norm_num⟩
  · exact ⟨1903, 1, by norm_num⟩
  · exact ⟨1894, 6, by norm_num⟩
  · exact ⟨1903, 2, by norm_num⟩
  · exact ⟨1898, 5, by norm_num⟩
  · exact ⟨1907, 1, by norm_num⟩
  · exact ⟨1898, 6, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1912 (i : ℕ) (lo : 1912 ≤ i) (hi : i ≤ 1926) : Row i := by
  interval_cases i
  · exact ⟨1907, 2, by norm_num⟩
  · exact ⟨1898, 7, by norm_num⟩
  · exact ⟨1911, 1, by norm_num⟩
  · exact ⟨1894, 10, by norm_num⟩
  · exact ⟨1913, 1, by norm_num⟩
  · exact ⟨1914, 1, by norm_num⟩
  · exact ⟨1913, 2, by norm_num⟩
  · exact ⟨1914, 2, by norm_num⟩
  · exact ⟨1913, 3, by norm_num⟩
  · exact ⟨1914, 3, by norm_num⟩
  · exact ⟨1919, 1, by norm_num⟩
  · exact ⟨1898, 12, by norm_num⟩
  · exact ⟨1919, 2, by norm_num⟩
  · exact ⟨1914, 5, by norm_num⟩
  · exact ⟨1919, 3, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1927 (i : ℕ) (lo : 1927 ≤ i) (hi : i ≤ 1941) : Row i := by
  interval_cases i
  · exact ⟨1924, 1, by norm_num⟩
  · exact ⟨1913, 7, by norm_num⟩
  · exact ⟨1924, 2, by norm_num⟩
  · exact ⟨1919, 5, by norm_num⟩
  · exact ⟨1924, 3, by norm_num⟩
  · exact ⟨1929, 1, by norm_num⟩
  · exact ⟨1898, 17, by norm_num⟩
  · exact ⟨1929, 2, by norm_num⟩
  · exact ⟨1932, 1, by norm_num⟩
  · exact ⟨1929, 3, by norm_num⟩
  · exact ⟨1932, 2, by norm_num⟩
  · exact ⟨1913, 12, by norm_num⟩
  · exact ⟨1936, 1, by norm_num⟩
  · exact ⟨1929, 5, by norm_num⟩
  · exact ⟨1938, 1, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1942 (i : ℕ) (lo : 1942 ≤ i) (hi : i ≤ 1956) : Row i := by
  interval_cases i
  · exact ⟨1929, 6, by norm_num⟩
  · exact ⟨1938, 2, by norm_num⟩
  · exact ⟨1929, 7, by norm_num⟩
  · exact ⟨1942, 1, by norm_num⟩
  · exact ⟨1919, 13, by norm_num⟩
  · exact ⟨1942, 2, by norm_num⟩
  · exact ⟨1913, 17, by norm_num⟩
  · exact ⟨1946, 1, by norm_num⟩
  · exact ⟨1929, 10, by norm_num⟩
  · exact ⟨1946, 2, by norm_num⟩
  · exact ⟨1949, 1, by norm_num⟩
  · exact ⟨1946, 3, by norm_num⟩
  · exact ⟨1949, 2, by norm_num⟩
  · exact ⟨1952, 1, by norm_num⟩
  · exact ⟨1949, 3, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1957 (i : ℕ) (lo : 1957 ≤ i) (hi : i ≤ 1971) : Row i := by
  interval_cases i
  · exact ⟨1952, 2, by norm_num⟩
  · exact ⟨1911, 23, by norm_num⟩
  · exact ⟨1952, 3, by norm_num⟩
  · exact ⟨1949, 5, by norm_num⟩
  · exact ⟨1946, 7, by norm_num⟩
  · exact ⟨1949, 6, by norm_num⟩
  · exact ⟨1952, 5, by norm_num⟩
  · exact ⟨1949, 7, by norm_num⟩
  · exact ⟨1962, 1, by norm_num⟩
  · exact ⟨1963, 1, by norm_num⟩
  · exact ⟨1964, 1, by norm_num⟩
  · exact ⟨1963, 2, by norm_num⟩
  · exact ⟨1966, 1, by norm_num⟩
  · exact ⟨1967, 1, by norm_num⟩
  · exact ⟨1968, 1, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1972 (i : ℕ) (lo : 1972 ≤ i) (hi : i ≤ 1986) : Row i := by
  interval_cases i
  · exact ⟨1967, 2, by norm_num⟩
  · exact ⟨1968, 2, by norm_num⟩
  · exact ⟨1971, 1, by norm_num⟩
  · exact ⟨1968, 3, by norm_num⟩
  · exact ⟨1971, 2, by norm_num⟩
  · exact ⟨1966, 5, by norm_num⟩
  · exact ⟨1971, 3, by norm_num⟩
  · exact ⟨1968, 5, by norm_num⟩
  · exact ⟨1977, 1, by norm_num⟩
  · exact ⟨1968, 6, by norm_num⟩
  · exact ⟨1977, 2, by norm_num⟩
  · exact ⟨1968, 7, by norm_num⟩
  · exact ⟨1977, 3, by norm_num⟩
  · exact ⟨1982, 1, by norm_num⟩
  · exact ⟨1983, 1, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1987 (i : ℕ) (lo : 1987 ≤ i) (hi : i ≤ 2001) : Row i := by
  interval_cases i
  · exact ⟨1984, 1, by norm_num⟩
  · exact ⟨1983, 2, by norm_num⟩
  · exact ⟨1984, 2, by norm_num⟩
  · exact ⟨1987, 1, by norm_num⟩
  · exact ⟨1988, 1, by norm_num⟩
  · exact ⟨1989, 1, by norm_num⟩
  · exact ⟨1988, 2, by norm_num⟩
  · exact ⟨1989, 2, by norm_num⟩
  · exact ⟨1988, 3, by norm_num⟩
  · exact ⟨1989, 3, by norm_num⟩
  · exact ⟨1994, 1, by norm_num⟩
  · exact ⟨1987, 5, by norm_num⟩
  · exact ⟨1996, 1, by norm_num⟩
  · exact ⟨1997, 1, by norm_num⟩
  · exact ⟨1996, 2, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2002 (i : ℕ) (lo : 2002 ≤ i) (hi : i ≤ 2016) : Row i := by
  interval_cases i
  · exact ⟨1997, 2, by norm_num⟩
  · exact ⟨1996, 3, by norm_num⟩
  · exact ⟨2001, 1, by norm_num⟩
  · exact ⟨1994, 5, by norm_num⟩
  · exact ⟨2001, 2, by norm_num⟩
  · exact ⟨1996, 5, by norm_num⟩
  · exact ⟨2001, 3, by norm_num⟩
  · exact ⟨2006, 1, by norm_num⟩
  · exact ⟨1997, 6, by norm_num⟩
  · exact ⟨2006, 2, by norm_num⟩
  · exact ⟨2001, 5, by norm_num⟩
  · exact ⟨2006, 3, by norm_num⟩
  · exact ⟨2011, 1, by norm_num⟩
  · exact ⟨1994, 10, by norm_num⟩
  · exact ⟨2011, 2, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2017 (i : ℕ) (lo : 2017 ≤ i) (hi : i ≤ 2031) : Row i := by
  interval_cases i
  · exact ⟨2006, 5, by norm_num⟩
  · exact ⟨2011, 3, by norm_num⟩
  · exact ⟨2016, 1, by norm_num⟩
  · exact ⟨2017, 1, by norm_num⟩
  · exact ⟨2018, 1, by norm_num⟩
  · exact ⟨2019, 1, by norm_num⟩
  · exact ⟨2018, 2, by norm_num⟩
  · exact ⟨2019, 2, by norm_num⟩
  · exact ⟨2018, 3, by norm_num⟩
  · exact ⟨2023, 1, by norm_num⟩
  · exact ⟨2024, 1, by norm_num⟩
  · exact ⟨2023, 2, by norm_num⟩
  · exact ⟨2026, 1, by norm_num⟩
  · exact ⟨2023, 3, by norm_num⟩
  · exact ⟨2026, 2, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2032 (i : ℕ) (lo : 2032 ≤ i) (hi : i ≤ 2046) : Row i := by
  interval_cases i
  · exact ⟨2019, 6, by norm_num⟩
  · exact ⟨2026, 3, by norm_num⟩
  · exact ⟨2023, 5, by norm_num⟩
  · exact ⟨2032, 1, by norm_num⟩
  · exact ⟨2033, 1, by norm_num⟩
  · exact ⟨2032, 2, by norm_num⟩
  · exact ⟨2033, 2, by norm_num⟩
  · exact ⟨2032, 3, by norm_num⟩
  · exact ⟨2037, 1, by norm_num⟩
  · exact ⟨2026, 7, by norm_num⟩
  · exact ⟨2039, 1, by norm_num⟩
  · exact ⟨2032, 5, by norm_num⟩
  · exact ⟨2041, 1, by norm_num⟩
  · exact ⟨2032, 6, by norm_num⟩
  · exact ⟨2043, 1, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2047 (i : ℕ) (lo : 2047 ≤ i) (hi : i ≤ 2061) : Row i := by
  interval_cases i
  · exact ⟨2044, 1, by norm_num⟩
  · exact ⟨2043, 2, by norm_num⟩
  · exact ⟨2046, 1, by norm_num⟩
  · exact ⟨2043, 3, by norm_num⟩
  · exact ⟨2046, 2, by norm_num⟩
  · exact ⟨2041, 5, by norm_num⟩
  · exact ⟨2046, 3, by norm_num⟩
  · exact ⟨2043, 5, by norm_num⟩
  · exact ⟨2044, 5, by norm_num⟩
  · exact ⟨2053, 1, by norm_num⟩
  · exact ⟨2054, 1, by norm_num⟩
  · exact ⟨2053, 2, by norm_num⟩
  · exact ⟨2054, 2, by norm_num⟩
  · exact ⟨2057, 1, by norm_num⟩
  · exact ⟨2054, 3, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2062 (i : ℕ) (lo : 2062 ≤ i) (hi : i ≤ 2076) : Row i := by
  interval_cases i
  · exact ⟨2057, 2, by norm_num⟩
  · exact ⟨2026, 18, by norm_num⟩
  · exact ⟨2057, 3, by norm_num⟩
  · exact ⟨2062, 1, by norm_num⟩
  · exact ⟨2053, 6, by norm_num⟩
  · exact ⟨2062, 2, by norm_num⟩
  · exact ⟨2057, 5, by norm_num⟩
  · exact ⟨2066, 1, by norm_num⟩
  · exact ⟨2057, 6, by norm_num⟩
  · exact ⟨2068, 1, by norm_num⟩
  · exact ⟨2057, 7, by norm_num⟩
  · exact ⟨2068, 2, by norm_num⟩
  · exact ⟨2053, 10, by norm_num⟩
  · exact ⟨2072, 1, by norm_num⟩
  · exact ⟨2053, 11, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2077 (i : ℕ) (lo : 2077 ≤ i) (hi : i ≤ 2091) : Row i := by
  interval_cases i
  · exact ⟨2072, 2, by norm_num⟩
  · exact ⟨2057, 10, by norm_num⟩
  · exact ⟨2072, 3, by norm_num⟩
  · exact ⟨2057, 11, by norm_num⟩
  · exact ⟨2078, 1, by norm_num⟩
  · exact ⟨2079, 1, by norm_num⟩
  · exact ⟨2078, 2, by norm_num⟩
  · exact ⟨2081, 1, by norm_num⟩
  · exact ⟨2082, 1, by norm_num⟩
  · exact ⟨2083, 1, by norm_num⟩
  · exact ⟨2082, 2, by norm_num⟩
  · exact ⟨2083, 2, by norm_num⟩
  · exact ⟨2082, 3, by norm_num⟩
  · exact ⟨2087, 1, by norm_num⟩
  · exact ⟨2078, 6, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2092 (i : ℕ) (lo : 2092 ≤ i) (hi : i ≤ 2106) : Row i := by
  interval_cases i
  · exact ⟨2089, 1, by norm_num⟩
  · exact ⟨2082, 5, by norm_num⟩
  · exact ⟨2089, 2, by norm_num⟩
  · exact ⟨2082, 6, by norm_num⟩
  · exact ⟨2089, 3, by norm_num⟩
  · exact ⟨2094, 1, by norm_num⟩
  · exact ⟨2087, 5, by norm_num⟩
  · exact ⟨2094, 2, by norm_num⟩
  · exact ⟨2089, 5, by norm_num⟩
  · exact ⟨2094, 3, by norm_num⟩
  · exact ⟨2089, 6, by norm_num⟩
  · exact ⟨2082, 10, by norm_num⟩
  · exact ⟨2101, 1, by norm_num⟩
  · exact ⟨2094, 5, by norm_num⟩
  · exact ⟨2101, 2, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2107 (i : ℕ) (lo : 2107 ≤ i) (hi : i ≤ 2121) : Row i := by
  interval_cases i
  · exact ⟨2094, 6, by norm_num⟩
  · exact ⟨2101, 3, by norm_num⟩
  · exact ⟨2106, 1, by norm_num⟩
  · exact ⟨2107, 1, by norm_num⟩
  · exact ⟨2108, 1, by norm_num⟩
  · exact ⟨2109, 1, by norm_num⟩
  · exact ⟨2108, 2, by norm_num⟩
  · exact ⟨2111, 1, by norm_num⟩
  · exact ⟨2108, 3, by norm_num⟩
  · exact ⟨2111, 2, by norm_num⟩
  · exact ⟨2114, 1, by norm_num⟩
  · exact ⟨2111, 3, by norm_num⟩
  · exact ⟨2114, 2, by norm_num⟩
  · exact ⟨2109, 5, by norm_num⟩
  · exact ⟨2118, 1, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2122 (i : ℕ) (lo : 2122 ≤ i) (hi : i ≤ 2136) : Row i := by
  interval_cases i
  · exact ⟨2111, 5, by norm_num⟩
  · exact ⟨2118, 2, by norm_num⟩
  · exact ⟨2111, 6, by norm_num⟩
  · exact ⟨2118, 3, by norm_num⟩
  · exact ⟨2123, 1, by norm_num⟩
  · exact ⟨2114, 6, by norm_num⟩
  · exact ⟨2123, 2, by norm_num⟩
  · exact ⟨2118, 5, by norm_num⟩
  · exact ⟨2123, 3, by norm_num⟩
  · exact ⟨2118, 6, by norm_num⟩
  · exact ⟨2111, 10, by norm_num⟩
  · exact ⟨2118, 7, by norm_num⟩
  · exact ⟨2131, 1, by norm_num⟩
  · exact ⟨2114, 10, by norm_num⟩
  · exact ⟨2131, 2, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2137 (i : ℕ) (lo : 2137 ≤ i) (hi : i ≤ 2151) : Row i := by
  interval_cases i
  · exact ⟨2134, 1, by norm_num⟩
  · exact ⟨2131, 3, by norm_num⟩
  · exact ⟨2136, 1, by norm_num⟩
  · exact ⟨2107, 16, by norm_num⟩
  · exact ⟨2136, 2, by norm_num⟩
  · exact ⟨2131, 5, by norm_num⟩
  · exact ⟨2136, 3, by norm_num⟩
  · exact ⟨2131, 6, by norm_num⟩
  · exact ⟨2134, 5, by norm_num⟩
  · exact ⟨2131, 7, by norm_num⟩
  · exact ⟨2136, 5, by norm_num⟩
  · exact ⟨2123, 12, by norm_num⟩
  · exact ⟨2136, 6, by norm_num⟩
  · exact ⟨2123, 13, by norm_num⟩
  · exact ⟨2148, 1, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2152 (i : ℕ) (lo : 2152 ≤ i) (hi : i ≤ 2166) : Row i := by
  interval_cases i
  · exact ⟨2149, 1, by norm_num⟩
  · exact ⟨2148, 2, by norm_num⟩
  · exact ⟨2151, 1, by norm_num⟩
  · exact ⟨2152, 1, by norm_num⟩
  · exact ⟨2153, 1, by norm_num⟩
  · exact ⟨2152, 2, by norm_num⟩
  · exact ⟨2153, 2, by norm_num⟩
  · exact ⟨2156, 1, by norm_num⟩
  · exact ⟨2153, 3, by norm_num⟩
  · exact ⟨2158, 1, by norm_num⟩
  · exact ⟨2159, 1, by norm_num⟩
  · exact ⟨2158, 2, by norm_num⟩
  · exact ⟨2159, 2, by norm_num⟩
  · exact ⟨2158, 3, by norm_num⟩
  · exact ⟨2163, 1, by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 1867 ≤ i) (hi : i ≤ 2166) : Row i := by
  by_cases hb1867 : i ≤ 1881
  · exact cases1867 i (by omega) hb1867
  by_cases hb1882 : i ≤ 1896
  · exact cases1882 i (by omega) hb1882
  by_cases hb1897 : i ≤ 1911
  · exact cases1897 i (by omega) hb1897
  by_cases hb1912 : i ≤ 1926
  · exact cases1912 i (by omega) hb1912
  by_cases hb1927 : i ≤ 1941
  · exact cases1927 i (by omega) hb1927
  by_cases hb1942 : i ≤ 1956
  · exact cases1942 i (by omega) hb1942
  by_cases hb1957 : i ≤ 1971
  · exact cases1957 i (by omega) hb1957
  by_cases hb1972 : i ≤ 1986
  · exact cases1972 i (by omega) hb1972
  by_cases hb1987 : i ≤ 2001
  · exact cases1987 i (by omega) hb1987
  by_cases hb2002 : i ≤ 2016
  · exact cases2002 i (by omega) hb2002
  by_cases hb2017 : i ≤ 2031
  · exact cases2017 i (by omega) hb2017
  by_cases hb2032 : i ≤ 2046
  · exact cases2032 i (by omega) hb2032
  by_cases hb2047 : i ≤ 2061
  · exact cases2047 i (by omega) hb2047
  by_cases hb2062 : i ≤ 2076
  · exact cases2062 i (by omega) hb2062
  by_cases hb2077 : i ≤ 2091
  · exact cases2077 i (by omega) hb2077
  by_cases hb2092 : i ≤ 2106
  · exact cases2092 i (by omega) hb2092
  by_cases hb2107 : i ≤ 2121
  · exact cases2107 i (by omega) hb2107
  by_cases hb2122 : i ≤ 2136
  · exact cases2122 i (by omega) hb2122
  by_cases hb2137 : i ≤ 2151
  · exact cases2137 i (by omega) hb2137
  exact cases2152 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a302564_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro n hl hh
  exact allCases n (by omega) hh
