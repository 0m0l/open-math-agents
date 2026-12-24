import OMAReductions.R_oeis_a302564_R1_H2_R1_H3_R1_H2_R1

-- The second residue class determines the search variable b.
private abbrev Row (i : ℕ) : Prop :=
  ∃ a b : ℕ, a + 2*b + 1 = i ∧ (6*a+1).Prime ∧ (6*b+5).Prime

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1867 (i : ℕ) (lo : 1867 ≤ i) (hi : i ≤ 1881) : Row i := by
  interval_cases i
  · exact ⟨1866, 0, by norm_num⟩
  · exact ⟨1855, 6, by norm_num⟩
  · exact ⟨1866, 1, by norm_num⟩
  · exact ⟨1855, 7, by norm_num⟩
  · exact ⟨1866, 2, by norm_num⟩
  · exact ⟨1855, 8, by norm_num⟩
  · exact ⟨1866, 3, by norm_num⟩
  · exact ⟨1873, 0, by norm_num⟩
  · exact ⟨1866, 4, by norm_num⟩
  · exact ⟨1875, 0, by norm_num⟩
  · exact ⟨1876, 0, by norm_num⟩
  · exact ⟨1875, 1, by norm_num⟩
  · exact ⟨1876, 1, by norm_num⟩
  · exact ⟨1875, 2, by norm_num⟩
  · exact ⟨1876, 2, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1882 (i : ℕ) (lo : 1882 ≤ i) (hi : i ≤ 1896) : Row i := by
  interval_cases i
  · exact ⟨1881, 0, by norm_num⟩
  · exact ⟨1876, 3, by norm_num⟩
  · exact ⟨1883, 0, by norm_num⟩
  · exact ⟨1876, 4, by norm_num⟩
  · exact ⟨1885, 0, by norm_num⟩
  · exact ⟨1886, 0, by norm_num⟩
  · exact ⟨1885, 1, by norm_num⟩
  · exact ⟨1888, 0, by norm_num⟩
  · exact ⟨1885, 2, by norm_num⟩
  · exact ⟨1888, 1, by norm_num⟩
  · exact ⟨1885, 3, by norm_num⟩
  · exact ⟨1892, 0, by norm_num⟩
  · exact ⟨1885, 4, by norm_num⟩
  · exact ⟨1892, 1, by norm_num⟩
  · exact ⟨1883, 6, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1897 (i : ℕ) (lo : 1897 ≤ i) (hi : i ≤ 1911) : Row i := by
  interval_cases i
  · exact ⟨1892, 2, by norm_num⟩
  · exact ⟨1897, 0, by norm_num⟩
  · exact ⟨1892, 3, by norm_num⟩
  · exact ⟨1897, 1, by norm_num⟩
  · exact ⟨1892, 4, by norm_num⟩
  · exact ⟨1897, 2, by norm_num⟩
  · exact ⟨1888, 7, by norm_num⟩
  · exact ⟨1897, 3, by norm_num⟩
  · exact ⟨1892, 6, by norm_num⟩
  · exact ⟨1897, 4, by norm_num⟩
  · exact ⟨1906, 0, by norm_num⟩
  · exact ⟨1907, 0, by norm_num⟩
  · exact ⟨1906, 1, by norm_num⟩
  · exact ⟨1907, 1, by norm_num⟩
  · exact ⟨1906, 2, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1912 (i : ℕ) (lo : 1912 ≤ i) (hi : i ≤ 1926) : Row i := by
  interval_cases i
  · exact ⟨1911, 0, by norm_num⟩
  · exact ⟨1906, 3, by norm_num⟩
  · exact ⟨1911, 1, by norm_num⟩
  · exact ⟨1906, 4, by norm_num⟩
  · exact ⟨1915, 0, by norm_num⟩
  · exact ⟨1916, 0, by norm_num⟩
  · exact ⟨1917, 0, by norm_num⟩
  · exact ⟨1916, 1, by norm_num⟩
  · exact ⟨1917, 1, by norm_num⟩
  · exact ⟨1916, 2, by norm_num⟩
  · exact ⟨1921, 0, by norm_num⟩
  · exact ⟨1916, 3, by norm_num⟩
  · exact ⟨1921, 1, by norm_num⟩
  · exact ⟨1916, 4, by norm_num⟩
  · exact ⟨1925, 0, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1927 (i : ℕ) (lo : 1927 ≤ i) (hi : i ≤ 1941) : Row i := by
  interval_cases i
  · exact ⟨1892, 17, by norm_num⟩
  · exact ⟨1925, 1, by norm_num⟩
  · exact ⟨1916, 6, by norm_num⟩
  · exact ⟨1925, 2, by norm_num⟩
  · exact ⟨1916, 7, by norm_num⟩
  · exact ⟨1931, 0, by norm_num⟩
  · exact ⟨1932, 0, by norm_num⟩
  · exact ⟨1931, 1, by norm_num⟩
  · exact ⟨1932, 1, by norm_num⟩
  · exact ⟨1931, 2, by norm_num⟩
  · exact ⟨1936, 0, by norm_num⟩
  · exact ⟨1931, 3, by norm_num⟩
  · exact ⟨1936, 1, by norm_num⟩
  · exact ⟨1931, 4, by norm_num⟩
  · exact ⟨1936, 2, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1942 (i : ℕ) (lo : 1942 ≤ i) (hi : i ≤ 1956) : Row i := by
  interval_cases i
  · exact ⟨1925, 8, by norm_num⟩
  · exact ⟨1936, 3, by norm_num⟩
  · exact ⟨1931, 6, by norm_num⟩
  · exact ⟨1936, 4, by norm_num⟩
  · exact ⟨1931, 7, by norm_num⟩
  · exact ⟨1946, 0, by norm_num⟩
  · exact ⟨1931, 8, by norm_num⟩
  · exact ⟨1948, 0, by norm_num⟩
  · exact ⟨1931, 9, by norm_num⟩
  · exact ⟨1950, 0, by norm_num⟩
  · exact ⟨1925, 13, by norm_num⟩
  · exact ⟨1950, 1, by norm_num⟩
  · exact ⟨1953, 0, by norm_num⟩
  · exact ⟨1950, 2, by norm_num⟩
  · exact ⟨1955, 0, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1957 (i : ℕ) (lo : 1957 ≤ i) (hi : i ≤ 1971) : Row i := by
  interval_cases i
  · exact ⟨1950, 3, by norm_num⟩
  · exact ⟨1957, 0, by norm_num⟩
  · exact ⟨1950, 4, by norm_num⟩
  · exact ⟨1957, 1, by norm_num⟩
  · exact ⟨1948, 6, by norm_num⟩
  · exact ⟨1957, 2, by norm_num⟩
  · exact ⟨1950, 6, by norm_num⟩
  · exact ⟨1963, 0, by norm_num⟩
  · exact ⟨1950, 7, by norm_num⟩
  · exact ⟨1963, 1, by norm_num⟩
  · exact ⟨1950, 8, by norm_num⟩
  · exact ⟨1963, 2, by norm_num⟩
  · exact ⟨1950, 9, by norm_num⟩
  · exact ⟨1963, 3, by norm_num⟩
  · exact ⟨1970, 0, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1972 (i : ℕ) (lo : 1972 ≤ i) (hi : i ≤ 1986) : Row i := by
  interval_cases i
  · exact ⟨1971, 0, by norm_num⟩
  · exact ⟨1972, 0, by norm_num⟩
  · exact ⟨1973, 0, by norm_num⟩
  · exact ⟨1972, 1, by norm_num⟩
  · exact ⟨1973, 1, by norm_num⟩
  · exact ⟨1972, 2, by norm_num⟩
  · exact ⟨1977, 0, by norm_num⟩
  · exact ⟨1972, 3, by norm_num⟩
  · exact ⟨1977, 1, by norm_num⟩
  · exact ⟨1972, 4, by norm_num⟩
  · exact ⟨1981, 0, by norm_num⟩
  · exact ⟨1970, 6, by norm_num⟩
  · exact ⟨1981, 1, by norm_num⟩
  · exact ⟨1972, 6, by norm_num⟩
  · exact ⟨1981, 2, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1987 (i : ℕ) (lo : 1987 ≤ i) (hi : i ≤ 2001) : Row i := by
  interval_cases i
  · exact ⟨1972, 7, by norm_num⟩
  · exact ⟨1987, 0, by norm_num⟩
  · exact ⟨1972, 8, by norm_num⟩
  · exact ⟨1987, 1, by norm_num⟩
  · exact ⟨1990, 0, by norm_num⟩
  · exact ⟨1987, 2, by norm_num⟩
  · exact ⟨1992, 0, by norm_num⟩
  · exact ⟨1993, 0, by norm_num⟩
  · exact ⟨1992, 1, by norm_num⟩
  · exact ⟨1995, 0, by norm_num⟩
  · exact ⟨1992, 2, by norm_num⟩
  · exact ⟨1995, 1, by norm_num⟩
  · exact ⟨1992, 3, by norm_num⟩
  · exact ⟨1995, 2, by norm_num⟩
  · exact ⟨1992, 4, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2002 (i : ℕ) (lo : 2002 ≤ i) (hi : i ≤ 2016) : Row i := by
  interval_cases i
  · exact ⟨2001, 0, by norm_num⟩
  · exact ⟨1990, 6, by norm_num⟩
  · exact ⟨2001, 1, by norm_num⟩
  · exact ⟨1992, 6, by norm_num⟩
  · exact ⟨2001, 2, by norm_num⟩
  · exact ⟨2006, 0, by norm_num⟩
  · exact ⟨2007, 0, by norm_num⟩
  · exact ⟨2008, 0, by norm_num⟩
  · exact ⟨2007, 1, by norm_num⟩
  · exact ⟨2008, 1, by norm_num⟩
  · exact ⟨2007, 2, by norm_num⟩
  · exact ⟨2012, 0, by norm_num⟩
  · exact ⟨2007, 3, by norm_num⟩
  · exact ⟨2012, 1, by norm_num⟩
  · exact ⟨2007, 4, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2017 (i : ℕ) (lo : 2017 ≤ i) (hi : i ≤ 2031) : Row i := by
  interval_cases i
  · exact ⟨2016, 0, by norm_num⟩
  · exact ⟨2001, 8, by norm_num⟩
  · exact ⟨2018, 0, by norm_num⟩
  · exact ⟨2007, 6, by norm_num⟩
  · exact ⟨2018, 1, by norm_num⟩
  · exact ⟨2007, 7, by norm_num⟩
  · exact ⟨2018, 2, by norm_num⟩
  · exact ⟨2007, 8, by norm_num⟩
  · exact ⟨2018, 3, by norm_num⟩
  · exact ⟨2007, 9, by norm_num⟩
  · exact ⟨2026, 0, by norm_num⟩
  · exact ⟨2027, 0, by norm_num⟩
  · exact ⟨2026, 1, by norm_num⟩
  · exact ⟨2027, 1, by norm_num⟩
  · exact ⟨2026, 2, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2032 (i : ℕ) (lo : 2032 ≤ i) (hi : i ≤ 2046) : Row i := by
  interval_cases i
  · exact ⟨2027, 2, by norm_num⟩
  · exact ⟨2026, 3, by norm_num⟩
  · exact ⟨2027, 3, by norm_num⟩
  · exact ⟨2026, 4, by norm_num⟩
  · exact ⟨2035, 0, by norm_num⟩
  · exact ⟨2018, 9, by norm_num⟩
  · exact ⟨2035, 1, by norm_num⟩
  · exact ⟨2026, 6, by norm_num⟩
  · exact ⟨2035, 2, by norm_num⟩
  · exact ⟨2040, 0, by norm_num⟩
  · exact ⟨2035, 3, by norm_num⟩
  · exact ⟨2042, 0, by norm_num⟩
  · exact ⟨2035, 4, by norm_num⟩
  · exact ⟨2042, 1, by norm_num⟩
  · exact ⟨2027, 9, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2047 (i : ℕ) (lo : 2047 ≤ i) (hi : i ≤ 2061) : Row i := by
  interval_cases i
  · exact ⟨2046, 0, by norm_num⟩
  · exact ⟨2035, 6, by norm_num⟩
  · exact ⟨2048, 0, by norm_num⟩
  · exact ⟨2035, 7, by norm_num⟩
  · exact ⟨2050, 0, by norm_num⟩
  · exact ⟨2035, 8, by norm_num⟩
  · exact ⟨2050, 1, by norm_num⟩
  · exact ⟨2035, 9, by norm_num⟩
  · exact ⟨2050, 2, by norm_num⟩
  · exact ⟨2027, 14, by norm_num⟩
  · exact ⟨2050, 3, by norm_num⟩
  · exact ⟨2057, 0, by norm_num⟩
  · exact ⟨2050, 4, by norm_num⟩
  · exact ⟨2057, 1, by norm_num⟩
  · exact ⟨2048, 6, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2062 (i : ℕ) (lo : 2062 ≤ i) (hi : i ≤ 2076) : Row i := by
  interval_cases i
  · exact ⟨2057, 2, by norm_num⟩
  · exact ⟨2062, 0, by norm_num⟩
  · exact ⟨2063, 0, by norm_num⟩
  · exact ⟨2062, 1, by norm_num⟩
  · exact ⟨2065, 0, by norm_num⟩
  · exact ⟨2062, 2, by norm_num⟩
  · exact ⟨2065, 1, by norm_num⟩
  · exact ⟨2068, 0, by norm_num⟩
  · exact ⟨2065, 2, by norm_num⟩
  · exact ⟨2070, 0, by norm_num⟩
  · exact ⟨2065, 3, by norm_num⟩
  · exact ⟨2072, 0, by norm_num⟩
  · exact ⟨2065, 4, by norm_num⟩
  · exact ⟨2072, 1, by norm_num⟩
  · exact ⟨2075, 0, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2077 (i : ℕ) (lo : 2077 ≤ i) (hi : i ≤ 2091) : Row i := by
  interval_cases i
  · exact ⟨2076, 0, by norm_num⟩
  · exact ⟨2075, 1, by norm_num⟩
  · exact ⟨2076, 1, by norm_num⟩
  · exact ⟨2075, 2, by norm_num⟩
  · exact ⟨2076, 2, by norm_num⟩
  · exact ⟨2081, 0, by norm_num⟩
  · exact ⟨2076, 3, by norm_num⟩
  · exact ⟨2081, 1, by norm_num⟩
  · exact ⟨2076, 4, by norm_num⟩
  · exact ⟨2085, 0, by norm_num⟩
  · exact ⟨2086, 0, by norm_num⟩
  · exact ⟨2085, 1, by norm_num⟩
  · exact ⟨2086, 1, by norm_num⟩
  · exact ⟨2085, 2, by norm_num⟩
  · exact ⟨2090, 0, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2092 (i : ℕ) (lo : 2092 ≤ i) (hi : i ≤ 2106) : Row i := by
  interval_cases i
  · exact ⟨2091, 0, by norm_num⟩
  · exact ⟨2092, 0, by norm_num⟩
  · exact ⟨2091, 1, by norm_num⟩
  · exact ⟨2092, 1, by norm_num⟩
  · exact ⟨2091, 2, by norm_num⟩
  · exact ⟨2096, 0, by norm_num⟩
  · exact ⟨2097, 0, by norm_num⟩
  · exact ⟨2098, 0, by norm_num⟩
  · exact ⟨2097, 1, by norm_num⟩
  · exact ⟨2100, 0, by norm_num⟩
  · exact ⟨2097, 2, by norm_num⟩
  · exact ⟨2102, 0, by norm_num⟩
  · exact ⟨2103, 0, by norm_num⟩
  · exact ⟨2102, 1, by norm_num⟩
  · exact ⟨2103, 1, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2107 (i : ℕ) (lo : 2107 ≤ i) (hi : i ≤ 2121) : Row i := by
  interval_cases i
  · exact ⟨2106, 0, by norm_num⟩
  · exact ⟨2103, 2, by norm_num⟩
  · exact ⟨2106, 1, by norm_num⟩
  · exact ⟨2103, 3, by norm_num⟩
  · exact ⟨2106, 2, by norm_num⟩
  · exact ⟨2103, 4, by norm_num⟩
  · exact ⟨2106, 3, by norm_num⟩
  · exact ⟨2097, 8, by norm_num⟩
  · exact ⟨2106, 4, by norm_num⟩
  · exact ⟨2103, 6, by norm_num⟩
  · exact ⟨2116, 0, by norm_num⟩
  · exact ⟨2117, 0, by norm_num⟩
  · exact ⟨2116, 1, by norm_num⟩
  · exact ⟨2117, 1, by norm_num⟩
  · exact ⟨2120, 0, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2122 (i : ℕ) (lo : 2122 ≤ i) (hi : i ≤ 2136) : Row i := by
  interval_cases i
  · exact ⟨2117, 2, by norm_num⟩
  · exact ⟨2120, 1, by norm_num⟩
  · exact ⟨2123, 0, by norm_num⟩
  · exact ⟨2120, 2, by norm_num⟩
  · exact ⟨2123, 1, by norm_num⟩
  · exact ⟨2126, 0, by norm_num⟩
  · exact ⟨2127, 0, by norm_num⟩
  · exact ⟨2126, 1, by norm_num⟩
  · exact ⟨2127, 1, by norm_num⟩
  · exact ⟨2130, 0, by norm_num⟩
  · exact ⟨2127, 2, by norm_num⟩
  · exact ⟨2130, 1, by norm_num⟩
  · exact ⟨2133, 0, by norm_num⟩
  · exact ⟨2130, 2, by norm_num⟩
  · exact ⟨2133, 1, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2137 (i : ℕ) (lo : 2137 ≤ i) (hi : i ≤ 2151) : Row i := by
  interval_cases i
  · exact ⟨2130, 3, by norm_num⟩
  · exact ⟨2137, 0, by norm_num⟩
  · exact ⟨2138, 0, by norm_num⟩
  · exact ⟨2137, 1, by norm_num⟩
  · exact ⟨2140, 0, by norm_num⟩
  · exact ⟨2137, 2, by norm_num⟩
  · exact ⟨2142, 0, by norm_num⟩
  · exact ⟨2137, 3, by norm_num⟩
  · exact ⟨2142, 1, by norm_num⟩
  · exact ⟨2137, 4, by norm_num⟩
  · exact ⟨2142, 2, by norm_num⟩
  · exact ⟨2133, 7, by norm_num⟩
  · exact ⟨2148, 0, by norm_num⟩
  · exact ⟨2137, 6, by norm_num⟩
  · exact ⟨2148, 1, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2152 (i : ℕ) (lo : 2152 ≤ i) (hi : i ≤ 2166) : Row i := by
  interval_cases i
  · exact ⟨2151, 0, by norm_num⟩
  · exact ⟨2148, 2, by norm_num⟩
  · exact ⟨2153, 0, by norm_num⟩
  · exact ⟨2148, 3, by norm_num⟩
  · exact ⟨2153, 1, by norm_num⟩
  · exact ⟨2148, 4, by norm_num⟩
  · exact ⟨2153, 2, by norm_num⟩
  · exact ⟨2142, 8, by norm_num⟩
  · exact ⟨2153, 3, by norm_num⟩
  · exact ⟨2148, 6, by norm_num⟩
  · exact ⟨2161, 0, by norm_num⟩
  · exact ⟨2162, 0, by norm_num⟩
  · exact ⟨2163, 0, by norm_num⟩
  · exact ⟨2162, 1, by norm_num⟩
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

theorem OMA.solution : OMA.R_oeis_a302564_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro n hl hh
  exact allCases n (by omega) hh
