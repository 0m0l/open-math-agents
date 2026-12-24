import OMAReductions.R_oeis_a219923_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Each first summand is the center of a twin prime pair.
private abbrev Row (i : ℕ) : Prop :=
  ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ i = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2074 (i : ℕ) (lo : 2074 ≤ i) (hi : i ≤ 2088) : Row i := by
  interval_cases i
  · exact ⟨4, 2070, by norm_num⟩
  · exact ⟨30, 2045, by norm_num⟩
  · exact ⟨6, 2070, by norm_num⟩
  · exact ⟨462, 1615, by norm_num⟩
  · exact ⟨18, 2060, by norm_num⟩
  · exact ⟨6, 2073, by norm_num⟩
  · exact ⟨6, 2074, by norm_num⟩
  · exact ⟨60, 2021, by norm_num⟩
  · exact ⟨12, 2070, by norm_num⟩
  · exact ⟨4, 2079, by norm_num⟩
  · exact ⟨18, 2066, by norm_num⟩
  · exact ⟨4, 2081, by norm_num⟩
  · exact ⟨4, 2082, by norm_num⟩
  · exact ⟨12, 2075, by norm_num⟩
  · exact ⟨4, 2084, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2089 (i : ℕ) (lo : 2089 ≤ i) (hi : i ≤ 2103) : Row i := by
  interval_cases i
  · exact ⟨150, 1939, by norm_num⟩
  · exact ⟨30, 2060, by norm_num⟩
  · exact ⟨30, 2061, by norm_num⟩
  · exact ⟨6, 2086, by norm_num⟩
  · exact ⟨270, 1823, by norm_num⟩
  · exact ⟨6, 2088, by norm_num⟩
  · exact ⟨4, 2091, by norm_num⟩
  · exact ⟨72, 2024, by norm_num⟩
  · exact ⟨30, 2067, by norm_num⟩
  · exact ⟨60, 2038, by norm_num⟩
  · exact ⟨6, 2093, by norm_num⟩
  · exact ⟨192, 1908, by norm_num⟩
  · exact ⟨198, 1903, by norm_num⟩
  · exact ⟨6, 2096, by norm_num⟩
  · exact ⟨108, 1995, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2104 (i : ℕ) (lo : 2104 ≤ i) (hi : i ≤ 2118) : Row i := by
  interval_cases i
  · exact ⟨42, 2062, by norm_num⟩
  · exact ⟨6, 2099, by norm_num⟩
  · exact ⟨18, 2088, by norm_num⟩
  · exact ⟨102, 2005, by norm_num⟩
  · exact ⟨108, 2000, by norm_num⟩
  · exact ⟨6, 2103, by norm_num⟩
  · exact ⟨42, 2068, by norm_num⟩
  · exact ⟨6, 2105, by norm_num⟩
  · exact ⟨60, 2052, by norm_num⟩
  · exact ⟨30, 2083, by norm_num⟩
  · exact ⟨42, 2072, by norm_num⟩
  · exact ⟨4, 2111, by norm_num⟩
  · exact ⟨6, 2110, by norm_num⟩
  · exact ⟨30, 2087, by norm_num⟩
  · exact ⟨180, 1938, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2119 (i : ℕ) (lo : 2119 ≤ i) (hi : i ≤ 2133) : Row i := by
  interval_cases i
  · exact ⟨4, 2115, by norm_num⟩
  · exact ⟨12, 2108, by norm_num⟩
  · exact ⟨4, 2117, by norm_num⟩
  · exact ⟨42, 2080, by norm_num⟩
  · exact ⟨18, 2105, by norm_num⟩
  · exact ⟨30, 2094, by norm_num⟩
  · exact ⟨18, 2107, by norm_num⟩
  · exact ⟨72, 2054, by norm_num⟩
  · exact ⟨6, 2121, by norm_num⟩
  · exact ⟨4, 2124, by norm_num⟩
  · exact ⟨18, 2111, by norm_num⟩
  · exact ⟨12, 2118, by norm_num⟩
  · exact ⟨12, 2119, by norm_num⟩
  · exact ⟨60, 2072, by norm_num⟩
  · exact ⟨4, 2129, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2134 (i : ℕ) (lo : 2134 ≤ i) (hi : i ≤ 2148) : Row i := by
  interval_cases i
  · exact ⟨4, 2130, by norm_num⟩
  · exact ⟨18, 2117, by norm_num⟩
  · exact ⟨6, 2130, by norm_num⟩
  · exact ⟨12, 2125, by norm_num⟩
  · exact ⟨30, 2108, by norm_num⟩
  · exact ⟨30, 2109, by norm_num⟩
  · exact ⟨6, 2134, by norm_num⟩
  · exact ⟨6, 2135, by norm_num⟩
  · exact ⟨6, 2136, by norm_num⟩
  · exact ⟨30, 2113, by norm_num⟩
  · exact ⟨6, 2138, by norm_num⟩
  · exact ⟨12, 2133, by norm_num⟩
  · exact ⟨4, 2142, by norm_num⟩
  · exact ⟨6, 2141, by norm_num⟩
  · exact ⟨30, 2118, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2149 (i : ℕ) (lo : 2149 ≤ i) (hi : i ≤ 2163) : Row i := by
  interval_cases i
  · exact ⟨6, 2143, by norm_num⟩
  · exact ⟨18, 2132, by norm_num⟩
  · exact ⟨6, 2145, by norm_num⟩
  · exact ⟨12, 2140, by norm_num⟩
  · exact ⟨198, 1955, by norm_num⟩
  · exact ⟨42, 2112, by norm_num⟩
  · exact ⟨4, 2151, by norm_num⟩
  · exact ⟨6, 2150, by norm_num⟩
  · exact ⟨12, 2145, by norm_num⟩
  · exact ⟨18, 2140, by norm_num⟩
  · exact ⟨108, 2051, by norm_num⟩
  · exact ⟨6, 2154, by norm_num⟩
  · exact ⟨4, 2157, by norm_num⟩
  · exact ⟨6, 2156, by norm_num⟩
  · exact ⟨108, 2055, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2164 (i : ℕ) (lo : 2164 ≤ i) (hi : i ≤ 2178) : Row i := by
  interval_cases i
  · exact ⟨42, 2122, by norm_num⟩
  · exact ⟨12, 2153, by norm_num⟩
  · exact ⟨42, 2124, by norm_num⟩
  · exact ⟨6, 2161, by norm_num⟩
  · exact ⟨138, 2030, by norm_num⟩
  · exact ⟨4, 2165, by norm_num⟩
  · exact ⟨6, 2164, by norm_num⟩
  · exact ⟨6, 2165, by norm_num⟩
  · exact ⟨30, 2142, by norm_num⟩
  · exact ⟨108, 2065, by norm_num⟩
  · exact ⟨6, 2168, by norm_num⟩
  · exact ⟨6, 2169, by norm_num⟩
  · exact ⟨4, 2172, by norm_num⟩
  · exact ⟨6, 2171, by norm_num⟩
  · exact ⟨4, 2174, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2179 (i : ℕ) (lo : 2179 ≤ i) (hi : i ≤ 2193) : Row i := by
  interval_cases i
  · exact ⟨4, 2175, by norm_num⟩
  · exact ⟨30, 2150, by norm_num⟩
  · exact ⟨4, 2177, by norm_num⟩
  · exact ⟨6, 2176, by norm_num⟩
  · exact ⟨198, 1985, by norm_num⟩
  · exact ⟨18, 2166, by norm_num⟩
  · exact ⟨4, 2181, by norm_num⟩
  · exact ⟨6, 2180, by norm_num⟩
  · exact ⟨12, 2175, by norm_num⟩
  · exact ⟨18, 2170, by norm_num⟩
  · exact ⟨12, 2177, by norm_num⟩
  · exact ⟨4, 2186, by norm_num⟩
  · exact ⟨4, 2187, by norm_num⟩
  · exact ⟨12, 2180, by norm_num⟩
  · exact ⟨18, 2175, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2194 (i : ℕ) (lo : 2194 ≤ i) (hi : i ≤ 2208) : Row i := by
  interval_cases i
  · exact ⟨12, 2182, by norm_num⟩
  · exact ⟨30, 2165, by norm_num⟩
  · exact ⟨72, 2124, by norm_num⟩
  · exact ⟨6, 2191, by norm_num⟩
  · exact ⟨60, 2138, by norm_num⟩
  · exact ⟨6, 2193, by norm_num⟩
  · exact ⟨4, 2196, by norm_num⟩
  · exact ⟨30, 2171, by norm_num⟩
  · exact ⟨12, 2190, by norm_num⟩
  · exact ⟨60, 2143, by norm_num⟩
  · exact ⟨12, 2192, by norm_num⟩
  · exact ⟨4, 2201, by norm_num⟩
  · exact ⟨42, 2164, by norm_num⟩
  · exact ⟨30, 2177, by norm_num⟩
  · exact ⟨30, 2178, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2209 (i : ℕ) (lo : 2209 ≤ i) (hi : i ≤ 2223) : Row i := by
  interval_cases i
  · exact ⟨6, 2203, by norm_num⟩
  · exact ⟨6, 2204, by norm_num⟩
  · exact ⟨4, 2207, by norm_num⟩
  · exact ⟨60, 2152, by norm_num⟩
  · exact ⟨30, 2183, by norm_num⟩
  · exact ⟨4, 2210, by norm_num⟩
  · exact ⟨30, 2185, by norm_num⟩
  · exact ⟨42, 2174, by norm_num⟩
  · exact ⟨30, 2187, by norm_num⟩
  · exact ⟨4, 2214, by norm_num⟩
  · exact ⟨6, 2213, by norm_num⟩
  · exact ⟨4, 2216, by norm_num⟩
  · exact ⟨4, 2217, by norm_num⟩
  · exact ⟨192, 2030, by norm_num⟩
  · exact ⟨30, 2193, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2224 (i : ℕ) (lo : 2224 ≤ i) (hi : i ≤ 2238) : Row i := by
  interval_cases i
  · exact ⟨4, 2220, by norm_num⟩
  · exact ⟨12, 2213, by norm_num⟩
  · exact ⟨6, 2220, by norm_num⟩
  · exact ⟨12, 2215, by norm_num⟩
  · exact ⟨18, 2210, by norm_num⟩
  · exact ⟨30, 2199, by norm_num⟩
  · exact ⟨12, 2218, by norm_num⟩
  · exact ⟨6, 2225, by norm_num⟩
  · exact ⟨6, 2226, by norm_num⟩
  · exact ⟨60, 2173, by norm_num⟩
  · exact ⟨6, 2228, by norm_num⟩
  · exact ⟨12, 2223, by norm_num⟩
  · exact ⟨12, 2224, by norm_num⟩
  · exact ⟨12, 2225, by norm_num⟩
  · exact ⟨108, 2130, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2239 (i : ℕ) (lo : 2239 ≤ i) (hi : i ≤ 2253) : Row i := by
  interval_cases i
  · exact ⟨4, 2235, by norm_num⟩
  · exact ⟨42, 2198, by norm_num⟩
  · exact ⟨6, 2235, by norm_num⟩
  · exact ⟨6, 2236, by norm_num⟩
  · exact ⟨138, 2105, by norm_num⟩
  · exact ⟨4, 2240, by norm_num⟩
  · exact ⟨4, 2241, by norm_num⟩
  · exact ⟨6, 2240, by norm_num⟩
  · exact ⟨6, 2241, by norm_num⟩
  · exact ⟨150, 2098, by norm_num⟩
  · exact ⟨18, 2231, by norm_num⟩
  · exact ⟨30, 2220, by norm_num⟩
  · exact ⟨4, 2247, by norm_num⟩
  · exact ⟨6, 2246, by norm_num⟩
  · exact ⟨108, 2145, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2254 (i : ℕ) (lo : 2254 ≤ i) (hi : i ≤ 2268) : Row i := by
  interval_cases i
  · exact ⟨102, 2152, by norm_num⟩
  · exact ⟨42, 2213, by norm_num⟩
  · exact ⟨12, 2244, by norm_num⟩
  · exact ⟨12, 2245, by norm_num⟩
  · exact ⟨60, 2198, by norm_num⟩
  · exact ⟨4, 2255, by norm_num⟩
  · exact ⟨4, 2256, by norm_num⟩
  · exact ⟨6, 2255, by norm_num⟩
  · exact ⟨6, 2256, by norm_num⟩
  · exact ⟨30, 2233, by norm_num⟩
  · exact ⟨12, 2252, by norm_num⟩
  · exact ⟨4, 2261, by norm_num⟩
  · exact ⟨4, 2262, by norm_num⟩
  · exact ⟨12, 2255, by norm_num⟩
  · exact ⟨18, 2250, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2269 (i : ℕ) (lo : 2269 ≤ i) (hi : i ≤ 2283) : Row i := by
  interval_cases i
  · exact ⟨4, 2265, by norm_num⟩
  · exact ⟨12, 2258, by norm_num⟩
  · exact ⟨12, 2259, by norm_num⟩
  · exact ⟨72, 2200, by norm_num⟩
  · exact ⟨18, 2255, by norm_num⟩
  · exact ⟨72, 2202, by norm_num⟩
  · exact ⟨4, 2271, by norm_num⟩
  · exact ⟨6, 2270, by norm_num⟩
  · exact ⟨6, 2271, by norm_num⟩
  · exact ⟨138, 2140, by norm_num⟩
  · exact ⟨6, 2273, by norm_num⟩
  · exact ⟨60, 2220, by norm_num⟩
  · exact ⟨4, 2277, by norm_num⟩
  · exact ⟨60, 2222, by norm_num⟩
  · exact ⟨4, 2279, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2284 (i : ℕ) (lo : 2284 ≤ i) (hi : i ≤ 2298) : Row i := by
  interval_cases i
  · exact ⟨6, 2278, by norm_num⟩
  · exact ⟨30, 2255, by norm_num⟩
  · exact ⟨4, 2282, by norm_num⟩
  · exact ⟨12, 2275, by norm_num⟩
  · exact ⟨108, 2180, by norm_num⟩
  · exact ⟨6, 2283, by norm_num⟩
  · exact ⟨4, 2286, by norm_num⟩
  · exact ⟨30, 2261, by norm_num⟩
  · exact ⟨12, 2280, by norm_num⟩
  · exact ⟨4, 2289, by norm_num⟩
  · exact ⟨6, 2288, by norm_num⟩
  · exact ⟨4, 2291, by norm_num⟩
  · exact ⟨6, 2290, by norm_num⟩
  · exact ⟨42, 2255, by norm_num⟩
  · exact ⟨4, 2294, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2299 (i : ℕ) (lo : 2299 ≤ i) (hi : i ≤ 2313) : Row i := by
  interval_cases i
  · exact ⟨108, 2191, by norm_num⟩
  · exact ⟨6, 2294, by norm_num⟩
  · exact ⟨6, 2295, by norm_num⟩
  · exact ⟨60, 2242, by norm_num⟩
  · exact ⟨18, 2285, by norm_num⟩
  · exact ⟨4, 2300, by norm_num⟩
  · exact ⟨30, 2275, by norm_num⟩
  · exact ⟨12, 2294, by norm_num⟩
  · exact ⟨30, 2277, by norm_num⟩
  · exact ⟨4, 2304, by norm_num⟩
  · exact ⟨108, 2201, by norm_num⟩
  · exact ⟨60, 2250, by norm_num⟩
  · exact ⟨4, 2307, by norm_num⟩
  · exact ⟨6, 2306, by norm_num⟩
  · exact ⟨180, 2133, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2314 (i : ℕ) (lo : 2314 ≤ i) (hi : i ≤ 2328) : Row i := by
  interval_cases i
  · exact ⟨4, 2310, by norm_num⟩
  · exact ⟨60, 2255, by norm_num⟩
  · exact ⟨18, 2298, by norm_num⟩
  · exact ⟨6, 2311, by norm_num⟩
  · exact ⟨60, 2258, by norm_num⟩
  · exact ⟨4, 2315, by norm_num⟩
  · exact ⟨42, 2278, by norm_num⟩
  · exact ⟨180, 2141, by norm_num⟩
  · exact ⟨6, 2316, by norm_num⟩
  · exact ⟨4, 2319, by norm_num⟩
  · exact ⟨6, 2318, by norm_num⟩
  · exact ⟨42, 2283, by norm_num⟩
  · exact ⟨18, 2308, by norm_num⟩
  · exact ⟨180, 2147, by norm_num⟩
  · exact ⟨4, 2324, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2329 (i : ℕ) (lo : 2329 ≤ i) (hi : i ≤ 2343) : Row i := by
  interval_cases i
  · exact ⟨12, 2317, by norm_num⟩
  · exact ⟨12, 2318, by norm_num⟩
  · exact ⟨4, 2327, by norm_num⟩
  · exact ⟨12, 2320, by norm_num⟩
  · exact ⟨18, 2315, by norm_num⟩
  · exact ⟨30, 2304, by norm_num⟩
  · exact ⟨42, 2293, by norm_num⟩
  · exact ⟨6, 2330, by norm_num⟩
  · exact ⟨42, 2295, by norm_num⟩
  · exact ⟨108, 2230, by norm_num⟩
  · exact ⟨6, 2333, by norm_num⟩
  · exact ⟨60, 2280, by norm_num⟩
  · exact ⟨12, 2329, by norm_num⟩
  · exact ⟨12, 2330, by norm_num⟩
  · exact ⟨4, 2339, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2344 (i : ℕ) (lo : 2344 ≤ i) (hi : i ≤ 2358) : Row i := by
  interval_cases i
  · exact ⟨6, 2338, by norm_num⟩
  · exact ⟨6, 2339, by norm_num⟩
  · exact ⟨6, 2340, by norm_num⟩
  · exact ⟨12, 2335, by norm_num⟩
  · exact ⟨198, 2150, by norm_num⟩
  · exact ⟨42, 2307, by norm_num⟩
  · exact ⟨12, 2338, by norm_num⟩
  · exact ⟨42, 2309, by norm_num⟩
  · exact ⟨150, 2202, by norm_num⟩
  · exact ⟨4, 2349, by norm_num⟩
  · exact ⟨12, 2342, by norm_num⟩
  · exact ⟨30, 2325, by norm_num⟩
  · exact ⟨6, 2350, by norm_num⟩
  · exact ⟨60, 2297, by norm_num⟩
  · exact ⟨30, 2328, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2359 (i : ℕ) (lo : 2359 ≤ i) (hi : i ≤ 2373) : Row i := by
  interval_cases i
  · exact ⟨60, 2299, by norm_num⟩
  · exact ⟨18, 2342, by norm_num⟩
  · exact ⟨12, 2349, by norm_num⟩
  · exact ⟨12, 2350, by norm_num⟩
  · exact ⟨18, 2345, by norm_num⟩
  · exact ⟨6, 2358, by norm_num⟩
  · exact ⟨6, 2359, by norm_num⟩
  · exact ⟨60, 2306, by norm_num⟩
  · exact ⟨30, 2337, by norm_num⟩
  · exact ⟨4, 2364, by norm_num⟩
  · exact ⟨12, 2357, by norm_num⟩
  · exact ⟨18, 2352, by norm_num⟩
  · exact ⟨150, 2221, by norm_num⟩
  · exact ⟨6, 2366, by norm_num⟩
  · exact ⟨108, 2265, by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 2074 ≤ i) (hi : i ≤ 2373) : Row i := by
  by_cases hb2074 : i ≤ 2088
  · exact cases2074 i (by omega) hb2074
  by_cases hb2089 : i ≤ 2103
  · exact cases2089 i (by omega) hb2089
  by_cases hb2104 : i ≤ 2118
  · exact cases2104 i (by omega) hb2104
  by_cases hb2119 : i ≤ 2133
  · exact cases2119 i (by omega) hb2119
  by_cases hb2134 : i ≤ 2148
  · exact cases2134 i (by omega) hb2134
  by_cases hb2149 : i ≤ 2163
  · exact cases2149 i (by omega) hb2149
  by_cases hb2164 : i ≤ 2178
  · exact cases2164 i (by omega) hb2164
  by_cases hb2179 : i ≤ 2193
  · exact cases2179 i (by omega) hb2179
  by_cases hb2194 : i ≤ 2208
  · exact cases2194 i (by omega) hb2194
  by_cases hb2209 : i ≤ 2223
  · exact cases2209 i (by omega) hb2209
  by_cases hb2224 : i ≤ 2238
  · exact cases2224 i (by omega) hb2224
  by_cases hb2239 : i ≤ 2253
  · exact cases2239 i (by omega) hb2239
  by_cases hb2254 : i ≤ 2268
  · exact cases2254 i (by omega) hb2254
  by_cases hb2269 : i ≤ 2283
  · exact cases2269 i (by omega) hb2269
  by_cases hb2284 : i ≤ 2298
  · exact cases2284 i (by omega) hb2284
  by_cases hb2299 : i ≤ 2313
  · exact cases2299 i (by omega) hb2299
  by_cases hb2314 : i ≤ 2328
  · exact cases2314 i (by omega) hb2314
  by_cases hb2329 : i ≤ 2343
  · exact cases2329 i (by omega) hb2329
  by_cases hb2344 : i ≤ 2358
  · exact cases2344 i (by omega) hb2344
  exact cases2359 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a219923_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi _
  exact allCases n (by omega) hhi
