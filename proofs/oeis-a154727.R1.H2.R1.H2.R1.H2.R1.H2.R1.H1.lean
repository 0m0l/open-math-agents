import OMAReductions.R_oeis_a154727_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- For each midpoint i the two entries are primes strictly on opposite sides.
private abbrev Row (i : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < i ∧ i < q ∧ p + q = 2 * i

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2051 (i : ℕ) (lo : 2051 ≤ i) (hi : i ≤ 2070) : Row i := by
  interval_cases i
  · exact ⟨2039, 2063, by norm_num⟩
  · exact ⟨2017, 2087, by norm_num⟩
  · exact ⟨2017, 2089, by norm_num⟩
  · exact ⟨2039, 2069, by norm_num⟩
  · exact ⟨2029, 2081, by norm_num⟩
  · exact ⟨2029, 2083, by norm_num⟩
  · exact ⟨2027, 2087, by norm_num⟩
  · exact ⟨2053, 2063, by norm_num⟩
  · exact ⟨2029, 2089, by norm_num⟩
  · exact ⟨2039, 2081, by norm_num⟩
  · exact ⟨2053, 2069, by norm_num⟩
  · exact ⟨2011, 2113, by norm_num⟩
  · exact ⟨2039, 2087, by norm_num⟩
  · exact ⟨2039, 2089, by norm_num⟩
  · exact ⟨2017, 2113, by norm_num⟩
  · exact ⟨2063, 2069, by norm_num⟩
  · exact ⟨2053, 2081, by norm_num⟩
  · exact ⟨2053, 2083, by norm_num⟩
  · exact ⟨2039, 2099, by norm_num⟩
  · exact ⟨2053, 2087, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2071 (i : ℕ) (lo : 2071 ≤ i) (hi : i ≤ 2090) : Row i := by
  interval_cases i
  · exact ⟨2053, 2089, by norm_num⟩
  · exact ⟨2063, 2081, by norm_num⟩
  · exact ⟨2063, 2083, by norm_num⟩
  · exact ⟨2017, 2131, by norm_num⟩
  · exact ⟨2069, 2081, by norm_num⟩
  · exact ⟨2069, 2083, by norm_num⟩
  · exact ⟨2017, 2137, by norm_num⟩
  · exact ⟨2069, 2087, by norm_num⟩
  · exact ⟨2069, 2089, by norm_num⟩
  · exact ⟨2029, 2131, by norm_num⟩
  · exact ⟨2063, 2099, by norm_num⟩
  · exact ⟨2081, 2083, by norm_num⟩
  · exact ⟨2053, 2113, by norm_num⟩
  · exact ⟨2081, 2087, by norm_num⟩
  · exact ⟨2083, 2087, by norm_num⟩
  · exact ⟨2083, 2089, by norm_num⟩
  · exact ⟨2063, 2111, by norm_num⟩
  · exact ⟨2087, 2089, by norm_num⟩
  · exact ⟨2017, 2161, by norm_num⟩
  · exact ⟨2081, 2099, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2091 (i : ℕ) (lo : 2091 ≤ i) (hi : i ≤ 2110) : Row i := by
  interval_cases i
  · exact ⟨2083, 2099, by norm_num⟩
  · exact ⟨2053, 2131, by norm_num⟩
  · exact ⟨2087, 2099, by norm_num⟩
  · exact ⟨2089, 2099, by norm_num⟩
  · exact ⟨2053, 2137, by norm_num⟩
  · exact ⟨2081, 2111, by norm_num⟩
  · exact ⟨2083, 2111, by norm_num⟩
  · exact ⟨2083, 2113, by norm_num⟩
  · exact ⟨2087, 2111, by norm_num⟩
  · exact ⟨2089, 2111, by norm_num⟩
  · exact ⟨2089, 2113, by norm_num⟩
  · exact ⟨2063, 2141, by norm_num⟩
  · exact ⟨2069, 2137, by norm_num⟩
  · exact ⟨2029, 2179, by norm_num⟩
  · exact ⟨2099, 2111, by norm_num⟩
  · exact ⟨2099, 2113, by norm_num⟩
  · exact ⟨2083, 2131, by norm_num⟩
  · exact ⟨2087, 2129, by norm_num⟩
  · exact ⟨2089, 2129, by norm_num⟩
  · exact ⟨2089, 2131, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2111 (i : ℕ) (lo : 2111 ≤ i) (hi : i ≤ 2130) : Row i := by
  interval_cases i
  · exact ⟨2081, 2141, by norm_num⟩
  · exact ⟨2111, 2113, by norm_num⟩
  · exact ⟨2089, 2137, by norm_num⟩
  · exact ⟨2099, 2129, by norm_num⟩
  · exact ⟨2099, 2131, by norm_num⟩
  · exact ⟨2089, 2143, by norm_num⟩
  · exact ⟨2081, 2153, by norm_num⟩
  · exact ⟨2099, 2137, by norm_num⟩
  · exact ⟨2017, 2221, by norm_num⟩
  · exact ⟨2111, 2129, by norm_num⟩
  · exact ⟨2113, 2129, by norm_num⟩
  · exact ⟨2113, 2131, by norm_num⟩
  · exact ⟨2039, 2207, by norm_num⟩
  · exact ⟨2111, 2137, by norm_num⟩
  · exact ⟨2113, 2137, by norm_num⟩
  · exact ⟨2111, 2141, by norm_num⟩
  · exact ⟨2113, 2141, by norm_num⟩
  · exact ⟨2113, 2143, by norm_num⟩
  · exact ⟨1949, 2309, by norm_num⟩
  · exact ⟨2129, 2131, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2131 (i : ℕ) (lo : 2131 ≤ i) (hi : i ≤ 2150) : Row i := by
  interval_cases i
  · exact ⟨2083, 2179, by norm_num⟩
  · exact ⟨2111, 2153, by norm_num⟩
  · exact ⟨2129, 2137, by norm_num⟩
  · exact ⟨2131, 2137, by norm_num⟩
  · exact ⟨2129, 2141, by norm_num⟩
  · exact ⟨2131, 2141, by norm_num⟩
  · exact ⟨2131, 2143, by norm_num⟩
  · exact ⟨2069, 2207, by norm_num⟩
  · exact ⟨2137, 2141, by norm_num⟩
  · exact ⟨2137, 2143, by norm_num⟩
  · exact ⟨2129, 2153, by norm_num⟩
  · exact ⟨2141, 2143, by norm_num⟩
  · exact ⟨2083, 2203, by norm_num⟩
  · exact ⟨2081, 2207, by norm_num⟩
  · exact ⟨2137, 2153, by norm_num⟩
  · exact ⟨2131, 2161, by norm_num⟩
  · exact ⟨2141, 2153, by norm_num⟩
  · exact ⟨2143, 2153, by norm_num⟩
  · exact ⟨2137, 2161, by norm_num⟩
  · exact ⟨2087, 2213, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2151 (i : ℕ) (lo : 2151 ≤ i) (hi : i ≤ 2170) : Row i := by
  interval_cases i
  · exact ⟨2141, 2161, by norm_num⟩
  · exact ⟨2143, 2161, by norm_num⟩
  · exact ⟨2099, 2207, by norm_num⟩
  · exact ⟨2129, 2179, by norm_num⟩
  · exact ⟨2131, 2179, by norm_num⟩
  · exact ⟨2099, 2213, by norm_num⟩
  · exact ⟨2153, 2161, by norm_num⟩
  · exact ⟨2137, 2179, by norm_num⟩
  · exact ⟨2111, 2207, by norm_num⟩
  · exact ⟨2141, 2179, by norm_num⟩
  · exact ⟨2143, 2179, by norm_num⟩
  · exact ⟨2111, 2213, by norm_num⟩
  · exact ⟨2113, 2213, by norm_num⟩
  · exact ⟨2089, 2239, by norm_num⟩
  · exact ⟨2087, 2243, by norm_num⟩
  · exact ⟨2153, 2179, by norm_num⟩
  · exact ⟨2131, 2203, by norm_num⟩
  · exact ⟨2129, 2207, by norm_num⟩
  · exact ⟨2131, 2207, by norm_num⟩
  · exact ⟨2161, 2179, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2171 (i : ℕ) (lo : 2171 ≤ i) (hi : i ≤ 2190) : Row i := by
  interval_cases i
  · exact ⟨2129, 2213, by norm_num⟩
  · exact ⟨2141, 2203, by norm_num⟩
  · exact ⟨2143, 2203, by norm_num⟩
  · exact ⟨2141, 2207, by norm_num⟩
  · exact ⟨2143, 2207, by norm_num⟩
  · exact ⟨2131, 2221, by norm_num⟩
  · exact ⟨2141, 2213, by norm_num⟩
  · exact ⟨2153, 2203, by norm_num⟩
  · exact ⟨2137, 2221, by norm_num⟩
  · exact ⟨2153, 2207, by norm_num⟩
  · exact ⟨2141, 2221, by norm_num⟩
  · exact ⟨2161, 2203, by norm_num⟩
  · exact ⟨2153, 2213, by norm_num⟩
  · exact ⟨2161, 2207, by norm_num⟩
  · exact ⟨2131, 2239, by norm_num⟩
  · exact ⟨2129, 2243, by norm_num⟩
  · exact ⟨2161, 2213, by norm_num⟩
  · exact ⟨2137, 2239, by norm_num⟩
  · exact ⟨2141, 2237, by norm_num⟩
  · exact ⟨2143, 2237, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2191 (i : ℕ) (lo : 2191 ≤ i) (hi : i ≤ 2210) : Row i := by
  interval_cases i
  · exact ⟨2179, 2203, by norm_num⟩
  · exact ⟨2141, 2243, by norm_num⟩
  · exact ⟨2179, 2207, by norm_num⟩
  · exact ⟨2137, 2251, by norm_num⟩
  · exact ⟨2153, 2237, by norm_num⟩
  · exact ⟨2179, 2213, by norm_num⟩
  · exact ⟨2143, 2251, by norm_num⟩
  · exact ⟨2153, 2243, by norm_num⟩
  · exact ⟨2161, 2237, by norm_num⟩
  · exact ⟨2179, 2221, by norm_num⟩
  · exact ⟨2129, 2273, by norm_num⟩
  · exact ⟨2161, 2243, by norm_num⟩
  · exact ⟨2137, 2269, by norm_num⟩
  · exact ⟨2141, 2267, by norm_num⟩
  · exact ⟨2203, 2207, by norm_num⟩
  · exact ⟨2161, 2251, by norm_num⟩
  · exact ⟨2141, 2273, by norm_num⟩
  · exact ⟨2203, 2213, by norm_num⟩
  · exact ⟨2179, 2239, by norm_num⟩
  · exact ⟨2207, 2213, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2211 (i : ℕ) (lo : 2211 ≤ i) (hi : i ≤ 2230) : Row i := by
  interval_cases i
  · exact ⟨2179, 2243, by norm_num⟩
  · exact ⟨2203, 2221, by norm_num⟩
  · exact ⟨2153, 2273, by norm_num⟩
  · exact ⟨2207, 2221, by norm_num⟩
  · exact ⟨2179, 2251, by norm_num⟩
  · exact ⟨2099, 2333, by norm_num⟩
  · exact ⟨2213, 2221, by norm_num⟩
  · exact ⟨2143, 2293, by norm_num⟩
  · exact ⟨2141, 2297, by norm_num⟩
  · exact ⟨2203, 2237, by norm_num⟩
  · exact ⟨2203, 2239, by norm_num⟩
  · exact ⟨2207, 2237, by norm_num⟩
  · exact ⟨2207, 2239, by norm_num⟩
  · exact ⟨2179, 2269, by norm_num⟩
  · exact ⟨2213, 2237, by norm_num⟩
  · exact ⟨2213, 2239, by norm_num⟩
  · exact ⟨2203, 2251, by norm_num⟩
  · exact ⟨2213, 2243, by norm_num⟩
  · exact ⟨2221, 2237, by norm_num⟩
  · exact ⟨2221, 2239, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2231 (i : ℕ) (lo : 2231 ≤ i) (hi : i ≤ 2250) : Row i := by
  interval_cases i
  · exact ⟨2153, 2309, by norm_num⟩
  · exact ⟨2221, 2243, by norm_num⟩
  · exact ⟨2179, 2287, by norm_num⟩
  · exact ⟨2129, 2339, by norm_num⟩
  · exact ⟨2203, 2267, by norm_num⟩
  · exact ⟨2221, 2251, by norm_num⟩
  · exact ⟨2207, 2267, by norm_num⟩
  · exact ⟨2237, 2239, by norm_num⟩
  · exact ⟨2137, 2341, by norm_num⟩
  · exact ⟨2237, 2243, by norm_num⟩
  · exact ⟨2239, 2243, by norm_num⟩
  · exact ⟨2203, 2281, by norm_num⟩
  · exact ⟨2213, 2273, by norm_num⟩
  · exact ⟨2237, 2251, by norm_num⟩
  · exact ⟨2239, 2251, by norm_num⟩
  · exact ⟨2153, 2339, by norm_num⟩
  · exact ⟨2243, 2251, by norm_num⟩
  · exact ⟨2203, 2293, by norm_num⟩
  · exact ⟨2141, 2357, by norm_num⟩
  · exact ⟨2213, 2287, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2251 (i : ℕ) (lo : 2251 ≤ i) (hi : i ≤ 2270) : Row i := by
  interval_cases i
  · exact ⟨2221, 2281, by norm_num⟩
  · exact ⟨2237, 2267, by norm_num⟩
  · exact ⟨2239, 2267, by norm_num⟩
  · exact ⟨2239, 2269, by norm_num⟩
  · exact ⟨2243, 2267, by norm_num⟩
  · exact ⟨2243, 2269, by norm_num⟩
  · exact ⟨2221, 2293, by norm_num⟩
  · exact ⟨2243, 2273, by norm_num⟩
  · exact ⟨2251, 2267, by norm_num⟩
  · exact ⟨2251, 2269, by norm_num⟩
  · exact ⟨2213, 2309, by norm_num⟩
  · exact ⟨2251, 2273, by norm_num⟩
  · exact ⟨2239, 2287, by norm_num⟩
  · exact ⟨2129, 2399, by norm_num⟩
  · exact ⟨2243, 2287, by norm_num⟩
  · exact ⟨2251, 2281, by norm_num⟩
  · exact ⟨2237, 2297, by norm_num⟩
  · exact ⟨2267, 2269, by norm_num⟩
  · exact ⟨2251, 2287, by norm_num⟩
  · exact ⟨2267, 2273, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2271 (i : ℕ) (lo : 2271 ≤ i) (hi : i ≤ 2290) : Row i := by
  interval_cases i
  · exact ⟨2269, 2273, by norm_num⟩
  · exact ⟨2251, 2293, by norm_num⟩
  · exact ⟨2237, 2309, by norm_num⟩
  · exact ⟨2267, 2281, by norm_num⟩
  · exact ⟨2269, 2281, by norm_num⟩
  · exact ⟨2243, 2309, by norm_num⟩
  · exact ⟨2273, 2281, by norm_num⟩
  · exact ⟨2269, 2287, by norm_num⟩
  · exact ⟨2207, 2351, by norm_num⟩
  · exact ⟨2273, 2287, by norm_num⟩
  · exact ⟨2269, 2293, by norm_num⟩
  · exact ⟨2267, 2297, by norm_num⟩
  · exact ⟨2273, 2293, by norm_num⟩
  · exact ⟨2281, 2287, by norm_num⟩
  · exact ⟨2273, 2297, by norm_num⟩
  · exact ⟨2239, 2333, by norm_num⟩
  · exact ⟨2281, 2293, by norm_num⟩
  · exact ⟨2267, 2309, by norm_num⟩
  · exact ⟨2281, 2297, by norm_num⟩
  · exact ⟨2287, 2293, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2291 (i : ℕ) (lo : 2291 ≤ i) (hi : i ≤ 2310) : Row i := by
  interval_cases i
  · exact ⟨2273, 2309, by norm_num⟩
  · exact ⟨2287, 2297, by norm_num⟩
  · exact ⟨2239, 2347, by norm_num⟩
  · exact ⟨2237, 2351, by norm_num⟩
  · exact ⟨2293, 2297, by norm_num⟩
  · exact ⟨2281, 2311, by norm_num⟩
  · exact ⟨2243, 2351, by norm_num⟩
  · exact ⟨2287, 2309, by norm_num⟩
  · exact ⟨2287, 2311, by norm_num⟩
  · exact ⟨2267, 2333, by norm_num⟩
  · exact ⟨2293, 2309, by norm_num⟩
  · exact ⟨2293, 2311, by norm_num⟩
  · exact ⟨2297, 2309, by norm_num⟩
  · exact ⟨2297, 2311, by norm_num⟩
  · exact ⟨2269, 2341, by norm_num⟩
  · exact ⟨2273, 2339, by norm_num⟩
  · exact ⟨2281, 2333, by norm_num⟩
  · exact ⟨2269, 2347, by norm_num⟩
  · exact ⟨2267, 2351, by norm_num⟩
  · exact ⟨2309, 2311, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2311 (i : ℕ) (lo : 2311 ≤ i) (hi : i ≤ 2330) : Row i := by
  interval_cases i
  · exact ⟨2281, 2341, by norm_num⟩
  · exact ⟨2273, 2351, by norm_num⟩
  · exact ⟨2293, 2333, by norm_num⟩
  · exact ⟨2287, 2341, by norm_num⟩
  · exact ⟨2297, 2333, by norm_num⟩
  · exact ⟨2293, 2339, by norm_num⟩
  · exact ⟨2293, 2341, by norm_num⟩
  · exact ⟨2297, 2339, by norm_num⟩
  · exact ⟨2297, 2341, by norm_num⟩
  · exact ⟨2293, 2347, by norm_num⟩
  · exact ⟨2309, 2333, by norm_num⟩
  · exact ⟨2311, 2333, by norm_num⟩
  · exact ⟨2269, 2377, by norm_num⟩
  · exact ⟨2309, 2339, by norm_num⟩
  · exact ⟨2311, 2339, by norm_num⟩
  · exact ⟨2311, 2341, by norm_num⟩
  · exact ⟨2297, 2357, by norm_num⟩
  · exact ⟨2309, 2347, by norm_num⟩
  · exact ⟨2311, 2347, by norm_num⟩
  · exact ⟨2309, 2351, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2331 (i : ℕ) (lo : 2331 ≤ i) (hi : i ≤ 2350) : Row i := by
  interval_cases i
  · exact ⟨2311, 2351, by norm_num⟩
  · exact ⟨2293, 2371, by norm_num⟩
  · exact ⟨2309, 2357, by norm_num⟩
  · exact ⟨2311, 2357, by norm_num⟩
  · exact ⟨2293, 2377, by norm_num⟩
  · exact ⟨2333, 2339, by norm_num⟩
  · exact ⟨2333, 2341, by norm_num⟩
  · exact ⟨2293, 2383, by norm_num⟩
  · exact ⟨2297, 2381, by norm_num⟩
  · exact ⟨2339, 2341, by norm_num⟩
  · exact ⟨2311, 2371, by norm_num⟩
  · exact ⟨2333, 2351, by norm_num⟩
  · exact ⟨2339, 2347, by norm_num⟩
  · exact ⟨2341, 2347, by norm_num⟩
  · exact ⟨2339, 2351, by norm_num⟩
  · exact ⟨2341, 2351, by norm_num⟩
  · exact ⟨2311, 2383, by norm_num⟩
  · exact ⟨2339, 2357, by norm_num⟩
  · exact ⟨2347, 2351, by norm_num⟩
  · exact ⟨2311, 2389, by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 2051 ≤ i) (hi : i ≤ 2350) : Row i := by
  by_cases hb2051 : i ≤ 2070
  · exact cases2051 i (by omega) hb2051
  by_cases hb2071 : i ≤ 2090
  · exact cases2071 i (by omega) hb2071
  by_cases hb2091 : i ≤ 2110
  · exact cases2091 i (by omega) hb2091
  by_cases hb2111 : i ≤ 2130
  · exact cases2111 i (by omega) hb2111
  by_cases hb2131 : i ≤ 2150
  · exact cases2131 i (by omega) hb2131
  by_cases hb2151 : i ≤ 2170
  · exact cases2151 i (by omega) hb2151
  by_cases hb2171 : i ≤ 2190
  · exact cases2171 i (by omega) hb2171
  by_cases hb2191 : i ≤ 2210
  · exact cases2191 i (by omega) hb2191
  by_cases hb2211 : i ≤ 2230
  · exact cases2211 i (by omega) hb2211
  by_cases hb2231 : i ≤ 2250
  · exact cases2231 i (by omega) hb2231
  by_cases hb2251 : i ≤ 2270
  · exact cases2251 i (by omega) hb2251
  by_cases hb2271 : i ≤ 2290
  · exact cases2271 i (by omega) hb2271
  by_cases hb2291 : i ≤ 2310
  · exact cases2291 i (by omega) hb2291
  by_cases hb2311 : i ≤ 2330
  · exact cases2311 i (by omega) hb2311
  exact cases2331 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a154727_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi
  exact allCases n (by omega) hhi
