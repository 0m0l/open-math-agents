import OMAReductions.R_oeis_a242444_R1_H2_R1_H2_R1

-- The last equality is the congruence written as an equality of remainders.
private abbrev Row (i : ℕ) : Prop :=
  ∃ k p : ℕ, k ^ 2 < i ∧ p.Prime ∧ p < i ∧ (k ^ 2 * p) % i = 1 % i

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2251 (i : ℕ) (lo : 2251 ≤ i) (hi : i ≤ 2265) : Row i := by
  interval_cases i
  · exact ⟨2, 563, by norm_num⟩
  · exact ⟨9, 2113, by norm_num⟩
  · exact ⟨4, 1549, by norm_num⟩
  · exact ⟨5, 541, by norm_num⟩
  · exact ⟨8, 599, by norm_num⟩
  · exact ⟨17, 1249, by norm_num⟩
  · exact ⟨2, 1693, by norm_num⟩
  · exact ⟨3, 251, by norm_num⟩
  · exact ⟨11, 2203, by norm_num⟩
  · exact ⟨19, 601, by norm_num⟩
  · exact ⟨9, 1619, by norm_num⟩
  · exact ⟨5, 181, by norm_num⟩
  · exact ⟨3, 503, by norm_num⟩
  · exact ⟨11, 1553, by norm_num⟩
  · exact ⟨2, 1699, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2266 (i : ℕ) (lo : 2266 ≤ i) (hi : i ≤ 2280) : Row i := by
  interval_cases i
  · exact ⟨3, 1259, by norm_num⟩
  · exact ⟨14, 1307, by norm_num⟩
  · exact ⟨13, 1597, by norm_num⟩
  · exact ⟨3, 2017, by norm_num⟩
  · exact ⟨3, 1009, by norm_num⟩
  · exact ⟨8, 1171, by norm_num⟩
  · exact ⟨7, 881, by norm_num⟩
  · exact ⟨4, 2131, by norm_num⟩
  · exact ⟨7, 1021, by norm_num⟩
  · exact ⟨2, 569, by norm_num⟩
  · exact ⟨7, 929, by norm_num⟩
  · exact ⟨5, 1093, by norm_num⟩
  · exact ⟨29, 967, by norm_num⟩
  · exact ⟨3, 1013, by norm_num⟩
  · exact ⟨7, 1489, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2281 (i : ℕ) (lo : 2281 ≤ i) (hi : i ≤ 2295) : Row i := by
  interval_cases i
  · exact ⟨22, 919, by norm_num⟩
  · exact ⟨15, 71, by norm_num⟩
  · exact ⟨2, 571, by norm_num⟩
  · exact ⟨29, 1013, by norm_num⟩
  · exact ⟨4, 1571, by norm_num⟩
  · exact ⟨5, 823, by norm_num⟩
  · exact ⟨16, 2153, by norm_num⟩
  · exact ⟨9, 113, by norm_num⟩
  · exact ⟨10, 2083, by norm_num⟩
  · exact ⟨3, 509, by norm_num⟩
  · exact ⟨5, 1283, by norm_num⟩
  · exact ⟨5, 2017, by norm_num⟩
  · exact ⟨33, 977, by norm_num⟩
  · exact ⟨13, 733, by norm_num⟩
  · exact ⟨4, 1291, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2296 (i : ℕ) (lo : 2296 ≤ i) (hi : i ≤ 2310) : Row i := by
  interval_cases i
  · exact ⟨15, 449, by norm_num⟩
  · exact ⟨2, 1723, by norm_num⟩
  · exact ⟨11, 19, by norm_num⟩
  · exact ⟨8, 467, by norm_num⟩
  · exact ⟨3, 1789, by norm_num⟩
  · exact ⟨22, 2011, by norm_num⟩
  · exact ⟨3, 1279, by norm_num⟩
  · exact ⟨11, 571, by norm_num⟩
  · exact ⟨11, 457, by norm_num⟩
  · exact ⟨4, 2161, by norm_num⟩
  · exact ⟨15, 41, by norm_num⟩
  · exact ⟨2, 577, by norm_num⟩
  · exact ⟨5, 277, by norm_num⟩
  · exact ⟨4, 433, by norm_num⟩
  · exact ⟨13, 2269, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2311 (i : ℕ) (lo : 2311 ≤ i) (hi : i ≤ 2325) : Row i := by
  interval_cases i
  · exact ⟨7, 283, by norm_num⟩
  · exact ⟨3, 257, by norm_num⟩
  · exact ⟨34, 2311, by norm_num⟩
  · exact ⟨5, 1481, by norm_num⟩
  · exact ⟨8, 1049, by norm_num⟩
  · exact ⟨5, 1297, by norm_num⟩
  · exact ⟨5, 2039, by norm_num⟩
  · exact ⟨5, 1669, by norm_num⟩
  · exact ⟨10, 487, by norm_num⟩
  · exact ⟨3, 1289, by norm_num⟩
  · exact ⟨2, 1741, by norm_num⟩
  · exact ⟨5, 1579, by norm_num⟩
  · exact ⟨6, 1097, by norm_num⟩
  · exact ⟨3, 1033, by norm_num⟩
  · exact ⟨8, 109, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2326 (i : ℕ) (lo : 2326 ≤ i) (hi : i ≤ 2340) : Row i := by
  interval_cases i
  · exact ⟨11, 2153, by norm_num⟩
  · exact ⟨5, 1117, by norm_num⟩
  · exact ⟨13, 1777, by norm_num⟩
  · exact ⟨2, 1747, by norm_num⟩
  · exact ⟨11, 751, by norm_num⟩
  · exact ⟨5, 373, by norm_num⟩
  · exact ⟨5, 653, by norm_num⟩
  · exact ⟨8, 401, by norm_num⟩
  · exact ⟨7, 1429, by norm_num⟩
  · exact ⟨11, 1621, by norm_num⟩
  · exact ⟨13, 857, by norm_num⟩
  · exact ⟨2, 1753, by norm_num⟩
  · exact ⟨11, 599, by norm_num⟩
  · exact ⟨12, 601, by norm_num⟩
  · exact ⟨17, 2089, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2341 (i : ℕ) (lo : 2341 ≤ i) (hi : i ≤ 2355) : Row i := by
  interval_cases i
  · exact ⟨3, 2081, by norm_num⟩
  · exact ⟨7, 239, by norm_num⟩
  · exact ⟨10, 2179, by norm_num⟩
  · exact ⟨3, 521, by norm_num⟩
  · exact ⟨2, 1759, by norm_num⟩
  · exact ⟨5, 1783, by norm_num⟩
  · exact ⟨2, 587, by norm_num⟩
  · exact ⟨9, 29, by norm_num⟩
  · exact ⟨8, 991, by norm_num⟩
  · exact ⟨3, 2089, by norm_num⟩
  · exact ⟨19, 521, by norm_num⟩
  · exact ⟨5, 1129, by norm_num⟩
  · exact ⟨3, 523, by norm_num⟩
  · exact ⟨3, 1831, by norm_num⟩
  · exact ⟨7, 769, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2356 (i : ℕ) (lo : 2356 ≤ i) (hi : i ≤ 2370) : Row i := by
  interval_cases i
  · exact ⟨7, 577, by norm_num⟩
  · exact ⟨8, 1289, by norm_num⟩
  · exact ⟨5, 283, by norm_num⟩
  · exact ⟨4, 1327, by norm_num⟩
  · exact ⟨3, 1049, by norm_num⟩
  · exact ⟨4, 1033, by norm_num⟩
  · exact ⟨11, 937, by norm_num⟩
  · exact ⟨22, 83, by norm_num⟩
  · exact ⟨7, 193, by norm_num⟩
  · exact ⟨6, 1511, by norm_num⟩
  · exact ⟨3, 263, by norm_num⟩
  · exact ⟨5, 2083, by norm_num⟩
  · exact ⟨11, 137, by norm_num⟩
  · exact ⟨2, 1777, by norm_num⟩
  · exact ⟨7, 919, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2371 (i : ℕ) (lo : 2371 ≤ i) (hi : i ≤ 2385) : Row i := by
  interval_cases i
  · exact ⟨2, 593, by norm_num⟩
  · exact ⟨5, 1613, by norm_num⟩
  · exact ⟨13, 337, by norm_num⟩
  · exact ⟨3, 1319, by norm_num⟩
  · exact ⟨9, 821, by norm_num⟩
  · exact ⟨5, 2281, by norm_num⟩
  · exact ⟨2, 1783, by norm_num⟩
  · exact ⟨5, 761, by norm_num⟩
  · exact ⟨4, 1933, by norm_num⟩
  · exact ⟨9, 1381, by norm_num⟩
  · exact ⟨4, 1637, by norm_num⟩
  · exact ⟨11, 1693, by norm_num⟩
  · exact ⟨4, 149, by norm_num⟩
  · exact ⟨5, 1049, by norm_num⟩
  · exact ⟨2, 1789, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2386 (i : ℕ) (lo : 2386 ≤ i) (hi : i ≤ 2400) : Row i := by
  interval_cases i
  · exact ⟨5, 859, by norm_num⟩
  · exact ⟨3, 1061, by norm_num⟩
  · exact ⟨7, 1657, by norm_num⟩
  · exact ⟨9, 59, by norm_num⟩
  · exact ⟨7, 439, by norm_num⟩
  · exact ⟨14, 61, by norm_num⟩
  · exact ⟨11, 257, by norm_num⟩
  · exact ⟨5, 1723, by norm_num⟩
  · exact ⟨5, 2011, by norm_num⟩
  · exact ⟨2, 599, by norm_num⟩
  · exact ⟨11, 2297, by norm_num⟩
  · exact ⟨16, 103, by norm_num⟩
  · exact ⟨13, 1873, by norm_num⟩
  · exact ⟨8, 1237, by norm_num⟩
  · exact ⟨11, 2281, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2401 (i : ℕ) (lo : 2401 ≤ i) (hi : i ≤ 2415) : Row i := by
  interval_cases i
  · exact ⟨2, 1801, by norm_num⟩
  · exact ⟨5, 1153, by norm_num⟩
  · exact ⟨2, 601, by norm_num⟩
  · exact ⟨3, 2137, by norm_num⟩
  · exact ⟨3, 1069, by norm_num⟩
  · exact ⟨13, 541, by norm_num⟩
  · exact ⟨11, 557, by norm_num⟩
  · exact ⟨3, 1873, by norm_num⟩
  · exact ⟨16, 367, by norm_num⟩
  · exact ⟨27, 2129, by norm_num⟩
  · exact ⟨6, 67, by norm_num⟩
  · exact ⟨5, 193, by norm_num⟩
  · exact ⟨7, 197, by norm_num⟩
  · exact ⟨7, 739, by norm_num⟩
  · exact ⟨4, 151, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2416 (i : ℕ) (lo : 2416 ≤ i) (hi : i ≤ 2430) : Row i := by
  interval_cases i
  · exact ⟨7, 641, by norm_num⟩
  · exact ⟨14, 37, by norm_num⟩
  · exact ⟨5, 1741, by norm_num⟩
  · exact ⟨20, 127, by norm_num⟩
  · exact ⟨3, 269, by norm_num⟩
  · exact ⟨7, 1087, by norm_num⟩
  · exact ⟨3, 2153, by norm_num⟩
  · exact ⟨14, 853, by norm_num⟩
  · exact ⟨5, 97, by norm_num⟩
  · exact ⟨4, 1061, by norm_num⟩
  · exact ⟨11, 401, by norm_num⟩
  · exact ⟨2, 607, by norm_num⟩
  · exact ⟨9, 1229, by norm_num⟩
  · exact ⟨24, 991, by norm_num⟩
  · exact ⟨11, 241, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2431 (i : ℕ) (lo : 2431 ≤ i) (hi : i ≤ 2445) : Row i := by
  interval_cases i
  · exact ⟨3, 2161, by norm_num⟩
  · exact ⟨7, 1489, by norm_num⟩
  · exact ⟨4, 2281, by norm_num⟩
  · exact ⟨3, 541, by norm_num⟩
  · exact ⟨4, 761, by norm_num⟩
  · exact ⟨5, 877, by norm_num⟩
  · exact ⟨4, 457, by norm_num⟩
  · exact ⟨3, 271, by norm_num⟩
  · exact ⟨37, 1297, by norm_num⟩
  · exact ⟨9, 241, by norm_num⟩
  · exact ⟨2, 1831, by norm_num⟩
  · exact ⟨7, 2143, by norm_num⟩
  · exact ⟨5, 1759, by norm_num⟩
  · exact ⟨3, 1901, by norm_num⟩
  · exact ⟨7, 499, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2446 (i : ℕ) (lo : 2446 ≤ i) (hi : i ≤ 2460) : Row i := by
  interval_cases i
  · exact ⟨7, 1847, by norm_num⟩
  · exact ⟨12, 17, by norm_num⟩
  · exact ⟨7, 1249, by norm_num⟩
  · exact ⟨6, 2381, by norm_num⟩
  · exact ⟨13, 29, by norm_num⟩
  · exact ⟨2, 613, by norm_num⟩
  · exact ⟨7, 1201, by norm_num⟩
  · exact ⟨18, 53, by norm_num⟩
  · exact ⟨7, 601, by norm_num⟩
  · exact ⟨4, 1381, by norm_num⟩
  · exact ⟨7, 401, by norm_num⟩
  · exact ⟨8, 883, by norm_num⟩
  · exact ⟨21, 1399, by norm_num⟩
  · exact ⟨3, 1093, by norm_num⟩
  · exact ⟨11, 61, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2461 (i : ℕ) (lo : 2461 ≤ i) (hi : i ≤ 2475) : Row i := by
  interval_cases i
  · exact ⟨3, 547, by norm_num⟩
  · exact ⟨5, 197, by norm_num⟩
  · exact ⟨13, 787, by norm_num⟩
  · exact ⟨15, 449, by norm_num⟩
  · exact ⟨4, 2311, by norm_num⟩
  · exact ⟨5, 1381, by norm_num⟩
  · exact ⟨2, 617, by norm_num⟩
  · exact ⟨3, 1097, by norm_num⟩
  · exact ⟨4, 463, by norm_num⟩
  · exact ⟨7, 1109, by norm_num⟩
  · exact ⟨8, 1583, by norm_num⟩
  · exact ⟨7, 1009, by norm_num⟩
  · exact ⟨9, 977, by norm_num⟩
  · exact ⟨7, 101, by norm_num⟩
  · exact ⟨2, 619, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2476 (i : ℕ) (lo : 2476 ≤ i) (hi : i ≤ 2490) : Row i := by
  interval_cases i
  · exact ⟨5, 2377, by norm_num⟩
  · exact ⟨11, 2129, by norm_num⟩
  · exact ⟨23, 2389, by norm_num⟩
  · exact ⟨6, 1997, by norm_num⟩
  · exact ⟨11, 41, by norm_num⟩
  · exact ⟨2, 1861, by norm_num⟩
  · exact ⟨13, 1733, by norm_num⟩
  · exact ⟨18, 1663, by norm_num⟩
  · exact ⟨5, 1093, by norm_num⟩
  · exact ⟨24, 151, by norm_num⟩
  · exact ⟨29, 1747, by norm_num⟩
  · exact ⟨4, 1399, by norm_num⟩
  · exact ⟨7, 457, by norm_num⟩
  · exact ⟨2, 1867, by norm_num⟩
  · exact ⟨13, 2269, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2491 (i : ℕ) (lo : 2491 ≤ i) (hi : i ≤ 2505) : Row i := by
  interval_cases i
  · exact ⟨11, 947, by norm_num⟩
  · exact ⟨3, 277, by norm_num⟩
  · exact ⟨23, 2083, by norm_num⟩
  · exact ⟨7, 509, by norm_num⟩
  · exact ⟨3, 1109, by norm_num⟩
  · exact ⟨11, 1609, by norm_num⟩
  · exact ⟨2, 1873, by norm_num⟩
  · exact ⟨15, 977, by norm_num⟩
  · exact ⟨13, 1597, by norm_num⟩
  · exact ⟨17, 1609, by norm_num⟩
  · exact ⟨8, 1993, by norm_num⟩
  · exact ⟨5, 1201, by norm_num⟩
  · exact ⟨7, 613, by norm_num⟩
  · exact ⟨5, 601, by norm_num⟩
  · exact ⟨2, 1879, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2506 (i : ℕ) (lo : 2506 ≤ i) (hi : i ≤ 2520) : Row i := by
  interval_cases i
  · exact ⟨3, 557, by norm_num⟩
  · exact ⟨6, 1741, by norm_num⟩
  · exact ⟨13, 2137, by norm_num⟩
  · exact ⟨17, 191, by norm_num⟩
  · exact ⟨9, 31, by norm_num⟩
  · exact ⟨4, 157, by norm_num⟩
  · exact ⟨7, 769, by norm_num⟩
  · exact ⟨3, 1117, by norm_num⟩
  · exact ⟨5, 1609, by norm_num⟩
  · exact ⟨16, 1621, by norm_num⟩
  · exact ⟨5, 1409, by norm_num⟩
  · exact ⟨28, 61, by norm_num⟩
  · exact ⟨3, 1399, by norm_num⟩
  · exact ⟨9, 311, by norm_num⟩
  · exact ⟨19, 1801, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2521 (i : ℕ) (lo : 2521 ≤ i) (hi : i ≤ 2535) : Row i := by
  interval_cases i
  · exact ⟨4, 1103, by norm_num⟩
  · exact ⟨11, 1063, by norm_num⟩
  · exact ⟨2, 631, by norm_num⟩
  · exact ⟨5, 101, by norm_num⟩
  · exact ⟨6, 491, by norm_num⟩
  · exact ⟨17, 1381, by norm_num⟩
  · exact ⟨5, 1213, by norm_num⟩
  · exact ⟨3, 281, by norm_num⟩
  · exact ⟨4, 2371, by norm_num⟩
  · exact ⟨7, 1549, by norm_num⟩
  · exact ⟨19, 631, by norm_num⟩
  · exact ⟨5, 709, by norm_num⟩
  · exact ⟨3, 563, by norm_num⟩
  · exact ⟨37, 1031, by norm_num⟩
  · exact ⟨7, 1759, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2536 (i : ℕ) (lo : 2536 ≤ i) (hi : i ≤ 2550) : Row i := by
  interval_cases i
  · exact ⟨3, 1409, by norm_num⟩
  · exact ⟨9, 877, by norm_num⟩
  · exact ⟨11, 1699, by norm_num⟩
  · exact ⟨4, 2063, by norm_num⟩
  · exact ⟨3, 1129, by norm_num⟩
  · exact ⟨4, 1747, by norm_num⟩
  · exact ⟨5, 2237, by norm_num⟩
  · exact ⟨5, 1831, by norm_num⟩
  · exact ⟨5, 2137, by norm_num⟩
  · exact ⟨9, 1571, by norm_num⟩
  · exact ⟨3, 283, by norm_num⟩
  · exact ⟨8, 199, by norm_num⟩
  · exact ⟨11, 1453, by norm_num⟩
  · exact ⟨13, 181, by norm_num⟩
  · exact ⟨7, 1249, by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 2251 ≤ i) (hi : i ≤ 2550) : Row i := by
  by_cases hb2251 : i ≤ 2265
  · exact cases2251 i (by omega) hb2251
  by_cases hb2266 : i ≤ 2280
  · exact cases2266 i (by omega) hb2266
  by_cases hb2281 : i ≤ 2295
  · exact cases2281 i (by omega) hb2281
  by_cases hb2296 : i ≤ 2310
  · exact cases2296 i (by omega) hb2296
  by_cases hb2311 : i ≤ 2325
  · exact cases2311 i (by omega) hb2311
  by_cases hb2326 : i ≤ 2340
  · exact cases2326 i (by omega) hb2326
  by_cases hb2341 : i ≤ 2355
  · exact cases2341 i (by omega) hb2341
  by_cases hb2356 : i ≤ 2370
  · exact cases2356 i (by omega) hb2356
  by_cases hb2371 : i ≤ 2385
  · exact cases2371 i (by omega) hb2371
  by_cases hb2386 : i ≤ 2400
  · exact cases2386 i (by omega) hb2386
  by_cases hb2401 : i ≤ 2415
  · exact cases2401 i (by omega) hb2401
  by_cases hb2416 : i ≤ 2430
  · exact cases2416 i (by omega) hb2416
  by_cases hb2431 : i ≤ 2445
  · exact cases2431 i (by omega) hb2431
  by_cases hb2446 : i ≤ 2460
  · exact cases2446 i (by omega) hb2446
  by_cases hb2461 : i ≤ 2475
  · exact cases2461 i (by omega) hb2461
  by_cases hb2476 : i ≤ 2490
  · exact cases2476 i (by omega) hb2476
  by_cases hb2491 : i ≤ 2505
  · exact cases2491 i (by omega) hb2491
  by_cases hb2506 : i ≤ 2520
  · exact cases2506 i (by omega) hb2506
  by_cases hb2521 : i ≤ 2535
  · exact cases2521 i (by omega) hb2521
  exact cases2536 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a242444_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi _
  exact allCases n (by omega) hhi
