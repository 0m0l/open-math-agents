import OMAReductions.R_oeis_a062251_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Find an auxiliary prime q for which n(q+1)−1 is prime.
private abbrev Row (i : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+1 = i*(q+1)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases571 (i : ℕ) (lo : 571 ≤ i) (hi : i ≤ 585) : Row i := by
  interval_cases i
  · exact ⟨4567, 7, by norm_num⟩
  · exact ⟨2287, 3, by norm_num⟩
  · exact ⟨4583, 7, by norm_num⟩
  · exact ⟨1721, 2, by norm_num⟩
  · exact ⟨3449, 5, by norm_num⟩
  · exact ⟨6911, 11, by norm_num⟩
  · exact ⟨3461, 5, by norm_num⟩
  · exact ⟨1733, 2, by norm_num⟩
  · exact ⟨6947, 11, by norm_num⟩
  · exact ⟨4639, 7, by norm_num⟩
  · exact ⟨6971, 11, by norm_num⟩
  · exact ⟨3491, 5, by norm_num⟩
  · exact ⟨4663, 7, by norm_num⟩
  · exact ⟨17519, 29, by norm_num⟩
  · exact ⟨2339, 3, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases586 (i : ℕ) (lo : 586 ≤ i) (hi : i ≤ 600) : Row i := by
  interval_cases i
  · exact ⟨11719, 19, by norm_num⟩
  · exact ⟨2347, 3, by norm_num⟩
  · exact ⟨2351, 3, by norm_num⟩
  · exact ⟨3533, 5, by norm_num⟩
  · exact ⟨3539, 5, by norm_num⟩
  · exact ⟨8273, 13, by norm_num⟩
  · exact ⟨7103, 11, by norm_num⟩
  · exact ⟨2371, 3, by norm_num⟩
  · exact ⟨4751, 7, by norm_num⟩
  · exact ⟨4759, 7, by norm_num⟩
  · exact ⟨1787, 2, by norm_num⟩
  · exact ⟨3581, 5, by norm_num⟩
  · exact ⟨4783, 7, by norm_num⟩
  · exact ⟨3593, 5, by norm_num⟩
  · exact ⟨2399, 3, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases601 (i : ℕ) (lo : 601 ≤ i) (hi : i ≤ 615) : Row i := by
  interval_cases i
  · exact ⟨7211, 11, by norm_num⟩
  · exact ⟨14447, 23, by norm_num⟩
  · exact ⟨2411, 3, by norm_num⟩
  · exact ⟨1811, 2, by norm_num⟩
  · exact ⟨10889, 17, by norm_num⟩
  · exact ⟨2423, 3, by norm_num⟩
  · exact ⟨7283, 11, by norm_num⟩
  · exact ⟨1823, 2, by norm_num⟩
  · exact ⟨4871, 7, by norm_num⟩
  · exact ⟨3659, 5, by norm_num⟩
  · exact ⟨7331, 11, by norm_num⟩
  · exact ⟨2447, 3, by norm_num⟩
  · exact ⟨3677, 5, by norm_num⟩
  · exact ⟨44207, 71, by norm_num⟩
  · exact ⟨2459, 3, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases616 (i : ℕ) (lo : 616 ≤ i) (hi : i ≤ 630) : Row i := by
  interval_cases i
  · exact ⟨1847, 2, by norm_num⟩
  · exact ⟨2467, 3, by norm_num⟩
  · exact ⟨4943, 7, by norm_num⟩
  · exact ⟨4951, 7, by norm_num⟩
  · exact ⟨3719, 5, by norm_num⟩
  · exact ⟨4967, 7, by norm_num⟩
  · exact ⟨8707, 13, by norm_num⟩
  · exact ⟨11213, 17, by norm_num⟩
  · exact ⟨1871, 2, by norm_num⟩
  · exact ⟨4999, 7, by norm_num⟩
  · exact ⟨1877, 2, by norm_num⟩
  · exact ⟨3761, 5, by norm_num⟩
  · exact ⟨3767, 5, by norm_num⟩
  · exact ⟨7547, 11, by norm_num⟩
  · exact ⟨1889, 2, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases631 (i : ℕ) (lo : 631 ≤ i) (hi : i ≤ 645) : Row i := by
  interval_cases i
  · exact ⟨12619, 19, by norm_num⟩
  · exact ⟨7583, 11, by norm_num⟩
  · exact ⟨2531, 3, by norm_num⟩
  · exact ⟨1901, 2, by norm_num⟩
  · exact ⟨2539, 3, by norm_num⟩
  · exact ⟨1907, 2, by norm_num⟩
  · exact ⟨3821, 5, by norm_num⟩
  · exact ⟨1913, 2, by norm_num⟩
  · exact ⟨3833, 5, by norm_num⟩
  · exact ⟨5119, 7, by norm_num⟩
  · exact ⟨7691, 11, by norm_num⟩
  · exact ⟨3851, 5, by norm_num⟩
  · exact ⟨9001, 13, by norm_num⟩
  · exact ⟨1931, 2, by norm_num⟩
  · exact ⟨2579, 3, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases646 (i : ℕ) (lo : 646 ≤ i) (hi : i ≤ 660) : Row i := by
  interval_cases i
  · exact ⟨5167, 7, by norm_num⟩
  · exact ⟨3881, 5, by norm_num⟩
  · exact ⟨2591, 3, by norm_num⟩
  · exact ⟨11681, 17, by norm_num⟩
  · exact ⟨1949, 2, by norm_num⟩
  · exact ⟨11717, 17, by norm_num⟩
  · exact ⟨3911, 5, by norm_num⟩
  · exact ⟨3917, 5, by norm_num⟩
  · exact ⟨3923, 5, by norm_num⟩
  · exact ⟨3929, 5, by norm_num⟩
  · exact ⟨11807, 17, by norm_num⟩
  · exact ⟨7883, 11, by norm_num⟩
  · exact ⟨1973, 2, by norm_num⟩
  · exact ⟨7907, 11, by norm_num⟩
  · exact ⟨1979, 2, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases661 (i : ℕ) (lo : 661 ≤ i) (hi : i ≤ 675) : Row i := by
  interval_cases i
  · exact ⟨11897, 17, by norm_num⟩
  · exact ⟨2647, 3, by norm_num⟩
  · exact ⟨5303, 7, by norm_num⟩
  · exact ⟨19919, 29, by norm_num⟩
  · exact ⟨2659, 3, by norm_num⟩
  · exact ⟨1997, 2, by norm_num⟩
  · exact ⟨4001, 5, by norm_num⟩
  · exact ⟨2003, 2, by norm_num⟩
  · exact ⟨4013, 5, by norm_num⟩
  · exact ⟨4019, 5, by norm_num⟩
  · exact ⟨2683, 3, by norm_num⟩
  · exact ⟨2687, 3, by norm_num⟩
  · exact ⟨9421, 13, by norm_num⟩
  · exact ⟨8087, 11, by norm_num⟩
  · exact ⟨2699, 3, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases676 (i : ℕ) (lo : 676 ≤ i) (hi : i ≤ 690) : Row i := by
  interval_cases i
  · exact ⟨2027, 2, by norm_num⟩
  · exact ⟨2707, 3, by norm_num⟩
  · exact ⟨2711, 3, by norm_num⟩
  · exact ⟨4073, 5, by norm_num⟩
  · exact ⟨2039, 2, by norm_num⟩
  · exact ⟨8171, 11, by norm_num⟩
  · exact ⟨4091, 5, by norm_num⟩
  · exact ⟨2731, 3, by norm_num⟩
  · exact ⟨5471, 7, by norm_num⟩
  · exact ⟨5479, 7, by norm_num⟩
  · exact ⟨8231, 11, by norm_num⟩
  · exact ⟨8243, 11, by norm_num⟩
  · exact ⟨2063, 2, by norm_num⟩
  · exact ⟨4133, 5, by norm_num⟩
  · exact ⟨2069, 2, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases691 (i : ℕ) (lo : 691 ≤ i) (hi : i ≤ 705) : Row i := by
  interval_cases i
  · exact ⟨5527, 7, by norm_num⟩
  · exact ⟨2767, 3, by norm_num⟩
  · exact ⟨4157, 5, by norm_num⟩
  · exact ⟨2081, 2, by norm_num⟩
  · exact ⟨20849, 29, by norm_num⟩
  · exact ⟨2087, 2, by norm_num⟩
  · exact ⟨8363, 11, by norm_num⟩
  · exact ⟨2791, 3, by norm_num⟩
  · exact ⟨5591, 7, by norm_num⟩
  · exact ⟨2099, 2, by norm_num⟩
  · exact ⟨2803, 3, by norm_num⟩
  · exact ⟨4211, 5, by norm_num⟩
  · exact ⟨4217, 5, by norm_num⟩
  · exact ⟨2111, 2, by norm_num⟩
  · exact ⟨2819, 3, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases706 (i : ℕ) (lo : 706 ≤ i) (hi : i ≤ 720) : Row i := by
  interval_cases i
  · exact ⟨5647, 7, by norm_num⟩
  · exact ⟨4241, 5, by norm_num⟩
  · exact ⟨12743, 17, by norm_num⟩
  · exact ⟨4253, 5, by norm_num⟩
  · exact ⟨2129, 2, by norm_num⟩
  · exact ⟨2843, 3, by norm_num⟩
  · exact ⟨4271, 5, by norm_num⟩
  · exact ⟨2851, 3, by norm_num⟩
  · exact ⟨2141, 2, by norm_num⟩
  · exact ⟨4289, 5, by norm_num⟩
  · exact ⟨17183, 23, by norm_num⟩
  · exact ⟨10037, 13, by norm_num⟩
  · exact ⟨2153, 2, by norm_num⟩
  · exact ⟨8627, 11, by norm_num⟩
  · exact ⟨2879, 3, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases721 (i : ℕ) (lo : 721 ≤ i) (hi : i ≤ 735) : Row i := by
  interval_cases i
  · exact ⟨10093, 13, by norm_num⟩
  · exact ⟨2887, 3, by norm_num⟩
  · exact ⟨4337, 5, by norm_num⟩
  · exact ⟨5791, 7, by norm_num⟩
  · exact ⟨4349, 5, by norm_num⟩
  · exact ⟨2903, 3, by norm_num⟩
  · exact ⟨10177, 13, by norm_num⟩
  · exact ⟨13103, 17, by norm_num⟩
  · exact ⟨4373, 5, by norm_num⟩
  · exact ⟨5839, 7, by norm_num⟩
  · exact ⟨21929, 29, by norm_num⟩
  · exact ⟨2927, 3, by norm_num⟩
  · exact ⟨4397, 5, by norm_num⟩
  · exact ⟨8807, 11, by norm_num⟩
  · exact ⟨2939, 3, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases736 (i : ℕ) (lo : 736 ≤ i) (hi : i ≤ 750) : Row i := by
  interval_cases i
  · exact ⟨2207, 2, by norm_num⟩
  · exact ⟨4421, 5, by norm_num⟩
  · exact ⟨2213, 2, by norm_num⟩
  · exact ⟨8867, 11, by norm_num⟩
  · exact ⟨31079, 41, by norm_num⟩
  · exact ⟨2963, 3, by norm_num⟩
  · exact ⟨4451, 5, by norm_num⟩
  · exact ⟨2971, 3, by norm_num⟩
  · exact ⟨4463, 5, by norm_num⟩
  · exact ⟨10429, 13, by norm_num⟩
  · exact ⟨2237, 2, by norm_num⟩
  · exact ⟨4481, 5, by norm_num⟩
  · exact ⟨2243, 2, by norm_num⟩
  · exact ⟨4493, 5, by norm_num⟩
  · exact ⟨2999, 3, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases751 (i : ℕ) (lo : 751 ≤ i) (hi : i ≤ 765) : Row i := by
  interval_cases i
  · exact ⟨6007, 7, by norm_num⟩
  · exact ⟨18047, 23, by norm_num⟩
  · exact ⟨3011, 3, by norm_num⟩
  · exact ⟨4523, 5, by norm_num⟩
  · exact ⟨3019, 3, by norm_num⟩
  · exact ⟨2267, 2, by norm_num⟩
  · exact ⟨10597, 13, by norm_num⟩
  · exact ⟨2273, 2, by norm_num⟩
  · exact ⟨22769, 29, by norm_num⟩
  · exact ⟨6079, 7, by norm_num⟩
  · exact ⟨13697, 17, by norm_num⟩
  · exact ⟨10667, 13, by norm_num⟩
  · exact ⟨15259, 19, by norm_num⟩
  · exact ⟨4583, 5, by norm_num⟩
  · exact ⟨10709, 13, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases766 (i : ℕ) (lo : 766 ≤ i) (hi : i ≤ 780) : Row i := by
  interval_cases i
  · exact ⟨2297, 2, by norm_num⟩
  · exact ⟨3067, 3, by norm_num⟩
  · exact ⟨6143, 7, by norm_num⟩
  · exact ⟨6151, 7, by norm_num⟩
  · exact ⟨2309, 2, by norm_num⟩
  · exact ⟨3083, 3, by norm_num⟩
  · exact ⟨15439, 19, by norm_num⟩
  · exact ⟨4637, 5, by norm_num⟩
  · exact ⟨4643, 5, by norm_num⟩
  · exact ⟨4649, 5, by norm_num⟩
  · exact ⟨9311, 11, by norm_num⟩
  · exact ⟨9323, 11, by norm_num⟩
  · exact ⟨2333, 2, by norm_num⟩
  · exact ⟨4673, 5, by norm_num⟩
  · exact ⟨2339, 2, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases781 (i : ℕ) (lo : 781 ≤ i) (hi : i ≤ 795) : Row i := by
  interval_cases i
  · exact ⟨6247, 7, by norm_num⟩
  · exact ⟨4691, 5, by norm_num⟩
  · exact ⟨6263, 7, by norm_num⟩
  · exact ⟨2351, 2, by norm_num⟩
  · exact ⟨9419, 11, by norm_num⟩
  · exact ⟨2357, 2, by norm_num⟩
  · exact ⟨4721, 5, by norm_num⟩
  · exact ⟨18911, 23, by norm_num⟩
  · exact ⟨4733, 5, by norm_num⟩
  · exact ⟨9479, 11, by norm_num⟩
  · exact ⟨3163, 3, by norm_num⟩
  · exact ⟨3167, 3, by norm_num⟩
  · exact ⟨6343, 7, by norm_num⟩
  · exact ⟨2381, 2, by norm_num⟩
  · exact ⟨6359, 7, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases796 (i : ℕ) (lo : 796 ≤ i) (hi : i ≤ 810) : Row i := by
  interval_cases i
  · exact ⟨6367, 7, by norm_num⟩
  · exact ⟨3187, 3, by norm_num⟩
  · exact ⟨2393, 2, by norm_num⟩
  · exact ⟨4793, 5, by norm_num⟩
  · exact ⟨2399, 2, by norm_num⟩
  · exact ⟨3203, 3, by norm_num⟩
  · exact ⟨9623, 11, by norm_num⟩
  · exact ⟨4817, 5, by norm_num⟩
  · exact ⟨2411, 2, by norm_num⟩
  · exact ⟨14489, 17, by norm_num⟩
  · exact ⟨2417, 2, by norm_num⟩
  · exact ⟨16139, 19, by norm_num⟩
  · exact ⟨2423, 2, by norm_num⟩
  · exact ⟨14561, 17, by norm_num⟩
  · exact ⟨9719, 11, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases811 (i : ℕ) (lo : 811 ≤ i) (hi : i ≤ 825) : Row i := by
  interval_cases i
  · exact ⟨11353, 13, by norm_num⟩
  · exact ⟨4871, 5, by norm_num⟩
  · exact ⟨3251, 3, by norm_num⟩
  · exact ⟨2441, 2, by norm_num⟩
  · exact ⟨3259, 3, by norm_num⟩
  · exact ⟨2447, 2, by norm_num⟩
  · exact ⟨9803, 11, by norm_num⟩
  · exact ⟨3271, 3, by norm_num⟩
  · exact ⟨6551, 7, by norm_num⟩
  · exact ⟨2459, 2, by norm_num⟩
  · exact ⟨9851, 11, by norm_num⟩
  · exact ⟨4931, 5, by norm_num⟩
  · exact ⟨4937, 5, by norm_num⟩
  · exact ⟨4943, 5, by norm_num⟩
  · exact ⟨3299, 3, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases826 (i : ℕ) (lo : 826 ≤ i) (hi : i ≤ 840) : Row i := by
  interval_cases i
  · exact ⟨2477, 2, by norm_num⟩
  · exact ⟨3307, 3, by norm_num⟩
  · exact ⟨4967, 5, by norm_num⟩
  · exact ⟨4973, 5, by norm_num⟩
  · exact ⟨3319, 3, by norm_num⟩
  · exact ⟨3323, 3, by norm_num⟩
  · exact ⟨36607, 43, by norm_num⟩
  · exact ⟨3331, 3, by norm_num⟩
  · exact ⟨5003, 5, by norm_num⟩
  · exact ⟨5009, 5, by norm_num⟩
  · exact ⟨3343, 3, by norm_num⟩
  · exact ⟨3347, 3, by norm_num⟩
  · exact ⟨6703, 7, by norm_num⟩
  · exact ⟨10067, 11, by norm_num⟩
  · exact ⟨3359, 3, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases841 (i : ℕ) (lo : 841 ≤ i) (hi : i ≤ 855) : Row i := by
  interval_cases i
  · exact ⟨10091, 11, by norm_num⟩
  · exact ⟨5051, 5, by norm_num⟩
  · exact ⟨3371, 3, by norm_num⟩
  · exact ⟨2531, 2, by norm_num⟩
  · exact ⟨10139, 11, by norm_num⟩
  · exact ⟨10151, 11, by norm_num⟩
  · exact ⟨5081, 5, by norm_num⟩
  · exact ⟨2543, 2, by norm_num⟩
  · exact ⟨6791, 7, by norm_num⟩
  · exact ⟨2549, 2, by norm_num⟩
  · exact ⟨10211, 11, by norm_num⟩
  · exact ⟨3407, 3, by norm_num⟩
  · exact ⟨6823, 7, by norm_num⟩
  · exact ⟨10247, 11, by norm_num⟩
  · exact ⟨10259, 11, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases856 (i : ℕ) (lo : 856 ≤ i) (hi : i ≤ 870) : Row i := by
  interval_cases i
  · exact ⟨10271, 11, by norm_num⟩
  · exact ⟨35993, 41, by norm_num⟩
  · exact ⟨5147, 5, by norm_num⟩
  · exact ⟨5153, 5, by norm_num⟩
  · exact ⟨2579, 2, by norm_num⟩
  · exact ⟨10331, 11, by norm_num⟩
  · exact ⟨5171, 5, by norm_num⟩
  · exact ⟨25889, 29, by norm_num⟩
  · exact ⟨2591, 2, by norm_num⟩
  · exact ⟨5189, 5, by norm_num⟩
  · exact ⟨3463, 3, by norm_num⟩
  · exact ⟨3467, 3, by norm_num⟩
  · exact ⟨17359, 19, by norm_num⟩
  · exact ⟨10427, 11, by norm_num⟩
  · exact ⟨2609, 2, by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 571 ≤ i) (hi : i ≤ 870) : Row i := by
  by_cases hb571 : i ≤ 585
  · exact cases571 i (by omega) hb571
  by_cases hb586 : i ≤ 600
  · exact cases586 i (by omega) hb586
  by_cases hb601 : i ≤ 615
  · exact cases601 i (by omega) hb601
  by_cases hb616 : i ≤ 630
  · exact cases616 i (by omega) hb616
  by_cases hb631 : i ≤ 645
  · exact cases631 i (by omega) hb631
  by_cases hb646 : i ≤ 660
  · exact cases646 i (by omega) hb646
  by_cases hb661 : i ≤ 675
  · exact cases661 i (by omega) hb661
  by_cases hb676 : i ≤ 690
  · exact cases676 i (by omega) hb676
  by_cases hb691 : i ≤ 705
  · exact cases691 i (by omega) hb691
  by_cases hb706 : i ≤ 720
  · exact cases706 i (by omega) hb706
  by_cases hb721 : i ≤ 735
  · exact cases721 i (by omega) hb721
  by_cases hb736 : i ≤ 750
  · exact cases736 i (by omega) hb736
  by_cases hb751 : i ≤ 765
  · exact cases751 i (by omega) hb751
  by_cases hb766 : i ≤ 780
  · exact cases766 i (by omega) hb766
  by_cases hb781 : i ≤ 795
  · exact cases781 i (by omega) hb781
  by_cases hb796 : i ≤ 810
  · exact cases796 i (by omega) hb796
  by_cases hb811 : i ≤ 825
  · exact cases811 i (by omega) hb811
  by_cases hb826 : i ≤ 840
  · exact cases826 i (by omega) hb826
  by_cases hb841 : i ≤ 855
  · exact cases841 i (by omega) hb841
  exact cases856 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a062251_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi _
  exact allCases n (by omega) hhi
