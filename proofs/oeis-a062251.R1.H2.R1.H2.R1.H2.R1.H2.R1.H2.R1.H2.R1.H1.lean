import OMAReductions.R_oeis_a062251_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Find an auxiliary prime q for which n(q+1)−1 is prime.
private abbrev Row (i : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+1 = i*(q+1)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases871 (i : ℕ) (lo : 871 ≤ i) (hi : i ≤ 885) : Row i := by
  interval_cases i
  · exact ⟨6967, 7, by norm_num⟩
  · exact ⟨5231, 5, by norm_num⟩
  · exact ⟨3491, 3, by norm_num⟩
  · exact ⟨2621, 2, by norm_num⟩
  · exact ⟨3499, 3, by norm_num⟩
  · exact ⟨12263, 13, by norm_num⟩
  · exact ⟨5261, 5, by norm_num⟩
  · exact ⟨2633, 2, by norm_num⟩
  · exact ⟨5273, 5, by norm_num⟩
  · exact ⟨5279, 5, by norm_num⟩
  · exact ⟨21143, 23, by norm_num⟩
  · exact ⟨3527, 3, by norm_num⟩
  · exact ⟨5297, 5, by norm_num⟩
  · exact ⟨5303, 5, by norm_num⟩
  · exact ⟨3539, 3, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases886 (i : ℕ) (lo : 886 ≤ i) (hi : i ≤ 900) : Row i := by
  interval_cases i
  · exact ⟨2657, 2, by norm_num⟩
  · exact ⟨3547, 3, by norm_num⟩
  · exact ⟨2663, 2, by norm_num⟩
  · exact ⟨5333, 5, by norm_num⟩
  · exact ⟨3559, 3, by norm_num⟩
  · exact ⟨7127, 7, by norm_num⟩
  · exact ⟨5351, 5, by norm_num⟩
  · exact ⟨3571, 3, by norm_num⟩
  · exact ⟨7151, 7, by norm_num⟩
  · exact ⟨7159, 7, by norm_num⟩
  · exact ⟨2687, 2, by norm_num⟩
  · exact ⟨5381, 5, by norm_num⟩
  · exact ⟨2693, 2, by norm_num⟩
  · exact ⟨5393, 5, by norm_num⟩
  · exact ⟨2699, 2, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases901 (i : ℕ) (lo : 901 ≤ i) (hi : i ≤ 915) : Row i := by
  interval_cases i
  · exact ⟨7207, 7, by norm_num⟩
  · exact ⟨3607, 3, by norm_num⟩
  · exact ⟨5417, 5, by norm_num⟩
  · exact ⟨2711, 2, by norm_num⟩
  · exact ⟨10859, 11, by norm_num⟩
  · exact ⟨3623, 3, by norm_num⟩
  · exact ⟨5441, 5, by norm_num⟩
  · exact ⟨3631, 3, by norm_num⟩
  · exact ⟨16361, 17, by norm_num⟩
  · exact ⟨2729, 2, by norm_num⟩
  · exact ⟨3643, 3, by norm_num⟩
  · exact ⟨5471, 5, by norm_num⟩
  · exact ⟨5477, 5, by norm_num⟩
  · exact ⟨2741, 2, by norm_num⟩
  · exact ⟨3659, 3, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases916 (i : ℕ) (lo : 916 ≤ i) (hi : i ≤ 930) : Row i := by
  interval_cases i
  · exact ⟨12823, 13, by norm_num⟩
  · exact ⟨5501, 5, by norm_num⟩
  · exact ⟨2753, 2, by norm_num⟩
  · exact ⟨7351, 7, by norm_num⟩
  · exact ⟨5519, 5, by norm_num⟩
  · exact ⟨12893, 13, by norm_num⟩
  · exact ⟨5531, 5, by norm_num⟩
  · exact ⟨3691, 3, by norm_num⟩
  · exact ⟨11087, 11, by norm_num⟩
  · exact ⟨16649, 17, by norm_num⟩
  · exact ⟨2777, 2, by norm_num⟩
  · exact ⟨18539, 19, by norm_num⟩
  · exact ⟨16703, 17, by norm_num⟩
  · exact ⟨5573, 5, by norm_num⟩
  · exact ⟨2789, 2, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases931 (i : ℕ) (lo : 931 ≤ i) (hi : i ≤ 945) : Row i := by
  interval_cases i
  · exact ⟨11171, 11, by norm_num⟩
  · exact ⟨3727, 3, by norm_num⟩
  · exact ⟨22391, 23, by norm_num⟩
  · exact ⟨2801, 2, by norm_num⟩
  · exact ⟨3739, 3, by norm_num⟩
  · exact ⟨7487, 7, by norm_num⟩
  · exact ⟨11243, 11, by norm_num⟩
  · exact ⟨16883, 17, by norm_num⟩
  · exact ⟨16901, 17, by norm_num⟩
  · exact ⟨2819, 2, by norm_num⟩
  · exact ⟨16937, 17, by norm_num⟩
  · exact ⟨3767, 3, by norm_num⟩
  · exact ⟨5657, 5, by norm_num⟩
  · exact ⟨28319, 29, by norm_num⟩
  · exact ⟨3779, 3, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases946 (i : ℕ) (lo : 946 ≤ i) (hi : i ≤ 960) : Row i := by
  interval_cases i
  · exact ⟨2837, 2, by norm_num⟩
  · exact ⟨22727, 23, by norm_num⟩
  · exact ⟨2843, 2, by norm_num⟩
  · exact ⟨5693, 5, by norm_num⟩
  · exact ⟨11399, 11, by norm_num⟩
  · exact ⟨3803, 3, by norm_num⟩
  · exact ⟨5711, 5, by norm_num⟩
  · exact ⟨5717, 5, by norm_num⟩
  · exact ⟨2861, 2, by norm_num⟩
  · exact ⟨7639, 7, by norm_num⟩
  · exact ⟨3823, 3, by norm_num⟩
  · exact ⟨5741, 5, by norm_num⟩
  · exact ⟨13411, 13, by norm_num⟩
  · exact ⟨40277, 41, by norm_num⟩
  · exact ⟨2879, 2, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases961 (i : ℕ) (lo : 961 ≤ i) (hi : i ≤ 975) : Row i := by
  interval_cases i
  · exact ⟨7687, 7, by norm_num⟩
  · exact ⟨3847, 3, by norm_num⟩
  · exact ⟨3851, 3, by norm_num⟩
  · exact ⟨5783, 5, by norm_num⟩
  · exact ⟨11579, 11, by norm_num⟩
  · exact ⟨2897, 2, by norm_num⟩
  · exact ⟨5801, 5, by norm_num⟩
  · exact ⟨2903, 2, by norm_num⟩
  · exact ⟨5813, 5, by norm_num⟩
  · exact ⟨2909, 2, by norm_num⟩
  · exact ⟨17477, 17, by norm_num⟩
  · exact ⟨23327, 23, by norm_num⟩
  · exact ⟨36973, 37, by norm_num⟩
  · exact ⟨5843, 5, by norm_num⟩
  · exact ⟨5849, 5, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases976 (i : ℕ) (lo : 976 ≤ i) (hi : i ≤ 990) : Row i := by
  interval_cases i
  · exact ⟨2927, 2, by norm_num⟩
  · exact ⟨3907, 3, by norm_num⟩
  · exact ⟨3911, 3, by norm_num⟩
  · exact ⟨31327, 31, by norm_num⟩
  · exact ⟨2939, 2, by norm_num⟩
  · exact ⟨3923, 3, by norm_num⟩
  · exact ⟨11783, 11, by norm_num⟩
  · exact ⟨3931, 3, by norm_num⟩
  · exact ⟨5903, 5, by norm_num⟩
  · exact ⟨7879, 7, by norm_num⟩
  · exact ⟨2957, 2, by norm_num⟩
  · exact ⟨3947, 3, by norm_num⟩
  · exact ⟨2963, 2, by norm_num⟩
  · exact ⟨11867, 11, by norm_num⟩
  · exact ⟨2969, 2, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases991 (i : ℕ) (lo : 991 ≤ i) (hi : i ≤ 1005) : Row i := by
  interval_cases i
  · exact ⟨7927, 7, by norm_num⟩
  · exact ⟨3967, 3, by norm_num⟩
  · exact ⟨13901, 13, by norm_num⟩
  · exact ⟨7951, 7, by norm_num⟩
  · exact ⟨11939, 11, by norm_num⟩
  · exact ⟨19919, 19, by norm_num⟩
  · exact ⟨5981, 5, by norm_num⟩
  · exact ⟨5987, 5, by norm_num⟩
  · exact ⟨11987, 11, by norm_num⟩
  · exact ⟨2999, 2, by norm_num⟩
  · exact ⟨4003, 3, by norm_num⟩
  · exact ⟨4007, 3, by norm_num⟩
  · exact ⟨24071, 23, by norm_num⟩
  · exact ⟨3011, 2, by norm_num⟩
  · exact ⟨4019, 3, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1006 (i : ℕ) (lo : 1006 ≤ i) (hi : i ≤ 1020) : Row i := by
  interval_cases i
  · exact ⟨12071, 11, by norm_num⟩
  · exact ⟨4027, 3, by norm_num⟩
  · exact ⟨3023, 2, by norm_num⟩
  · exact ⟨6053, 5, by norm_num⟩
  · exact ⟨12119, 11, by norm_num⟩
  · exact ⟨8087, 7, by norm_num⟩
  · exact ⟨12143, 11, by norm_num⟩
  · exact ⟨4051, 3, by norm_num⟩
  · exact ⟨3041, 2, by norm_num⟩
  · exact ⟨6089, 5, by norm_num⟩
  · exact ⟨18287, 17, by norm_num⟩
  · exact ⟨6101, 5, by norm_num⟩
  · exact ⟨14251, 13, by norm_num⟩
  · exact ⟨6113, 5, by norm_num⟩
  · exact ⟨4079, 3, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1021 (i : ℕ) (lo : 1021 ≤ i) (hi : i ≤ 1035) : Row i := by
  interval_cases i
  · exact ⟨8167, 7, by norm_num⟩
  · exact ⟨6131, 5, by norm_num⟩
  · exact ⟨4091, 3, by norm_num⟩
  · exact ⟨6143, 5, by norm_num⟩
  · exact ⟨4099, 3, by norm_num⟩
  · exact ⟨24623, 23, by norm_num⟩
  · exact ⟨12323, 11, by norm_num⟩
  · exact ⟨3083, 2, by norm_num⟩
  · exact ⟨6173, 5, by norm_num⟩
  · exact ⟨3089, 2, by norm_num⟩
  · exact ⟨55673, 53, by norm_num⟩
  · exact ⟨4127, 3, by norm_num⟩
  · exact ⟨6197, 5, by norm_num⟩
  · exact ⟨6203, 5, by norm_num⟩
  · exact ⟨4139, 3, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1036 (i : ℕ) (lo : 1036 ≤ i) (hi : i ≤ 1050) : Row i := by
  interval_cases i
  · exact ⟨8287, 7, by norm_num⟩
  · exact ⟨6221, 5, by norm_num⟩
  · exact ⟨20759, 19, by norm_num⟩
  · exact ⟨8311, 7, by norm_num⟩
  · exact ⟨3119, 2, by norm_num⟩
  · exact ⟨12491, 11, by norm_num⟩
  · exact ⟨12503, 11, by norm_num⟩
  · exact ⟨6257, 5, by norm_num⟩
  · exact ⟨6263, 5, by norm_num⟩
  · exact ⟨6269, 5, by norm_num⟩
  · exact ⟨3137, 2, by norm_num⟩
  · exact ⟨14657, 13, by norm_num⟩
  · exact ⟨6287, 5, by norm_num⟩
  · exact ⟨31469, 29, by norm_num⟩
  · exact ⟨6299, 5, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1051 (i : ℕ) (lo : 1051 ≤ i) (hi : i ≤ 1065) : Row i := by
  interval_cases i
  · exact ⟨12611, 11, by norm_num⟩
  · exact ⟨6311, 5, by norm_num⟩
  · exact ⟨4211, 3, by norm_num⟩
  · exact ⟨6323, 5, by norm_num⟩
  · exact ⟨4219, 3, by norm_num⟩
  · exact ⟨3167, 2, by norm_num⟩
  · exact ⟨14797, 13, by norm_num⟩
  · exact ⟨4231, 3, by norm_num⟩
  · exact ⟨6353, 5, by norm_num⟩
  · exact ⟨6359, 5, by norm_num⟩
  · exact ⟨4243, 3, by norm_num⟩
  · exact ⟨12743, 11, by norm_num⟩
  · exact ⟨46771, 43, by norm_num⟩
  · exact ⟨3191, 2, by norm_num⟩
  · exact ⟨4259, 3, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1066 (i : ℕ) (lo : 1066 ≤ i) (hi : i ≤ 1080) : Row i := by
  interval_cases i
  · exact ⟨8527, 7, by norm_num⟩
  · exact ⟨32009, 29, by norm_num⟩
  · exact ⟨3203, 2, by norm_num⟩
  · exact ⟨21379, 19, by norm_num⟩
  · exact ⟨3209, 2, by norm_num⟩
  · exact ⟨4283, 3, by norm_num⟩
  · exact ⟨32159, 29, by norm_num⟩
  · exact ⟨32189, 29, by norm_num⟩
  · exact ⟨3221, 2, by norm_num⟩
  · exact ⟨6449, 5, by norm_num⟩
  · exact ⟨12911, 11, by norm_num⟩
  · exact ⟨12923, 11, by norm_num⟩
  · exact ⟨8623, 7, by norm_num⟩
  · exact ⟨6473, 5, by norm_num⟩
  · exact ⟨12959, 11, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1081 (i : ℕ) (lo : 1081 ≤ i) (hi : i ≤ 1095) : Row i := by
  interval_cases i
  · exact ⟨8647, 7, by norm_num⟩
  · exact ⟨4327, 3, by norm_num⟩
  · exact ⟨8663, 7, by norm_num⟩
  · exact ⟨3251, 2, by norm_num⟩
  · exact ⟨4339, 3, by norm_num⟩
  · exact ⟨3257, 2, by norm_num⟩
  · exact ⟨6521, 5, by norm_num⟩
  · exact ⟨19583, 17, by norm_num⟩
  · exact ⟨34847, 31, by norm_num⟩
  · exact ⟨8719, 7, by norm_num⟩
  · exact ⟨4363, 3, by norm_num⟩
  · exact ⟨6551, 5, by norm_num⟩
  · exact ⟨21859, 19, by norm_num⟩
  · exact ⟨6563, 5, by norm_num⟩
  · exact ⟨6569, 5, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1096 (i : ℕ) (lo : 1096 ≤ i) (hi : i ≤ 1110) : Row i := by
  interval_cases i
  · exact ⟨13151, 11, by norm_num⟩
  · exact ⟨6581, 5, by norm_num⟩
  · exact ⟨4391, 3, by norm_num⟩
  · exact ⟨13187, 11, by norm_num⟩
  · exact ⟨3299, 2, by norm_num⟩
  · exact ⟨8807, 7, by norm_num⟩
  · exact ⟨15427, 13, by norm_num⟩
  · exact ⟨19853, 17, by norm_num⟩
  · exact ⟨8831, 7, by norm_num⟩
  · exact ⟨8839, 7, by norm_num⟩
  · exact ⟨4423, 3, by norm_num⟩
  · exact ⟨15497, 13, by norm_num⟩
  · exact ⟨3323, 2, by norm_num⟩
  · exact ⟨6653, 5, by norm_num⟩
  · exact ⟨3329, 2, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1111 (i : ℕ) (lo : 1111 ≤ i) (hi : i ≤ 1125) : Row i := by
  interval_cases i
  · exact ⟨8887, 7, by norm_num⟩
  · exact ⟨4447, 3, by norm_num⟩
  · exact ⟨4451, 3, by norm_num⟩
  · exact ⟨13367, 11, by norm_num⟩
  · exact ⟨6689, 5, by norm_num⟩
  · exact ⟨3347, 2, by norm_num⟩
  · exact ⟨6701, 5, by norm_num⟩
  · exact ⟨20123, 17, by norm_num⟩
  · exact ⟨8951, 7, by norm_num⟩
  · exact ⟨3359, 2, by norm_num⟩
  · exact ⟨4483, 3, by norm_num⟩
  · exact ⟨13463, 11, by norm_num⟩
  · exact ⟨6737, 5, by norm_num⟩
  · exact ⟨3371, 2, by norm_num⟩
  · exact ⟨8999, 7, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1126 (i : ℕ) (lo : 1126 ≤ i) (hi : i ≤ 1140) : Row i := by
  interval_cases i
  · exact ⟨9007, 7, by norm_num⟩
  · exact ⟨4507, 3, by norm_num⟩
  · exact ⟨15791, 13, by norm_num⟩
  · exact ⟨42901, 37, by norm_num⟩
  · exact ⟨3389, 2, by norm_num⟩
  · exact ⟨4523, 3, by norm_num⟩
  · exact ⟨6791, 5, by norm_num⟩
  · exact ⟨20393, 17, by norm_num⟩
  · exact ⟨6803, 5, by norm_num⟩
  · exact ⟨13619, 11, by norm_num⟩
  · exact ⟨3407, 2, by norm_num⟩
  · exact ⟨4547, 3, by norm_num⟩
  · exact ⟨3413, 2, by norm_num⟩
  · exact ⟨6833, 5, by norm_num⟩
  · exact ⟨13679, 11, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1141 (i : ℕ) (lo : 1141 ≤ i) (hi : i ≤ 1155) : Row i := by
  interval_cases i
  · exact ⟨9127, 7, by norm_num⟩
  · exact ⟨4567, 3, by norm_num⟩
  · exact ⟨6857, 5, by norm_num⟩
  · exact ⟨6863, 5, by norm_num⟩
  · exact ⟨6869, 5, by norm_num⟩
  · exact ⟨4583, 3, by norm_num⟩
  · exact ⟨13763, 11, by norm_num⟩
  · exact ⟨4591, 3, by norm_num⟩
  · exact ⟨20681, 17, by norm_num⟩
  · exact ⟨3449, 2, by norm_num⟩
  · exact ⟨4603, 3, by norm_num⟩
  · exact ⟨6911, 5, by norm_num⟩
  · exact ⟨6917, 5, by norm_num⟩
  · exact ⟨3461, 2, by norm_num⟩
  · exact ⟨9239, 7, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1156 (i : ℕ) (lo : 1156 ≤ i) (hi : i ≤ 1170) : Row i := by
  interval_cases i
  · exact ⟨3467, 2, by norm_num⟩
  · exact ⟨13883, 11, by norm_num⟩
  · exact ⟨6947, 5, by norm_num⟩
  · exact ⟨13907, 11, by norm_num⟩
  · exact ⟨4639, 3, by norm_num⟩
  · exact ⟨4643, 3, by norm_num⟩
  · exact ⟨6971, 5, by norm_num⟩
  · exact ⟨4651, 3, by norm_num⟩
  · exact ⟨3491, 2, by norm_num⟩
  · exact ⟨9319, 7, by norm_num⟩
  · exact ⟨4663, 3, by norm_num⟩
  · exact ⟨7001, 5, by norm_num⟩
  · exact ⟨9343, 7, by norm_num⟩
  · exact ⟨7013, 5, by norm_num⟩
  · exact ⟨4679, 3, by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 871 ≤ i) (hi : i ≤ 1170) : Row i := by
  by_cases hb871 : i ≤ 885
  · exact cases871 i (by omega) hb871
  by_cases hb886 : i ≤ 900
  · exact cases886 i (by omega) hb886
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
  exact cases1156 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a062251_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi _
  exact allCases n (by omega) hhi
