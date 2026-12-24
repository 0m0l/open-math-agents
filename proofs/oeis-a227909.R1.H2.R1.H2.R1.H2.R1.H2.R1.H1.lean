import OMAReductions.R_oeis_a227909_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- The prime pair sums to 2i and also passes the shifted product test.
private abbrev Row (i : ℕ) : Prop :=
  ∃ p q : ℕ, p + q = 2 * i ∧ p.Prime ∧ q.Prime ∧ ((p - 1) * (q + 1) - 1).Prime

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2801 (i : ℕ) (lo : 2801 ≤ i) (hi : i ≤ 2815) : Row i := by
  interval_cases i
  · exact ⟨29, 5573, by norm_num⟩
  · exact ⟨13, 5591, by norm_num⟩
  · exact ⟨43, 5563, by norm_num⟩
  · exact ⟨257, 5351, by norm_num⟩
  · exact ⟨41, 5569, by norm_num⟩
  · exact ⟨43, 5569, by norm_num⟩
  · exact ⟨113, 5501, by norm_num⟩
  · exact ⟨47, 5569, by norm_num⟩
  · exact ⟨61, 5557, by norm_num⟩
  · exact ⟨617, 5003, by norm_num⟩
  · exact ⟨31, 5591, by norm_num⟩
  · exact ⟨181, 5443, by norm_num⟩
  · exact ⟨53, 5573, by norm_num⟩
  · exact ⟨47, 5581, by norm_num⟩
  · exact ⟨61, 5569, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2816 (i : ℕ) (lo : 2816 ≤ i) (hi : i ≤ 2830) : Row i := by
  interval_cases i
  · exact ⟨41, 5591, by norm_num⟩
  · exact ⟨11, 5623, by norm_num⟩
  · exact ⟨73, 5563, by norm_num⟩
  · exact ⟨137, 5501, by norm_num⟩
  · exact ⟨17, 5623, by norm_num⟩
  · exact ⟨3, 5639, by norm_num⟩
  · exact ⟨113, 5531, by norm_num⟩
  · exact ⟨5, 5641, by norm_num⟩
  · exact ⟨7, 5641, by norm_num⟩
  · exact ⟨317, 5333, by norm_num⟩
  · exact ⟨13, 5639, by norm_num⟩
  · exact ⟨31, 5623, by norm_num⟩
  · exact ⟨17, 5639, by norm_num⟩
  · exact ⟨7, 5651, by norm_num⟩
  · exact ⟨7, 5653, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2831 (i : ℕ) (lo : 2831 ≤ i) (hi : i ≤ 2845) : Row i := by
  interval_cases i
  · exact ⟨11, 5651, by norm_num⟩
  · exact ⟨5, 5659, by norm_num⟩
  · exact ⟨19, 5647, by norm_num⟩
  · exact ⟨137, 5531, by norm_num⟩
  · exact ⟨11, 5659, by norm_num⟩
  · exact ⟨19, 5653, by norm_num⟩
  · exact ⟨5, 5669, by norm_num⟩
  · exact ⟨7, 5669, by norm_num⟩
  · exact ⟨19, 5659, by norm_num⟩
  · exact ⟨281, 5399, by norm_num⟩
  · exact ⟨43, 5639, by norm_num⟩
  · exact ⟨127, 5557, by norm_num⟩
  · exact ⟨167, 5519, by norm_num⟩
  · exact ⟨19, 5669, by norm_num⟩
  · exact ⟨277, 5413, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2846 (i : ℕ) (lo : 2846 ≤ i) (hi : i ≤ 2860) : Row i := by
  interval_cases i
  · exact ⟨23, 5669, by norm_num⟩
  · exact ⟨131, 5563, by norm_num⟩
  · exact ⟨13, 5683, by norm_num⟩
  · exact ⟨29, 5669, by norm_num⟩
  · exact ⟨31, 5669, by norm_num⟩
  · exact ⟨13, 5689, by norm_num⟩
  · exact ⟨443, 5261, by norm_num⟩
  · exact ⟨5, 5701, by norm_num⟩
  · exact ⟨7, 5701, by norm_num⟩
  · exact ⟨41, 5669, by norm_num⟩
  · exact ⟨53, 5659, by norm_num⟩
  · exact ⟨3, 5711, by norm_num⟩
  · exact ⟨197, 5519, by norm_num⟩
  · exact ⟨29, 5689, by norm_num⟩
  · exact ⟨37, 5683, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2861 (i : ℕ) (lo : 2861 ≤ i) (hi : i ≤ 2875) : Row i := by
  interval_cases i
  · exact ⟨5, 5717, by norm_num⟩
  · exact ⟨13, 5711, by norm_num⟩
  · exact ⟨43, 5683, by norm_num⟩
  · exact ⟨11, 5717, by norm_num⟩
  · exact ⟨37, 5693, by norm_num⟩
  · exact ⟨79, 5653, by norm_num⟩
  · exact ⟨257, 5477, by norm_num⟩
  · exact ⟨43, 5693, by norm_num⟩
  · exact ⟨79, 5659, by norm_num⟩
  · exact ⟨101, 5639, by norm_num⟩
  · exact ⟨53, 5689, by norm_num⟩
  · exact ⟨3, 5741, by norm_num⟩
  · exact ⟨557, 5189, by norm_num⟩
  · exact ⟨31, 5717, by norm_num⟩
  · exact ⟨97, 5653, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2876 (i : ℕ) (lo : 2876 ≤ i) (hi : i ≤ 2890) : Row i := by
  interval_cases i
  · exact ⟨41, 5711, by norm_num⟩
  · exact ⟨13, 5741, by norm_num⟩
  · exact ⟨7, 5749, by norm_num⟩
  · exact ⟨167, 5591, by norm_num⟩
  · exact ⟨277, 5483, by norm_num⟩
  · exact ⟨19, 5743, by norm_num⟩
  · exact ⟨23, 5741, by norm_num⟩
  · exact ⟨29, 5737, by norm_num⟩
  · exact ⟨109, 5659, by norm_num⟩
  · exact ⟨101, 5669, by norm_num⟩
  · exact ⟨23, 5749, by norm_num⟩
  · exact ⟨193, 5581, by norm_num⟩
  · exact ⟨383, 5393, by norm_num⟩
  · exact ⟨41, 5737, by norm_num⟩
  · exact ⟨37, 5743, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2891 (i : ℕ) (lo : 2891 ≤ i) (hi : i ≤ 2905) : Row i := by
  interval_cases i
  · exact ⟨113, 5669, by norm_num⟩
  · exact ⟨41, 5743, by norm_num⟩
  · exact ⟨7, 5779, by norm_num⟩
  · exact ⟨137, 5651, by norm_num⟩
  · exact ⟨7, 5783, by norm_num⟩
  · exact ⟨103, 5689, by norm_num⟩
  · exact ⟨11, 5783, by norm_num⟩
  · exact ⟨5, 5791, by norm_num⟩
  · exact ⟨157, 5641, by norm_num⟩
  · exact ⟨107, 5693, by norm_num⟩
  · exact ⟨53, 5749, by norm_num⟩
  · exact ⟨61, 5743, by norm_num⟩
  · exact ⟨23, 5783, by norm_num⟩
  · exact ⟨17, 5791, by norm_num⟩
  · exact ⟨67, 5743, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2906 (i : ℕ) (lo : 2906 ≤ i) (hi : i ≤ 2920) : Row i := by
  interval_cases i
  · exact ⟨71, 5741, by norm_num⟩
  · exact ⟨7, 5807, by norm_num⟩
  · exact ⟨67, 5749, by norm_num⟩
  · exact ⟨17, 5801, by norm_num⟩
  · exact ⟨7, 5813, by norm_num⟩
  · exact ⟨79, 5743, by norm_num⟩
  · exact ⟨17, 5807, by norm_num⟩
  · exact ⟨13, 5813, by norm_num⟩
  · exact ⟨37, 5791, by norm_num⟩
  · exact ⟨431, 5399, by norm_num⟩
  · exact ⟨5, 5827, by norm_num⟩
  · exact ⟨43, 5791, by norm_num⟩
  · exact ⟨29, 5807, by norm_num⟩
  · exact ⟨17, 5821, by norm_num⟩
  · exact ⟨97, 5743, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2921 (i : ℕ) (lo : 2921 ≤ i) (hi : i ≤ 2935) : Row i := by
  interval_cases i
  · exact ⟨29, 5813, by norm_num⟩
  · exact ⟨53, 5791, by norm_num⟩
  · exact ⟨163, 5683, by norm_num⟩
  · exact ⟨47, 5801, by norm_num⟩
  · exact ⟨107, 5743, by norm_num⟩
  · exact ⟨3, 5849, by norm_num⟩
  · exact ⟨5, 5849, by norm_num⟩
  · exact ⟨7, 5849, by norm_num⟩
  · exact ⟨7, 5851, by norm_num⟩
  · exact ⟨17, 5843, by norm_num⟩
  · exact ⟨5, 5857, by norm_num⟩
  · exact ⟨13, 5851, by norm_num⟩
  · exact ⟨5, 5861, by norm_num⟩
  · exact ⟨7, 5861, by norm_num⟩
  · exact ⟨751, 5119, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2936 (i : ℕ) (lo : 2936 ≤ i) (hi : i ≤ 2950) : Row i := by
  interval_cases i
  · exact ⟨179, 5693, by norm_num⟩
  · exact ⟨61, 5813, by norm_num⟩
  · exact ⟨127, 5749, by norm_num⟩
  · exact ⟨11, 5867, by norm_num⟩
  · exact ⟨11, 5869, by norm_num⟩
  · exact ⟨13, 5869, by norm_num⟩
  · exact ⟨17, 5867, by norm_num⟩
  · exact ⟨7, 5879, by norm_num⟩
  · exact ⟨7, 5881, by norm_num⟩
  · exact ⟨47, 5843, by norm_num⟩
  · exact ⟨31, 5861, by norm_num⟩
  · exact ⟨13, 5881, by norm_num⟩
  · exact ⟨17, 5879, by norm_num⟩
  · exact ⟨17, 5881, by norm_num⟩
  · exact ⟨211, 5689, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2951 (i : ℕ) (lo : 2951 ≤ i) (hi : i ≤ 2965) : Row i := by
  interval_cases i
  · exact ⟨89, 5813, by norm_num⟩
  · exact ⟨23, 5881, by norm_num⟩
  · exact ⟨3, 5903, by norm_num⟩
  · exact ⟨11, 5897, by norm_num⟩
  · exact ⟨7, 5903, by norm_num⟩
  · exact ⟨31, 5881, by norm_num⟩
  · exact ⟨197, 5717, by norm_num⟩
  · exact ⟨19, 5897, by norm_num⟩
  · exact ⟨61, 5857, by norm_num⟩
  · exact ⟨17, 5903, by norm_num⟩
  · exact ⟨71, 5851, by norm_num⟩
  · exact ⟨223, 5701, by norm_num⟩
  · exact ⟨23, 5903, by norm_num⟩
  · exact ⟨67, 5861, by norm_num⟩
  · exact ⟨7, 5923, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2966 (i : ℕ) (lo : 2966 ≤ i) (hi : i ≤ 2980) : Row i := by
  interval_cases i
  · exact ⟨29, 5903, by norm_num⟩
  · exact ⟨11, 5923, by norm_num⟩
  · exact ⟨79, 5857, by norm_num⟩
  · exact ⟨41, 5897, by norm_num⟩
  · exact ⟨71, 5869, by norm_num⟩
  · exact ⟨151, 5791, by norm_num⟩
  · exact ⟨17, 5927, by norm_num⟩
  · exact ⟨19, 5927, by norm_num⟩
  · exact ⟨67, 5881, by norm_num⟩
  · exact ⟨11, 5939, by norm_num⟩
  · exact ⟨71, 5881, by norm_num⟩
  · exact ⟨73, 5881, by norm_num⟩
  · exact ⟨29, 5927, by norm_num⟩
  · exact ⟨31, 5927, by norm_num⟩
  · exact ⟨37, 5923, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2981 (i : ℕ) (lo : 2981 ≤ i) (hi : i ≤ 2995) : Row i := by
  interval_cases i
  · exact ⟨251, 5711, by norm_num⟩
  · exact ⟨11, 5953, by norm_num⟩
  · exact ⟨313, 5653, by norm_num⟩
  · exact ⟨29, 5939, by norm_num⟩
  · exact ⟨67, 5903, by norm_num⟩
  · exact ⟨19, 5953, by norm_num⟩
  · exact ⟨131, 5843, by norm_num⟩
  · exact ⟨23, 5953, by norm_num⟩
  · exact ⟨97, 5881, by norm_num⟩
  · exact ⟨101, 5879, by norm_num⟩
  · exact ⟨59, 5923, by norm_num⟩
  · exact ⟨127, 5857, by norm_num⟩
  · exact ⟨59, 5927, by norm_num⟩
  · exact ⟨61, 5927, by norm_num⟩
  · exact ⟨307, 5683, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2996 (i : ℕ) (lo : 2996 ≤ i) (hi : i ≤ 3010) : Row i := by
  interval_cases i
  · exact ⟨89, 5903, by norm_num⟩
  · exact ⟨41, 5953, by norm_num⟩
  · exact ⟨73, 5923, by norm_num⟩
  · exact ⟨11, 5987, by norm_num⟩
  · exact ⟨61, 5939, by norm_num⟩
  · exact ⟨163, 5839, by norm_num⟩
  · exact ⟨101, 5903, by norm_num⟩
  · exact ⟨109, 5897, by norm_num⟩
  · exact ⟨127, 5881, by norm_num⟩
  · exact ⟨71, 5939, by norm_num⟩
  · exact ⟨151, 5861, by norm_num⟩
  · exact ⟨61, 5953, by norm_num⟩
  · exact ⟨29, 5987, by norm_num⟩
  · exact ⟨37, 5981, by norm_num⟩
  · exact ⟨67, 5953, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases3011 (i : ℕ) (lo : 3011 ≤ i) (hi : i ≤ 3025) : Row i := by
  interval_cases i
  · exact ⟨83, 5939, by norm_num⟩
  · exact ⟨163, 5861, by norm_num⟩
  · exact ⟨337, 5689, by norm_num⟩
  · exact ⟨89, 5939, by norm_num⟩
  · exact ⟨107, 5923, by norm_num⟩
  · exact ⟨379, 5653, by norm_num⟩
  · exact ⟨23, 6011, by norm_num⟩
  · exact ⟨83, 5953, by norm_num⟩
  · exact ⟨31, 6007, by norm_num⟩
  · exact ⟨191, 5849, by norm_num⟩
  · exact ⟨5, 6037, by norm_num⟩
  · exact ⟨163, 5881, by norm_num⟩
  · exact ⟨17, 6029, by norm_num⟩
  · exact ⟨37, 6011, by norm_num⟩
  · exact ⟨7, 6043, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases3026 (i : ℕ) (lo : 3026 ≤ i) (hi : i ≤ 3040) : Row i := by
  interval_cases i
  · exact ⟨41, 6011, by norm_num⟩
  · exact ⟨197, 5857, by norm_num⟩
  · exact ⟨3, 6053, by norm_num⟩
  · exact ⟨131, 5927, by norm_num⟩
  · exact ⟨17, 6043, by norm_num⟩
  · exact ⟨19, 6043, by norm_num⟩
  · exact ⟨11, 6053, by norm_num⟩
  · exact ⟨13, 6053, by norm_num⟩
  · exact ⟨331, 5737, by norm_num⟩
  · exact ⟨191, 5879, by norm_num⟩
  · exact ⟨19, 6053, by norm_num⟩
  · exact ⟨37, 6037, by norm_num⟩
  · exact ⟨23, 6053, by norm_num⟩
  · exact ⟨11, 6067, by norm_num⟩
  · exact ⟨127, 5953, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases3041 (i : ℕ) (lo : 3041 ≤ i) (hi : i ≤ 3055) : Row i := by
  interval_cases i
  · exact ⟨431, 5651, by norm_num⟩
  · exact ⟨31, 6053, by norm_num⟩
  · exact ⟨7, 6079, by norm_num⟩
  · exact ⟨41, 6047, by norm_num⟩
  · exact ⟨61, 6029, by norm_num⟩
  · exact ⟨13, 6079, by norm_num⟩
  · exact ⟨5, 6089, by norm_num⟩
  · exact ⟨347, 5749, by norm_num⟩
  · exact ⟨7, 6091, by norm_num⟩
  · exact ⟨11, 6089, by norm_num⟩
  · exact ⟨11, 6091, by norm_num⟩
  · exact ⟨3, 6101, by norm_num⟩
  · exact ⟨5, 6101, by norm_num⟩
  · exact ⟨19, 6089, by norm_num⟩
  · exact ⟨67, 6043, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases3056 (i : ℕ) (lo : 3056 ≤ i) (hi : i ≤ 3070) : Row i := by
  interval_cases i
  · exact ⟨23, 6089, by norm_num⟩
  · exact ⟨47, 6067, by norm_num⟩
  · exact ⟨3, 6113, by norm_num⟩
  · exact ⟨107, 6011, by norm_num⟩
  · exact ⟨7, 6113, by norm_num⟩
  · exact ⟨241, 5881, by norm_num⟩
  · exact ⟨23, 6101, by norm_num⟩
  · exact ⟨47, 6079, by norm_num⟩
  · exact ⟨37, 6091, by norm_num⟩
  · exact ⟨101, 6029, by norm_num⟩
  · exact ⟨19, 6113, by norm_num⟩
  · exact ⟨3, 6131, by norm_num⟩
  · exact ⟨5, 6131, by norm_num⟩
  · exact ⟨7, 6131, by norm_num⟩
  · exact ⟨271, 5869, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases3071 (i : ℕ) (lo : 3071 ≤ i) (hi : i ≤ 3085) : Row i := by
  interval_cases i
  · exact ⟨89, 6053, by norm_num⟩
  · exact ⟨11, 6133, by norm_num⟩
  · exact ⟨13, 6133, by norm_num⟩
  · exact ⟨167, 5981, by norm_num⟩
  · exact ⟨17, 6133, by norm_num⟩
  · exact ⟨463, 5689, by norm_num⟩
  · exact ⟨173, 5981, by norm_num⟩
  · exact ⟨13, 6143, by norm_num⟩
  · exact ⟨37, 6121, by norm_num⟩
  · exact ⟨47, 6113, by norm_num⟩
  · exact ⟨11, 6151, by norm_num⟩
  · exact ⟨13, 6151, by norm_num⟩
  · exact ⟨113, 6053, by norm_num⟩
  · exact ⟨131, 6037, by norm_num⟩
  · exact ⟨127, 6043, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases3086 (i : ℕ) (lo : 3086 ≤ i) (hi : i ≤ 3100) : Row i := by
  interval_cases i
  · exact ⟨29, 6143, by norm_num⟩
  · exact ⟨137, 6037, by norm_num⟩
  · exact ⟨3, 6173, by norm_num⟩
  · exact ⟨47, 6131, by norm_num⟩
  · exact ⟨151, 6029, by norm_num⟩
  · exact ⟨19, 6163, by norm_num⟩
  · exact ⟨41, 6143, by norm_num⟩
  · exact ⟨23, 6163, by norm_num⟩
  · exact ⟨37, 6151, by norm_num⟩
  · exact ⟨101, 6089, by norm_num⟩
  · exact ⟨71, 6121, by norm_num⟩
  · exact ⟨631, 5563, by norm_num⟩
  · exact ⟨257, 5939, by norm_num⟩
  · exact ⟨47, 6151, by norm_num⟩
  · exact ⟨67, 6133, by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 2801 ≤ i) (hi : i ≤ 3100) : Row i := by
  by_cases hb2801 : i ≤ 2815
  · exact cases2801 i (by omega) hb2801
  by_cases hb2816 : i ≤ 2830
  · exact cases2816 i (by omega) hb2816
  by_cases hb2831 : i ≤ 2845
  · exact cases2831 i (by omega) hb2831
  by_cases hb2846 : i ≤ 2860
  · exact cases2846 i (by omega) hb2846
  by_cases hb2861 : i ≤ 2875
  · exact cases2861 i (by omega) hb2861
  by_cases hb2876 : i ≤ 2890
  · exact cases2876 i (by omega) hb2876
  by_cases hb2891 : i ≤ 2905
  · exact cases2891 i (by omega) hb2891
  by_cases hb2906 : i ≤ 2920
  · exact cases2906 i (by omega) hb2906
  by_cases hb2921 : i ≤ 2935
  · exact cases2921 i (by omega) hb2921
  by_cases hb2936 : i ≤ 2950
  · exact cases2936 i (by omega) hb2936
  by_cases hb2951 : i ≤ 2965
  · exact cases2951 i (by omega) hb2951
  by_cases hb2966 : i ≤ 2980
  · exact cases2966 i (by omega) hb2966
  by_cases hb2981 : i ≤ 2995
  · exact cases2981 i (by omega) hb2981
  by_cases hb2996 : i ≤ 3010
  · exact cases2996 i (by omega) hb2996
  by_cases hb3011 : i ≤ 3025
  · exact cases3011 i (by omega) hb3011
  by_cases hb3026 : i ≤ 3040
  · exact cases3026 i (by omega) hb3026
  by_cases hb3041 : i ≤ 3055
  · exact cases3041 i (by omega) hb3041
  by_cases hb3056 : i ≤ 3070
  · exact cases3056 i (by omega) hb3056
  by_cases hb3071 : i ≤ 3085
  · exact cases3071 i (by omega) hb3071
  exact cases3086 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a227909_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi _
  exact allCases n (by omega) hhi
