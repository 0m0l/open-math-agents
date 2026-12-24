import OMAReductions.R_oeis_a350694_R1_H2_R1

-- Positive even terms in A350694.
private abbrev Row (i : ℕ) : Prop :=
  ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ (p + q + r).Prime ∧ 2*i = p * q + r

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases5001 (i : ℕ) (lo : 5001 ≤ i) (hi : i ≤ 5008) : Row i := by
  interval_cases i
  · exact ⟨5, 19, 9907, by norm_num⟩
  · exact ⟨3, 179, 9467, by norm_num⟩
  · exact ⟨3, 79, 9769, by norm_num⟩
  · exact ⟨5, 73, 9643, by norm_num⟩
  · exact ⟨3, 23, 9941, by norm_num⟩
  · exact ⟨3, 37, 9901, by norm_num⟩
  · exact ⟨5, 13, 9949, by norm_num⟩
  · exact ⟨3, 59, 9839, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases5009 (i : ℕ) (lo : 5009 ≤ i) (hi : i ≤ 5016) : Row i := by
  interval_cases i
  · exact ⟨3, 67, 9817, by norm_num⟩
  · exact ⟨7, 13, 9929, by norm_num⟩
  · exact ⟨3, 197, 9431, by norm_num⟩
  · exact ⟨3, 97, 9733, by norm_num⟩
  · exact ⟨5, 31, 9871, by norm_num⟩
  · exact ⟨3, 29, 9941, by norm_num⟩
  · exact ⟨3, 73, 9811, by norm_num⟩
  · exact ⟨5, 67, 9697, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases5017 (i : ℕ) (lo : 5017 ≤ i) (hi : i ≤ 5024) : Row i := by
  interval_cases i
  · exact ⟨3, 89, 9767, by norm_num⟩
  · exact ⟨3, 283, 9187, by norm_num⟩
  · exact ⟨5, 151, 9283, by norm_num⟩
  · exact ⟨3, 107, 9719, by norm_num⟩
  · exact ⟨3, 61, 9859, by norm_num⟩
  · exact ⟨5, 19, 9949, by norm_num⟩
  · exact ⟨3, 41, 9923, by norm_num⟩
  · exact ⟨3, 109, 9721, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases5025 (i : ℕ) (lo : 5025 ≤ i) (hi : i ≤ 5032) : Row i := by
  interval_cases i
  · exact ⟨7, 31, 9833, by norm_num⟩
  · exact ⟨3, 41, 9929, by norm_num⟩
  · exact ⟨3, 907, 7333, by norm_num⟩
  · exact ⟨5, 181, 9151, by norm_num⟩
  · exact ⟨3, 89, 9791, by norm_num⟩
  · exact ⟨3, 67, 9859, by norm_num⟩
  · exact ⟨5, 157, 9277, by norm_num⟩
  · exact ⟨3, 47, 9923, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases5033 (i : ℕ) (lo : 5033 ≤ i) (hi : i ≤ 5040) : Row i := by
  interval_cases i
  · exact ⟨3, 31, 9973, by norm_num⟩
  · exact ⟨5, 229, 8923, by norm_num⟩
  · exact ⟨3, 3, 10061, by norm_num⟩
  · exact ⟨3, 67, 9871, by norm_num⟩
  · exact ⟨5, 43, 9859, by norm_num⟩
  · exact ⟨3, 5, 10061, by norm_num⟩
  · exact ⟨3, 37, 9967, by norm_num⟩
  · exact ⟨7, 1439, 7, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases5041 (i : ℕ) (lo : 5041 ≤ i) (hi : i ≤ 5048) : Row i := by
  interval_cases i
  · exact ⟨3, 113, 9743, by norm_num⟩
  · exact ⟨3, 229, 9397, by norm_num⟩
  · exact ⟨5, 31, 9931, by norm_num⟩
  · exact ⟨3, 137, 9677, by norm_num⟩
  · exact ⟨3, 7, 10069, by norm_num⟩
  · exact ⟨5, 37, 9907, by norm_num⟩
  · exact ⟨3, 29, 10007, by norm_num⟩
  · exact ⟨3, 19, 10039, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases5049 (i : ℕ) (lo : 5049 ≤ i) (hi : i ≤ 5056) : Row i := by
  interval_cases i
  · exact ⟨5, 43, 9883, by norm_num⟩
  · exact ⟨3, 137, 9689, by norm_num⟩
  · exact ⟨3, 3, 10093, by norm_num⟩
  · exact ⟨5, 73, 9739, by norm_num⟩
  · exact ⟨3, 5, 10091, by norm_num⟩
  · exact ⟨3, 307, 9187, by norm_num⟩
  · exact ⟨7, 101, 9403, by norm_num⟩
  · exact ⟨3, 11, 10079, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases5057 (i : ℕ) (lo : 5057 ≤ i) (hi : i ≤ 5064) : Row i := by
  interval_cases i
  · exact ⟨3, 7, 10093, by norm_num⟩
  · exact ⟨5, 37, 9931, by norm_num⟩
  · exact ⟨3, 5, 10103, by norm_num⟩
  · exact ⟨3, 97, 9829, by norm_num⟩
  · exact ⟨5, 61, 9817, by norm_num⟩
  · exact ⟨3, 29, 10037, by norm_num⟩
  · exact ⟨3, 19, 10069, by norm_num⟩
  · exact ⟨5, 31, 9973, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases5065 (i : ℕ) (lo : 5065 ≤ i) (hi : i ≤ 5072) : Row i := by
  interval_cases i
  · exact ⟨3, 17, 10079, by norm_num⟩
  · exact ⟨3, 151, 9679, by norm_num⟩
  · exact ⟨5, 7, 10099, by norm_num⟩
  · exact ⟨3, 23, 10067, by norm_num⟩
  · exact ⟨3, 109, 9811, by norm_num⟩
  · exact ⟨7, 53, 9769, by norm_num⟩
  · exact ⟨3, 3, 10133, by norm_num⟩
  · exact ⟨3, 109, 9817, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases5073 (i : ℕ) (lo : 5073 ≤ i) (hi : i ≤ 5080) : Row i := by
  interval_cases i
  · exact ⟨5, 67, 9811, by norm_num⟩
  · exact ⟨3, 5, 10133, by norm_num⟩
  · exact ⟨3, 37, 10039, by norm_num⟩
  · exact ⟨5, 37, 9967, by norm_num⟩
  · exact ⟨3, 29, 10067, by norm_num⟩
  · exact ⟨2, 5077, 2, by norm_num⟩
  · exact ⟨5, 13, 10093, by norm_num⟩
  · exact ⟨3, 107, 9839, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases5081 (i : ℕ) (lo : 5081 ≤ i) (hi : i ≤ 5088) : Row i := by
  interval_cases i
  · exact ⟨3, 7, 10141, by norm_num⟩
  · exact ⟨5, 19, 10069, by norm_num⟩
  · exact ⟨3, 5, 10151, by norm_num⟩
  · exact ⟨3, 19, 10111, by norm_num⟩
  · exact ⟨7, 11, 10093, by norm_num⟩
  · exact ⟨3, 3, 10163, by norm_num⟩
  · exact ⟨3, 277, 9343, by norm_num⟩
  · exact ⟨5, 103, 9661, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases5089 (i : ℕ) (lo : 5089 ≤ i) (hi : i ≤ 5096) : Row i := by
  interval_cases i
  · exact ⟨3, 107, 9857, by norm_num⟩
  · exact ⟨3, 7, 10159, by norm_num⟩
  · exact ⟨5, 79, 9787, by norm_num⟩
  · exact ⟨3, 5, 10169, by norm_num⟩
  · exact ⟨3, 151, 9733, by norm_num⟩
  · exact ⟨5, 61, 9883, by norm_num⟩
  · exact ⟨3, 17, 10139, by norm_num⟩
  · exact ⟨3, 31, 10099, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases5097 (i : ℕ) (lo : 5097 ≤ i) (hi : i ≤ 5104) : Row i := by
  interval_cases i
  · exact ⟨5, 67, 9859, by norm_num⟩
  · exact ⟨3, 11, 10163, by norm_num⟩
  · exact ⟨3, 19, 10141, by norm_num⟩
  · exact ⟨7, 19, 10067, by norm_num⟩
  · exact ⟨3, 23, 10133, by norm_num⟩
  · exact ⟨3, 37, 10093, by norm_num⟩
  · exact ⟨5, 13, 10141, by norm_num⟩
  · exact ⟨3, 239, 9491, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases5105 (i : ℕ) (lo : 5105 ≤ i) (hi : i ≤ 5112) : Row i := by
  interval_cases i
  · exact ⟨3, 37, 10099, by norm_num⟩
  · exact ⟨5, 61, 9907, by norm_num⟩
  · exact ⟨3, 59, 10037, by norm_num⟩
  · exact ⟨3, 13, 10177, by norm_num⟩
  · exact ⟨5, 151, 9463, by norm_num⟩
  · exact ⟨3, 23, 10151, by norm_num⟩
  · exact ⟨3, 37, 10111, by norm_num⟩
  · exact ⟨3, 3407, 3, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases5113 (i : ℕ) (lo : 5113 ≤ i) (hi : i ≤ 5120) : Row i := by
  interval_cases i
  · exact ⟨3, 131, 9833, by norm_num⟩
  · exact ⟨3, 199, 9631, by norm_num⟩
  · exact ⟨7, 13, 10139, by norm_num⟩
  · exact ⟨3, 47, 10091, by norm_num⟩
  · exact ⟨3, 349, 9187, by norm_num⟩
  · exact ⟨5, 67, 9901, by norm_num⟩
  · exact ⟨3, 617, 8387, by norm_num⟩
  · exact ⟨3, 103, 9931, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases5121 (i : ℕ) (lo : 5121 ≤ i) (hi : i ≤ 5128) : Row i := by
  interval_cases i
  · exact ⟨5, 109, 9697, by norm_num⟩
  · exact ⟨3, 137, 9833, by norm_num⟩
  · exact ⟨3, 79, 10009, by norm_num⟩
  · exact ⟨5, 163, 9433, by norm_num⟩
  · exact ⟨3, 71, 10037, by norm_num⟩
  · exact ⟨3, 31, 10159, by norm_num⟩
  · exact ⟨5, 37, 10069, by norm_num⟩
  · exact ⟨3, 3, 10247, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases5129 (i : ℕ) (lo : 5129 ≤ i) (hi : i ≤ 5136) : Row i := by
  interval_cases i
  · exact ⟨3, 97, 9967, by norm_num⟩
  · exact ⟨7, 61, 9833, by norm_num⟩
  · exact ⟨3, 3, 10253, by norm_num⟩
  · exact ⟨3, 7, 10243, by norm_num⟩
  · exact ⟨5, 97, 9781, by norm_num⟩
  · exact ⟨3, 227, 9587, by norm_num⟩
  · exact ⟨3, 31, 10177, by norm_num⟩
  · exact ⟨5, 307, 8737, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases5137 (i : ℕ) (lo : 5137 ≤ i) (hi : i ≤ 5144) : Row i := by
  interval_cases i
  · exact ⟨3, 5, 10259, by norm_num⟩
  · exact ⟨3, 3, 10267, by norm_num⟩
  · exact ⟨5, 61, 9973, by norm_num⟩
  · exact ⟨3, 71, 10067, by norm_num⟩
  · exact ⟨3, 13, 10243, by norm_num⟩
  · exact ⟨5, 37, 10099, by norm_num⟩
  · exact ⟨3, 11, 10253, by norm_num⟩
  · exact ⟨3, 127, 9907, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases5145 (i : ℕ) (lo : 5145 ≤ i) (hi : i ≤ 5150) : Row i := by
  interval_cases i
  · exact ⟨11, 37, 9883, by norm_num⟩
  · exact ⟨3, 11, 10259, by norm_num⟩
  · exact ⟨3, 67, 10093, by norm_num⟩
  · exact ⟨5, 31, 10141, by norm_num⟩
  · exact ⟨3, 17, 10247, by norm_num⟩
  · exact ⟨3, 67, 10099, by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 5001 ≤ i) (hi : i ≤ 5150) : Row i := by
  by_cases hb5001 : i ≤ 5008
  · exact cases5001 i (by omega) hb5001
  by_cases hb5009 : i ≤ 5016
  · exact cases5009 i (by omega) hb5009
  by_cases hb5017 : i ≤ 5024
  · exact cases5017 i (by omega) hb5017
  by_cases hb5025 : i ≤ 5032
  · exact cases5025 i (by omega) hb5025
  by_cases hb5033 : i ≤ 5040
  · exact cases5033 i (by omega) hb5033
  by_cases hb5041 : i ≤ 5048
  · exact cases5041 i (by omega) hb5041
  by_cases hb5049 : i ≤ 5056
  · exact cases5049 i (by omega) hb5049
  by_cases hb5057 : i ≤ 5064
  · exact cases5057 i (by omega) hb5057
  by_cases hb5065 : i ≤ 5072
  · exact cases5065 i (by omega) hb5065
  by_cases hb5073 : i ≤ 5080
  · exact cases5073 i (by omega) hb5073
  by_cases hb5081 : i ≤ 5088
  · exact cases5081 i (by omega) hb5081
  by_cases hb5089 : i ≤ 5096
  · exact cases5089 i (by omega) hb5089
  by_cases hb5097 : i ≤ 5104
  · exact cases5097 i (by omega) hb5097
  by_cases hb5105 : i ≤ 5112
  · exact cases5105 i (by omega) hb5105
  by_cases hb5113 : i ≤ 5120
  · exact cases5113 i (by omega) hb5113
  by_cases hb5121 : i ≤ 5128
  · exact cases5121 i (by omega) hb5121
  by_cases hb5129 : i ≤ 5136
  · exact cases5129 i (by omega) hb5129
  by_cases hb5137 : i ≤ 5144
  · exact cases5137 i (by omega) hb5137
  exact cases5145 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a350694_R1_H2_R1.H1 := by
  intro n hl hh he
  obtain ⟨j,hj⟩ := he
  have h := allCases (n / 2) (by omega) (by omega)
  unfold Row at h
  rw [show 2*(n/2)=n by omega] at h
  exact h
