import OMAReductions.R_oeis_a292084_R1_H2_R1_H2_R1

-- Choose q congruent to 3 modulo 4 and solve for p.
private abbrev Row (i : ℕ) : Prop :=
  let n := 2 * i + 1
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q%4=3 ∧ q ≤ 4*n-3 ∧ 2*p+1=(2*n-1)*q

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases76 (i : ℕ) (lo : 76 ≤ i) (hi : i ≤ 90) : Row i := by
  interval_cases i
  · exact ⟨457, 3, by norm_num⟩
  · exact ⟨463, 3, by norm_num⟩
  · exact ⟨1721, 11, by norm_num⟩
  · exact ⟨1109, 7, by norm_num⟩
  · exact ⟨1123, 7, by norm_num⟩
  · exact ⟨487, 3, by norm_num⟩
  · exact ⟨1151, 7, by norm_num⟩
  · exact ⟨499, 3, by norm_num⟩
  · exact ⟨7919, 47, by norm_num⟩
  · exact ⟨1193, 7, by norm_num⟩
  · exact ⟨3967, 23, by norm_num⟩
  · exact ⟨523, 3, by norm_num⟩
  · exact ⟨5471, 31, by norm_num⟩
  · exact ⟨1249, 7, by norm_num⟩
  · exact ⟨541, 3, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases91 (i : ℕ) (lo : 91 ≤ i) (hi : i ≤ 105) : Row i := by
  interval_cases i
  · exact ⟨547, 3, by norm_num⟩
  · exact ⟨1291, 7, by norm_num⟩
  · exact ⟨4289, 23, by norm_num⟩
  · exact ⟨1319, 7, by norm_num⟩
  · exact ⟨571, 3, by norm_num⟩
  · exact ⟨577, 3, by norm_num⟩
  · exact ⟨1361, 7, by norm_num⟩
  · exact ⟨2161, 11, by norm_num⟩
  · exact ⟨26003, 131, by norm_num⟩
  · exact ⟨601, 3, by norm_num⟩
  · exact ⟨607, 3, by norm_num⟩
  · exact ⟨613, 3, by norm_num⟩
  · exact ⟨619, 3, by norm_num⟩
  · exact ⟨1459, 7, by norm_num⟩
  · exact ⟨631, 3, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases106 (i : ℕ) (lo : 106 ≤ i) (hi : i ≤ 120) : Row i := by
  interval_cases i
  · exact ⟨1487, 7, by norm_num⟩
  · exact ⟨643, 3, by norm_num⟩
  · exact ⟨2381, 11, by norm_num⟩
  · exact ⟨14639, 67, by norm_num⟩
  · exact ⟨661, 3, by norm_num⟩
  · exact ⟨2447, 11, by norm_num⟩
  · exact ⟨673, 3, by norm_num⟩
  · exact ⟨5209, 23, by norm_num⟩
  · exact ⟨10739, 47, by norm_num⟩
  · exact ⟨691, 3, by norm_num⟩
  · exact ⟨1627, 7, by norm_num⟩
  · exact ⟨2579, 11, by norm_num⟩
  · exact ⟨709, 3, by norm_num⟩
  · exact ⟨1669, 7, by norm_num⟩
  · exact ⟨5531, 23, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases121 (i : ℕ) (lo : 121 ≤ i) (hi : i ≤ 135) : Row i := by
  interval_cases i
  · exact ⟨727, 3, by norm_num⟩
  · exact ⟨733, 3, by norm_num⟩
  · exact ⟨739, 3, by norm_num⟩
  · exact ⟨4721, 19, by norm_num⟩
  · exact ⟨751, 3, by norm_num⟩
  · exact ⟨757, 3, by norm_num⟩
  · exact ⟨32321, 127, by norm_num⟩
  · exact ⟨769, 3, by norm_num⟩
  · exact ⟨2843, 11, by norm_num⟩
  · exact ⟨1823, 7, by norm_num⟩
  · exact ⟨787, 3, by norm_num⟩
  · exact ⟨2909, 11, by norm_num⟩
  · exact ⟨27449, 103, by norm_num⟩
  · exact ⟨1879, 7, by norm_num⟩
  · exact ⟨811, 3, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases136 (i : ℕ) (lo : 136 ≤ i) (hi : i ≤ 150) : Row i := by
  interval_cases i
  · exact ⟨1907, 7, by norm_num⟩
  · exact ⟨823, 3, by norm_num⟩
  · exact ⟨829, 3, by norm_num⟩
  · exact ⟨1949, 7, by norm_num⟩
  · exact ⟨6451, 23, by norm_num⟩
  · exact ⟨23447, 83, by norm_num⟩
  · exact ⟨853, 3, by norm_num⟩
  · exact ⟨859, 3, by norm_num⟩
  · exact ⟨17021, 59, by norm_num⟩
  · exact ⟨5519, 19, by norm_num⟩
  · exact ⟨877, 3, by norm_num⟩
  · exact ⟨883, 3, by norm_num⟩
  · exact ⟨30539, 103, by norm_num⟩
  · exact ⟨2089, 7, by norm_num⟩
  · exact ⟨6911, 23, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases151 (i : ℕ) (lo : 151 ≤ i) (hi : i ≤ 165) : Row i := by
  interval_cases i
  · exact ⟨907, 3, by norm_num⟩
  · exact ⟨2131, 7, by norm_num⟩
  · exact ⟨919, 3, by norm_num⟩
  · exact ⟨5861, 19, by norm_num⟩
  · exact ⟨14593, 47, by norm_num⟩
  · exact ⟨937, 3, by norm_num⟩
  · exact ⟨9749, 31, by norm_num⟩
  · exact ⟨9811, 31, by norm_num⟩
  · exact ⟨14969, 47, by norm_num⟩
  · exact ⟨2243, 7, by norm_num⟩
  · exact ⟨967, 3, by norm_num⟩
  · exact ⟨23039, 71, by norm_num⟩
  · exact ⟨6203, 19, by norm_num⟩
  · exact ⟨3613, 11, by norm_num⟩
  · exact ⟨991, 3, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases166 (i : ℕ) (lo : 166 ≤ i) (hi : i ≤ 180) : Row i := by
  interval_cases i
  · exact ⟨997, 3, by norm_num⟩
  · exact ⟨2341, 7, by norm_num⟩
  · exact ⟨1009, 3, by norm_num⟩
  · exact ⟨22679, 67, by norm_num⟩
  · exact ⟨1021, 3, by norm_num⟩
  · exact ⟨3767, 11, by norm_num⟩
  · exact ⟨1033, 3, by norm_num⟩
  · exact ⟨1039, 3, by norm_num⟩
  · exact ⟨3833, 11, by norm_num⟩
  · exact ⟨1051, 3, by norm_num⟩
  · exact ⟨2467, 7, by norm_num⟩
  · exact ⟨1063, 3, by norm_num⟩
  · exact ⟨1069, 3, by norm_num⟩
  · exact ⟨3943, 11, by norm_num⟩
  · exact ⟨8291, 23, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases181 (i : ℕ) (lo : 181 ≤ i) (hi : i ≤ 195) : Row i := by
  interval_cases i
  · exact ⟨1087, 3, by norm_num⟩
  · exact ⟨1093, 3, by norm_num⟩
  · exact ⟨8429, 23, by norm_num⟩
  · exact ⟨2579, 7, by norm_num⟩
  · exact ⟨2593, 7, by norm_num⟩
  · exact ⟨1117, 3, by norm_num⟩
  · exact ⟨1123, 3, by norm_num⟩
  · exact ⟨1129, 3, by norm_num⟩
  · exact ⟨17789, 47, by norm_num⟩
  · exact ⟨2663, 7, by norm_num⟩
  · exact ⟨2677, 7, by norm_num⟩
  · exact ⟨1153, 3, by norm_num⟩
  · exact ⟨11981, 31, by norm_num⟩
  · exact ⟨2719, 7, by norm_num⟩
  · exact ⟨1171, 3, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases196 (i : ℕ) (lo : 196 ≤ i) (hi : i ≤ 210) : Row i := by
  interval_cases i
  · exact ⟨7457, 19, by norm_num⟩
  · exact ⟨4339, 11, by norm_num⟩
  · exact ⟨28151, 71, by norm_num⟩
  · exact ⟨2789, 7, by norm_num⟩
  · exact ⟨1201, 3, by norm_num⟩
  · exact ⟨9257, 23, by norm_num⟩
  · exact ⟨1213, 3, by norm_num⟩
  · exact ⟨7723, 19, by norm_num⟩
  · exact ⟨4493, 11, by norm_num⟩
  · exact ⟨1231, 3, by norm_num⟩
  · exact ⟨1237, 3, by norm_num⟩
  · exact ⟨9533, 23, by norm_num⟩
  · exact ⟨1249, 3, by norm_num⟩
  · exact ⟨4603, 11, by norm_num⟩
  · exact ⟨19763, 47, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases211 (i : ℕ) (lo : 211 ≤ i) (hi : i ≤ 225) : Row i := by
  interval_cases i
  · exact ⟨2957, 7, by norm_num⟩
  · exact ⟨2971, 7, by norm_num⟩
  · exact ⟨1279, 3, by norm_num⟩
  · exact ⟨2999, 7, by norm_num⟩
  · exact ⟨1291, 3, by norm_num⟩
  · exact ⟨1297, 3, by norm_num⟩
  · exact ⟨1303, 3, by norm_num⟩
  · exact ⟨4801, 11, by norm_num⟩
  · exact ⟨46919, 107, by norm_num⟩
  · exact ⟨1321, 3, by norm_num⟩
  · exact ⟨1327, 3, by norm_num⟩
  · exact ⟨4889, 11, by norm_num⟩
  · exact ⟨13841, 31, by norm_num⟩
  · exact ⟨4933, 11, by norm_num⟩
  · exact ⟨161729, 359, by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 76 ≤ i) (hi : i ≤ 225) : Row i := by
  by_cases hb76 : i ≤ 90
  · exact cases76 i (by omega) hb76
  by_cases hb91 : i ≤ 105
  · exact cases91 i (by omega) hb91
  by_cases hb106 : i ≤ 120
  · exact cases106 i (by omega) hb106
  by_cases hb121 : i ≤ 135
  · exact cases121 i (by omega) hb121
  by_cases hb136 : i ≤ 150
  · exact cases136 i (by omega) hb136
  by_cases hb151 : i ≤ 165
  · exact cases151 i (by omega) hb151
  by_cases hb166 : i ≤ 180
  · exact cases166 i (by omega) hb166
  by_cases hb181 : i ≤ 195
  · exact cases181 i (by omega) hb181
  by_cases hb196 : i ≤ 210
  · exact cases196 i (by omega) hb196
  exact cases211 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a292084_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi hm
  have he : n = 2 * (n / 2) + 1 := by omega
  have h := allCases (n / 2) (by omega) (by omega)
  unfold Row at h
  rw [← he] at h
  exact h
