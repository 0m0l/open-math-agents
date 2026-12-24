import OMAReductions.R_mse_2751545_R1_H2_R1_H3_R1_H2_R1

-- The search supplies witnesses without the nonsquare premise.
private abbrev Row (i : ℕ) : Prop :=
  ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (i : ℤ) + 11 - 18 * t ^ 2

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1201 (i : ℕ) (lo : 1201 ≤ i) (hi : i ≤ 1212) : Row i := by
  interval_cases i
  · exact ⟨0, 14423, by norm_num⟩
  · exact ⟨7, 13553, by norm_num⟩
  · exact ⟨0, 14447, by norm_num⟩
  · exact ⟨2, 14387, by norm_num⟩
  · exact ⟨10, 12671, by norm_num⟩
  · exact ⟨2, 14411, by norm_num⟩
  · exact ⟨2, 14423, by norm_num⟩
  · exact ⟨1, 14489, by norm_num⟩
  · exact ⟨0, 14519, by norm_num⟩
  · exact ⟨3, 14369, by norm_num⟩
  · exact ⟨0, 14543, by norm_num⟩
  · exact ⟨1, 14537, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1213 (i : ℕ) (lo : 1213 ≤ i) (hi : i ≤ 1224) : Row i := by
  interval_cases i
  · exact ⟨1, 14549, by norm_num⟩
  · exact ⟨1, 14561, by norm_num⟩
  · exact ⟨0, 14591, by norm_num⟩
  · exact ⟨5, 14153, by norm_num⟩
  · exact ⟨2, 14543, by norm_num⟩
  · exact ⟨0, 14627, by norm_num⟩
  · exact ⟨0, 14639, by norm_num⟩
  · exact ⟨1, 14633, by norm_num⟩
  · exact ⟨2, 14591, by norm_num⟩
  · exact ⟨1, 14657, by norm_num⟩
  · exact ⟨1, 14669, by norm_num⟩
  · exact ⟨0, 14699, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1225 (i : ℕ) (lo : 1225 ≤ i) (hi : i ≤ 1236) : Row i := by
  interval_cases i
  · exact ⟨2, 14639, by norm_num⟩
  · exact ⟨0, 14723, by norm_num⟩
  · exact ⟨1, 14717, by norm_num⟩
  · exact ⟨0, 14747, by norm_num⟩
  · exact ⟨0, 14759, by norm_num⟩
  · exact ⟨0, 14771, by norm_num⟩
  · exact ⟨0, 14783, by norm_num⟩
  · exact ⟨2, 14723, by norm_num⟩
  · exact ⟨4, 14519, by norm_num⟩
  · exact ⟨2, 14747, by norm_num⟩
  · exact ⟨0, 14831, by norm_num⟩
  · exact ⟨0, 14843, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1237 (i : ℕ) (lo : 1237 ≤ i) (hi : i ≤ 1248) : Row i := by
  interval_cases i
  · exact ⟨2, 14783, by norm_num⟩
  · exact ⟨0, 14867, by norm_num⟩
  · exact ⟨0, 14879, by norm_num⟩
  · exact ⟨0, 14891, by norm_num⟩
  · exact ⟨2, 14831, by norm_num⟩
  · exact ⟨1, 14897, by norm_num⟩
  · exact ⟨4, 14639, by norm_num⟩
  · exact ⟨0, 14939, by norm_num⟩
  · exact ⟨0, 14951, by norm_num⟩
  · exact ⟨2, 14891, by norm_num⟩
  · exact ⟨1, 14957, by norm_num⟩
  · exact ⟨1, 14969, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1249 (i : ℕ) (lo : 1249 ≤ i) (hi : i ≤ 1260) : Row i := by
  interval_cases i
  · exact ⟨5, 14549, by norm_num⟩
  · exact ⟨2, 14939, by norm_num⟩
  · exact ⟨2, 14951, by norm_num⟩
  · exact ⟨1, 15017, by norm_num⟩
  · exact ⟨4, 14759, by norm_num⟩
  · exact ⟨3, 14897, by norm_num⟩
  · exact ⟨1, 15053, by norm_num⟩
  · exact ⟨0, 15083, by norm_num⟩
  · exact ⟨1, 15077, by norm_num⟩
  · exact ⟨0, 15107, by norm_num⟩
  · exact ⟨1, 15101, by norm_num⟩
  · exact ⟨0, 15131, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1261 (i : ℕ) (lo : 1261 ≤ i) (hi : i ≤ 1272) : Row i := by
  interval_cases i
  · exact ⟨13, 12101, by norm_num⟩
  · exact ⟨1, 15137, by norm_num⟩
  · exact ⟨1, 15149, by norm_num⟩
  · exact ⟨1, 15161, by norm_num⟩
  · exact ⟨1, 15173, by norm_num⟩
  · exact ⟨2, 15131, by norm_num⟩
  · exact ⟨3, 15053, by norm_num⟩
  · exact ⟨0, 15227, by norm_num⟩
  · exact ⟨3, 15077, by norm_num⟩
  · exact ⟨1, 15233, by norm_num⟩
  · exact ⟨0, 15263, by norm_num⟩
  · exact ⟨6, 14627, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1273 (i : ℕ) (lo : 1273 ≤ i) (hi : i ≤ 1284) : Row i := by
  interval_cases i
  · exact ⟨0, 15287, by norm_num⟩
  · exact ⟨0, 15299, by norm_num⟩
  · exact ⟨3, 15149, by norm_num⟩
  · exact ⟨3, 15161, by norm_num⟩
  · exact ⟨2, 15263, by norm_num⟩
  · exact ⟨1, 15329, by norm_num⟩
  · exact ⟨0, 15359, by norm_num⟩
  · exact ⟨2, 15299, by norm_num⟩
  · exact ⟨0, 15383, by norm_num⟩
  · exact ⟨1, 15377, by norm_num⟩
  · exact ⟨5, 14957, by norm_num⟩
  · exact ⟨1, 15401, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1285 (i : ℕ) (lo : 1285 ≤ i) (hi : i ≤ 1296) : Row i := by
  interval_cases i
  · exact ⟨1, 15413, by norm_num⟩
  · exact ⟨0, 15443, by norm_num⟩
  · exact ⟨2, 15383, by norm_num⟩
  · exact ⟨0, 15467, by norm_num⟩
  · exact ⟨1, 15461, by norm_num⟩
  · exact ⟨1, 15473, by norm_num⟩
  · exact ⟨5, 15053, by norm_num⟩
  · exact ⟨1, 15497, by norm_num⟩
  · exact ⟨0, 15527, by norm_num⟩
  · exact ⟨2, 15467, by norm_num⟩
  · exact ⟨0, 15551, by norm_num⟩
  · exact ⟨3, 15401, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1297 (i : ℕ) (lo : 1297 ≤ i) (hi : i ≤ 1308) : Row i := by
  interval_cases i
  · exact ⟨3, 15413, by norm_num⟩
  · exact ⟨1, 15569, by norm_num⟩
  · exact ⟨1, 15581, by norm_num⟩
  · exact ⟨5, 15161, by norm_num⟩
  · exact ⟨2, 15551, by norm_num⟩
  · exact ⟨3, 15473, by norm_num⟩
  · exact ⟨0, 15647, by norm_num⟩
  · exact ⟨1, 15641, by norm_num⟩
  · exact ⟨0, 15671, by norm_num⟩
  · exact ⟨0, 15683, by norm_num⟩
  · exact ⟨7, 14813, by norm_num⟩
  · exact ⟨9, 14249, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1309 (i : ℕ) (lo : 1309 ≤ i) (hi : i ≤ 1320) : Row i := by
  interval_cases i
  · exact ⟨2, 15647, by norm_num⟩
  · exact ⟨0, 15731, by norm_num⟩
  · exact ⟨2, 15671, by norm_num⟩
  · exact ⟨1, 15737, by norm_num⟩
  · exact ⟨0, 15767, by norm_num⟩
  · exact ⟨1, 15761, by norm_num⟩
  · exact ⟨0, 15791, by norm_num⟩
  · exact ⟨0, 15803, by norm_num⟩
  · exact ⟨1, 15797, by norm_num⟩
  · exact ⟨1, 15809, by norm_num⟩
  · exact ⟨2, 15767, by norm_num⟩
  · exact ⟨5, 15401, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1321 (i : ℕ) (lo : 1321 ≤ i) (hi : i ≤ 1332) : Row i := by
  interval_cases i
  · exact ⟨2, 15791, by norm_num⟩
  · exact ⟨2, 15803, by norm_num⟩
  · exact ⟨0, 15887, by norm_num⟩
  · exact ⟨1, 15881, by norm_num⟩
  · exact ⟨3, 15749, by norm_num⟩
  · exact ⟨0, 15923, by norm_num⟩
  · exact ⟨3, 15773, by norm_num⟩
  · exact ⟨5, 15497, by norm_num⟩
  · exact ⟨0, 15959, by norm_num⟩
  · exact ⟨0, 15971, by norm_num⟩
  · exact ⟨7, 15101, by norm_num⟩
  · exact ⟨2, 15923, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1333 (i : ℕ) (lo : 1333 ≤ i) (hi : i ≤ 1344) : Row i := by
  interval_cases i
  · exact ⟨0, 16007, by norm_num⟩
  · exact ⟨1, 16001, by norm_num⟩
  · exact ⟨2, 15959, by norm_num⟩
  · exact ⟨2, 15971, by norm_num⟩
  · exact ⟨4, 15767, by norm_num⟩
  · exact ⟨0, 16067, by norm_num⟩
  · exact ⟨1, 16061, by norm_num⟩
  · exact ⟨0, 16091, by norm_num⟩
  · exact ⟨0, 16103, by norm_num⟩
  · exact ⟨1, 16097, by norm_num⟩
  · exact ⟨0, 16127, by norm_num⟩
  · exact ⟨0, 16139, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1345 (i : ℕ) (lo : 1345 ≤ i) (hi : i ≤ 1356) : Row i := by
  interval_cases i
  · exact ⟨7, 15269, by norm_num⟩
  · exact ⟨2, 16091, by norm_num⟩
  · exact ⟨2, 16103, by norm_num⟩
  · exact ⟨0, 16187, by norm_num⟩
  · exact ⟨2, 16127, by norm_num⟩
  · exact ⟨1, 16193, by norm_num⟩
  · exact ⟨0, 16223, by norm_num⟩
  · exact ⟨1, 16217, by norm_num⟩
  · exact ⟨1, 16229, by norm_num⟩
  · exact ⟨2, 16187, by norm_num⟩
  · exact ⟨1, 16253, by norm_num⟩
  · exact ⟨7, 15401, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1357 (i : ℕ) (lo : 1357 ≤ i) (hi : i ≤ 1368) : Row i := by
  interval_cases i
  · exact ⟨2, 16223, by norm_num⟩
  · exact ⟨16, 11699, by norm_num⟩
  · exact ⟨0, 16319, by norm_num⟩
  · exact ⟨5, 15881, by norm_num⟩
  · exact ⟨7, 15461, by norm_num⟩
  · exact ⟨3, 16193, by norm_num⟩
  · exact ⟨1, 16349, by norm_num⟩
  · exact ⟨1, 16361, by norm_num⟩
  · exact ⟨2, 16319, by norm_num⟩
  · exact ⟨20, 9203, by norm_num⟩
  · exact ⟨3, 16253, by norm_num⟩
  · exact ⟨0, 16427, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1369 (i : ℕ) (lo : 1369 ≤ i) (hi : i ≤ 1380) : Row i := by
  interval_cases i
  · exact ⟨1, 16421, by norm_num⟩
  · exact ⟨0, 16451, by norm_num⟩
  · exact ⟨3, 16301, by norm_num⟩
  · exact ⟨4, 16187, by norm_num⟩
  · exact ⟨0, 16487, by norm_num⟩
  · exact ⟨1, 16481, by norm_num⟩
  · exact ⟨1, 16493, by norm_num⟩
  · exact ⟨2, 16451, by norm_num⟩
  · exact ⟨6, 15887, by norm_num⟩
  · exact ⟨0, 16547, by norm_num⟩
  · exact ⟨2, 16487, by norm_num⟩
  · exact ⟨1, 16553, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1381 (i : ℕ) (lo : 1381 ≤ i) (hi : i ≤ 1392) : Row i := by
  interval_cases i
  · exact ⟨3, 16421, by norm_num⟩
  · exact ⟨3, 16433, by norm_num⟩
  · exact ⟨0, 16607, by norm_num⟩
  · exact ⟨0, 16619, by norm_num⟩
  · exact ⟨0, 16631, by norm_num⟩
  · exact ⟨3, 16481, by norm_num⟩
  · exact ⟨3, 16493, by norm_num⟩
  · exact ⟨1, 16649, by norm_num⟩
  · exact ⟨1, 16661, by norm_num⟩
  · exact ⟨0, 16691, by norm_num⟩
  · exact ⟨0, 16703, by norm_num⟩
  · exact ⟨3, 16553, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1393 (i : ℕ) (lo : 1393 ≤ i) (hi : i ≤ 1404) : Row i := by
  interval_cases i
  · exact ⟨9, 15269, by norm_num⟩
  · exact ⟨4, 16451, by norm_num⟩
  · exact ⟨5, 16301, by norm_num⟩
  · exact ⟨0, 16763, by norm_num⟩
  · exact ⟨2, 16703, by norm_num⟩
  · exact ⟨0, 16787, by norm_num⟩
  · exact ⟨5, 16349, by norm_num⟩
  · exact ⟨0, 16811, by norm_num⟩
  · exact ⟨0, 16823, by norm_num⟩
  · exact ⟨2, 16763, by norm_num⟩
  · exact ⟨1, 16829, by norm_num⟩
  · exact ⟨2, 16787, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1405 (i : ℕ) (lo : 1405 ≤ i) (hi : i ≤ 1416) : Row i := by
  interval_cases i
  · exact ⟨0, 16871, by norm_num⟩
  · exact ⟨0, 16883, by norm_num⟩
  · exact ⟨2, 16823, by norm_num⟩
  · exact ⟨1, 16889, by norm_num⟩
  · exact ⟨1, 16901, by norm_num⟩
  · exact ⟨0, 16931, by norm_num⟩
  · exact ⟨0, 16943, by norm_num⟩
  · exact ⟨1, 16937, by norm_num⟩
  · exact ⟨6, 16319, by norm_num⟩
  · exact ⟨0, 16979, by norm_num⟩
  · exact ⟨3, 16829, by norm_num⟩
  · exact ⟨2, 16931, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1417 (i : ℕ) (lo : 1417 ≤ i) (hi : i ≤ 1428) : Row i := by
  interval_cases i
  · exact ⟨2, 16943, by norm_num⟩
  · exact ⟨0, 17027, by norm_num⟩
  · exact ⟨1, 17021, by norm_num⟩
  · exact ⟨1, 17033, by norm_num⟩
  · exact ⟨3, 16901, by norm_num⟩
  · exact ⟨4, 16787, by norm_num⟩
  · exact ⟨9, 15629, by norm_num⟩
  · exact ⟨0, 17099, by norm_num⟩
  · exact ⟨1, 17093, by norm_num⟩
  · exact ⟨0, 17123, by norm_num⟩
  · exact ⟨1, 17117, by norm_num⟩
  · exact ⟨11, 14969, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1429 (i : ℕ) (lo : 1429 ≤ i) (hi : i ≤ 1440) : Row i := by
  interval_cases i
  · exact ⟨0, 17159, by norm_num⟩
  · exact ⟨2, 17099, by norm_num⟩
  · exact ⟨0, 17183, by norm_num⟩
  · exact ⟨2, 17123, by norm_num⟩
  · exact ⟨0, 17207, by norm_num⟩
  · exact ⟨4, 16931, by norm_num⟩
  · exact ⟨0, 17231, by norm_num⟩
  · exact ⟨7, 16361, by norm_num⟩
  · exact ⟨2, 17183, by norm_num⟩
  · exact ⟨4, 16979, by norm_num⟩
  · exact ⟨2, 17207, by norm_num⟩
  · exact ⟨0, 17291, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1441 (i : ℕ) (lo : 1441 ≤ i) (hi : i ≤ 1452) : Row i := by
  interval_cases i
  · exact ⟨2, 17231, by norm_num⟩
  · exact ⟨4, 17027, by norm_num⟩
  · exact ⟨0, 17327, by norm_num⟩
  · exact ⟨1, 17321, by norm_num⟩
  · exact ⟨0, 17351, by norm_num⟩
  · exact ⟨2, 17291, by norm_num⟩
  · exact ⟨7, 16493, by norm_num⟩
  · exact ⟨0, 17387, by norm_num⟩
  · exact ⟨2, 17327, by norm_num⟩
  · exact ⟨1, 17393, by norm_num⟩
  · exact ⟨2, 17351, by norm_num⟩
  · exact ⟨1, 17417, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1453 (i : ℕ) (lo : 1453 ≤ i) (hi : i ≤ 1464) : Row i := by
  interval_cases i
  · exact ⟨4, 17159, by norm_num⟩
  · exact ⟨2, 17387, by norm_num⟩
  · exact ⟨0, 17471, by norm_num⟩
  · exact ⟨0, 17483, by norm_num⟩
  · exact ⟨1, 17477, by norm_num⟩
  · exact ⟨1, 17489, by norm_num⟩
  · exact ⟨0, 17519, by norm_num⟩
  · exact ⟨6, 16883, by norm_num⟩
  · exact ⟨2, 17471, by norm_num⟩
  · exact ⟨2, 17483, by norm_num⟩
  · exact ⟨5, 17117, by norm_num⟩
  · exact ⟨0, 17579, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1465 (i : ℕ) (lo : 1465 ≤ i) (hi : i ≤ 1476) : Row i := by
  interval_cases i
  · exact ⟨1, 17573, by norm_num⟩
  · exact ⟨8, 16451, by norm_num⟩
  · exact ⟨1, 17597, by norm_num⟩
  · exact ⟨0, 17627, by norm_num⟩
  · exact ⟨3, 17477, by norm_num⟩
  · exact ⟨2, 17579, by norm_num⟩
  · exact ⟨13, 14621, by norm_num⟩
  · exact ⟨1, 17657, by norm_num⟩
  · exact ⟨1, 17669, by norm_num⟩
  · exact ⟨1, 17681, by norm_num⟩
  · exact ⟨7, 16829, by norm_num⟩
  · exact ⟨10, 15923, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1477 (i : ℕ) (lo : 1477 ≤ i) (hi : i ≤ 1488) : Row i := by
  interval_cases i
  · exact ⟨3, 17573, by norm_num⟩
  · exact ⟨0, 17747, by norm_num⟩
  · exact ⟨3, 17597, by norm_num⟩
  · exact ⟨3, 17609, by norm_num⟩
  · exact ⟨0, 17783, by norm_num⟩
  · exact ⟨13, 14753, by norm_num⟩
  · exact ⟨0, 17807, by norm_num⟩
  · exact ⟨2, 17747, by norm_num⟩
  · exact ⟨3, 17669, by norm_num⟩
  · exact ⟨3, 17681, by norm_num⟩
  · exact ⟨1, 17837, by norm_num⟩
  · exact ⟨4, 17579, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1489 (i : ℕ) (lo : 1489 ≤ i) (hi : i ≤ 1500) : Row i := by
  interval_cases i
  · exact ⟨2, 17807, by norm_num⟩
  · exact ⟨0, 17891, by norm_num⟩
  · exact ⟨0, 17903, by norm_num⟩
  · exact ⟨4, 17627, by norm_num⟩
  · exact ⟨1, 17909, by norm_num⟩
  · exact ⟨0, 17939, by norm_num⟩
  · exact ⟨3, 17789, by norm_num⟩
  · exact ⟨2, 17891, by norm_num⟩
  · exact ⟨1, 17957, by norm_num⟩
  · exact ⟨0, 17987, by norm_num⟩
  · exact ⟨1, 17981, by norm_num⟩
  · exact ⟨2, 17939, by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 1201 ≤ i) (hi : i ≤ 1500) : Row i := by
  by_cases hb1201 : i ≤ 1212
  · exact cases1201 i (by omega) hb1201
  by_cases hb1213 : i ≤ 1224
  · exact cases1213 i (by omega) hb1213
  by_cases hb1225 : i ≤ 1236
  · exact cases1225 i (by omega) hb1225
  by_cases hb1237 : i ≤ 1248
  · exact cases1237 i (by omega) hb1237
  by_cases hb1249 : i ≤ 1260
  · exact cases1249 i (by omega) hb1249
  by_cases hb1261 : i ≤ 1272
  · exact cases1261 i (by omega) hb1261
  by_cases hb1273 : i ≤ 1284
  · exact cases1273 i (by omega) hb1273
  by_cases hb1285 : i ≤ 1296
  · exact cases1285 i (by omega) hb1285
  by_cases hb1297 : i ≤ 1308
  · exact cases1297 i (by omega) hb1297
  by_cases hb1309 : i ≤ 1320
  · exact cases1309 i (by omega) hb1309
  by_cases hb1321 : i ≤ 1332
  · exact cases1321 i (by omega) hb1321
  by_cases hb1333 : i ≤ 1344
  · exact cases1333 i (by omega) hb1333
  by_cases hb1345 : i ≤ 1356
  · exact cases1345 i (by omega) hb1345
  by_cases hb1357 : i ≤ 1368
  · exact cases1357 i (by omega) hb1357
  by_cases hb1369 : i ≤ 1380
  · exact cases1369 i (by omega) hb1369
  by_cases hb1381 : i ≤ 1392
  · exact cases1381 i (by omega) hb1381
  by_cases hb1393 : i ≤ 1404
  · exact cases1393 i (by omega) hb1393
  by_cases hb1405 : i ≤ 1416
  · exact cases1405 i (by omega) hb1405
  by_cases hb1417 : i ≤ 1428
  · exact cases1417 i (by omega) hb1417
  by_cases hb1429 : i ≤ 1440
  · exact cases1429 i (by omega) hb1429
  by_cases hb1441 : i ≤ 1452
  · exact cases1441 i (by omega) hb1441
  by_cases hb1453 : i ≤ 1464
  · exact cases1453 i (by omega) hb1453
  by_cases hb1465 : i ≤ 1476
  · exact cases1465 i (by omega) hb1465
  by_cases hb1477 : i ≤ 1488
  · exact cases1477 i (by omega) hb1477
  exact cases1489 i (by omega) hi

theorem OMA.solution : OMA.R_mse_2751545_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro n hl hh _
  exact allCases n (by omega) hh
