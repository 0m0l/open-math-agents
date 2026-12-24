import OMAReductions.R_mse_2751545_R1_H2_R1_H1_R1_H2_R1

-- The search supplies witnesses without the nonsquare premise.
private abbrev Row (i : ℕ) : Prop :=
  ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (i : ℤ) + 3 - 2 * (3 * t + 1) ^ 2

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1201 (i : ℕ) (lo : 1201 ≤ i) (hi : i ≤ 1212) : Row i := by
  interval_cases i
  · exact ⟨-1, 14407, by norm_num⟩
  · exact ⟨-1, 14419, by norm_num⟩
  · exact ⟨0, 14437, by norm_num⟩
  · exact ⟨0, 14449, by norm_num⟩
  · exact ⟨0, 14461, by norm_num⟩
  · exact ⟨-3, 14347, by norm_num⟩
  · exact ⟨-1, 14479, by norm_num⟩
  · exact ⟨2, 14401, by norm_num⟩
  · exact ⟨1, 14479, by norm_num⟩
  · exact ⟨3, 14323, by norm_num⟩
  · exact ⟨0, 14533, by norm_num⟩
  · exact ⟨2, 14449, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1213 (i : ℕ) (lo : 1213 ≤ i) (hi : i ≤ 1224) : Row i := by
  interval_cases i
  · exact ⟨0, 14557, by norm_num⟩
  · exact ⟨-1, 14563, by norm_num⟩
  · exact ⟨1, 14551, by norm_num⟩
  · exact ⟨0, 14593, by norm_num⟩
  · exact ⟨-2, 14557, by norm_num⟩
  · exact ⟨3, 14419, by norm_num⟩
  · exact ⟨0, 14629, by norm_num⟩
  · exact ⟨-2, 14593, by norm_num⟩
  · exact ⟨0, 14653, by norm_num⟩
  · exact ⟨8, 13417, by norm_num⟩
  · exact ⟨-2, 14629, by norm_num⟩
  · exact ⟨-1, 14683, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1225 (i : ℕ) (lo : 1225 ≤ i) (hi : i ≤ 1236) : Row i := by
  interval_cases i
  · exact ⟨-2, 14653, by norm_num⟩
  · exact ⟨0, 14713, by norm_num⟩
  · exact ⟨2, 14629, by norm_num⟩
  · exact ⟨0, 14737, by norm_num⟩
  · exact ⟨2, 14653, by norm_num⟩
  · exact ⟨1, 14731, by norm_num⟩
  · exact ⟨-1, 14767, by norm_num⟩
  · exact ⟨-1, 14779, by norm_num⟩
  · exact ⟨0, 14797, by norm_num⟩
  · exact ⟨1, 14779, by norm_num⟩
  · exact ⟨0, 14821, by norm_num⟩
  · exact ⟨-1, 14827, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1237 (i : ℕ) (lo : 1237 ≤ i) (hi : i ≤ 1248) : Row i := by
  interval_cases i
  · exact ⟨-2, 14797, by norm_num⟩
  · exact ⟨1, 14827, by norm_num⟩
  · exact ⟨0, 14869, by norm_num⟩
  · exact ⟨1, 14851, by norm_num⟩
  · exact ⟨-1, 14887, by norm_num⟩
  · exact ⟨-3, 14779, by norm_num⟩
  · exact ⟨1, 14887, by norm_num⟩
  · exact ⟨0, 14929, by norm_num⟩
  · exact ⟨5, 14431, by norm_num⟩
  · exact ⟨1, 14923, by norm_num⟩
  · exact ⟨2, 14869, by norm_num⟩
  · exact ⟨1, 14947, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1249 (i : ℕ) (lo : 1249 ≤ i) (hi : i ≤ 1260) : Row i := by
  interval_cases i
  · exact ⟨-1, 14983, by norm_num⟩
  · exact ⟨6, 14281, by norm_num⟩
  · exact ⟨0, 15013, by norm_num⟩
  · exact ⟨2, 14929, by norm_num⟩
  · exact ⟨-1, 15031, by norm_num⟩
  · exact ⟨3, 14851, by norm_num⟩
  · exact ⟨0, 15061, by norm_num⟩
  · exact ⟨0, 15073, by norm_num⟩
  · exact ⟨3, 14887, by norm_num⟩
  · exact ⟨-1, 15091, by norm_num⟩
  · exact ⟨2, 15013, by norm_num⟩
  · exact ⟨0, 15121, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1261 (i : ℕ) (lo : 1261 ≤ i) (hi : i ≤ 1272) : Row i := by
  interval_cases i
  · exact ⟨4, 14797, by norm_num⟩
  · exact ⟨-1, 15139, by norm_num⟩
  · exact ⟨2, 15061, by norm_num⟩
  · exact ⟨1, 15139, by norm_num⟩
  · exact ⟨3, 14983, by norm_num⟩
  · exact ⟨0, 15193, by norm_num⟩
  · exact ⟨-1, 15199, by norm_num⟩
  · exact ⟨0, 15217, by norm_num⟩
  · exact ⟨1, 15199, by norm_num⟩
  · exact ⟨0, 15241, by norm_num⟩
  · exact ⟨-4, 15013, by norm_num⟩
  · exact ⟨-1, 15259, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1273 (i : ℕ) (lo : 1273 ≤ i) (hi : i ≤ 1284) : Row i := by
  interval_cases i
  · exact ⟨0, 15277, by norm_num⟩
  · exact ⟨0, 15289, by norm_num⟩
  · exact ⟨1, 15271, by norm_num⟩
  · exact ⟨0, 15313, by norm_num⟩
  · exact ⟨-1, 15319, by norm_num⟩
  · exact ⟨1, 15307, by norm_num⟩
  · exact ⟨0, 15349, by norm_num⟩
  · exact ⟨0, 15361, by norm_num⟩
  · exact ⟨0, 15373, by norm_num⟩
  · exact ⟨2, 15289, by norm_num⟩
  · exact ⟨-1, 15391, by norm_num⟩
  · exact ⟨2, 15313, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1285 (i : ℕ) (lo : 1285 ≤ i) (hi : i ≤ 1296) : Row i := by
  interval_cases i
  · exact ⟨1, 15391, by norm_num⟩
  · exact ⟨-1, 15427, by norm_num⟩
  · exact ⟨-1, 15439, by norm_num⟩
  · exact ⟨1, 15427, by norm_num⟩
  · exact ⟨1, 15439, by norm_num⟩
  · exact ⟨1, 15451, by norm_num⟩
  · exact ⟨0, 15493, by norm_num⟩
  · exact ⟨3, 15307, by norm_num⟩
  · exact ⟨-1, 15511, by norm_num⟩
  · exact ⟨3, 15331, by norm_num⟩
  · exact ⟨0, 15541, by norm_num⟩
  · exact ⟨-3, 15427, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1297 (i : ℕ) (lo : 1297 ≤ i) (hi : i ≤ 1308) : Row i := by
  interval_cases i
  · exact ⟨-1, 15559, by norm_num⟩
  · exact ⟨-3, 15451, by norm_num⟩
  · exact ⟨1, 15559, by norm_num⟩
  · exact ⟨0, 15601, by norm_num⟩
  · exact ⟨1, 15583, by norm_num⟩
  · exact ⟨-1, 15619, by norm_num⟩
  · exact ⟨1, 15607, by norm_num⟩
  · exact ⟨0, 15649, by norm_num⟩
  · exact ⟨0, 15661, by norm_num⟩
  · exact ⟨1, 15643, by norm_num⟩
  · exact ⟨-1, 15679, by norm_num⟩
  · exact ⟨1, 15667, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1309 (i : ℕ) (lo : 1309 ≤ i) (hi : i ≤ 1320) : Row i := by
  interval_cases i
  · exact ⟨1, 15679, by norm_num⟩
  · exact ⟨-5, 15331, by norm_num⟩
  · exact ⟨0, 15733, by norm_num⟩
  · exact ⟨-1, 15739, by norm_num⟩
  · exact ⟨1, 15727, by norm_num⟩
  · exact ⟨1, 15739, by norm_num⟩
  · exact ⟨-2, 15733, by norm_num⟩
  · exact ⟨-1, 15787, by norm_num⟩
  · exact ⟨3, 15607, by norm_num⟩
  · exact ⟨0, 15817, by norm_num⟩
  · exact ⟨-1, 15823, by norm_num⟩
  · exact ⟨3, 15643, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1321 (i : ℕ) (lo : 1321 ≤ i) (hi : i ≤ 1332) : Row i := by
  interval_cases i
  · exact ⟨1, 15823, by norm_num⟩
  · exact ⟨-1, 15859, by norm_num⟩
  · exact ⟨0, 15877, by norm_num⟩
  · exact ⟨0, 15889, by norm_num⟩
  · exact ⟨0, 15901, by norm_num⟩
  · exact ⟨0, 15913, by norm_num⟩
  · exact ⟨-1, 15919, by norm_num⟩
  · exact ⟨0, 15937, by norm_num⟩
  · exact ⟨1, 15919, by norm_num⟩
  · exact ⟨-2, 15913, by norm_num⟩
  · exact ⟨0, 15973, by norm_num⟩
  · exact ⟨2, 15889, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1333 (i : ℕ) (lo : 1333 ≤ i) (hi : i ≤ 1344) : Row i := by
  interval_cases i
  · exact ⟨-1, 15991, by norm_num⟩
  · exact ⟨2, 15913, by norm_num⟩
  · exact ⟨1, 15991, by norm_num⟩
  · exact ⟨0, 16033, by norm_num⟩
  · exact ⟨-3, 15919, by norm_num⟩
  · exact ⟨0, 16057, by norm_num⟩
  · exact ⟨0, 16069, by norm_num⟩
  · exact ⟨-2, 16033, by norm_num⟩
  · exact ⟨1, 16063, by norm_num⟩
  · exact ⟨-2, 16057, by norm_num⟩
  · exact ⟨1, 16087, by norm_num⟩
  · exact ⟨2, 16033, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1345 (i : ℕ) (lo : 1345 ≤ i) (hi : i ≤ 1356) : Row i := by
  interval_cases i
  · exact ⟨0, 16141, by norm_num⟩
  · exact ⟨2, 16057, by norm_num⟩
  · exact ⟨2, 16069, by norm_num⟩
  · exact ⟨-4, 15937, by norm_num⟩
  · exact ⟨0, 16189, by norm_num⟩
  · exact ⟨-9, 14851, by norm_num⟩
  · exact ⟨1, 16183, by norm_num⟩
  · exact ⟨4, 15889, by norm_num⟩
  · exact ⟨-1, 16231, by norm_num⟩
  · exact ⟨0, 16249, by norm_num⟩
  · exact ⟨1, 16231, by norm_num⟩
  · exact ⟨0, 16273, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1357 (i : ℕ) (lo : 1357 ≤ i) (hi : i ≤ 1368) : Row i := by
  interval_cases i
  · exact ⟨2, 16189, by norm_num⟩
  · exact ⟨1, 16267, by norm_num⟩
  · exact ⟨3, 16111, by norm_num⟩
  · exact ⟨-2, 16273, by norm_num⟩
  · exact ⟨0, 16333, by norm_num⟩
  · exact ⟨-1, 16339, by norm_num⟩
  · exact ⟨-3, 16231, by norm_num⟩
  · exact ⟨0, 16369, by norm_num⟩
  · exact ⟨0, 16381, by norm_num⟩
  · exact ⟨1, 16363, by norm_num⟩
  · exact ⟨4, 16069, by norm_num⟩
  · exact ⟨0, 16417, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1369 (i : ℕ) (lo : 1369 ≤ i) (hi : i ≤ 1380) : Row i := by
  interval_cases i
  · exact ⟨2, 16333, by norm_num⟩
  · exact ⟨1, 16411, by norm_num⟩
  · exact ⟨0, 16453, by norm_num⟩
  · exact ⟨2, 16369, by norm_num⟩
  · exact ⟨0, 16477, by norm_num⟩
  · exact ⟨-3, 16363, by norm_num⟩
  · exact ⟨-2, 16453, by norm_num⟩
  · exact ⟨2, 16417, by norm_num⟩
  · exact ⟨-1, 16519, by norm_num⟩
  · exact ⟨3, 16339, by norm_num⟩
  · exact ⟨1, 16519, by norm_num⟩
  · exact ⟨0, 16561, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1381 (i : ℕ) (lo : 1381 ≤ i) (hi : i ≤ 1392) : Row i := by
  interval_cases i
  · exact ⟨0, 16573, by norm_num⟩
  · exact ⟨4, 16249, by norm_num⟩
  · exact ⟨1, 16567, by norm_num⟩
  · exact ⟨-1, 16603, by norm_num⟩
  · exact ⟨-2, 16573, by norm_num⟩
  · exact ⟨0, 16633, by norm_num⟩
  · exact ⟨3, 16447, by norm_num⟩
  · exact ⟨0, 16657, by norm_num⟩
  · exact ⟨2, 16573, by norm_num⟩
  · exact ⟨1, 16651, by norm_num⟩
  · exact ⟨0, 16693, by norm_num⟩
  · exact ⟨-1, 16699, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1393 (i : ℕ) (lo : 1393 ≤ i) (hi : i ≤ 1404) : Row i := by
  interval_cases i
  · exact ⟨3, 16519, by norm_num⟩
  · exact ⟨0, 16729, by norm_num⟩
  · exact ⟨0, 16741, by norm_num⟩
  · exact ⟨-1, 16747, by norm_num⟩
  · exact ⟨-1, 16759, by norm_num⟩
  · exact ⟨1, 16747, by norm_num⟩
  · exact ⟨1, 16759, by norm_num⟩
  · exact ⟨3, 16603, by norm_num⟩
  · exact ⟨4, 16477, by norm_num⟩
  · exact ⟨2, 16729, by norm_num⟩
  · exact ⟨-1, 16831, by norm_num⟩
  · exact ⟨-1, 16843, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1405 (i : ℕ) (lo : 1405 ≤ i) (hi : i ≤ 1416) : Row i := by
  interval_cases i
  · exact ⟨1, 16831, by norm_num⟩
  · exact ⟨1, 16843, by norm_num⟩
  · exact ⟨-1, 16879, by norm_num⟩
  · exact ⟨3, 16699, by norm_num⟩
  · exact ⟨1, 16879, by norm_num⟩
  · exact ⟨0, 16921, by norm_num⟩
  · exact ⟨1, 16903, by norm_num⟩
  · exact ⟨3, 16747, by norm_num⟩
  · exact ⟨1, 16927, by norm_num⟩
  · exact ⟨-1, 16963, by norm_num⟩
  · exact ⟨0, 16981, by norm_num⟩
  · exact ⟨0, 16993, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1417 (i : ℕ) (lo : 1417 ≤ i) (hi : i ≤ 1428) : Row i := by
  interval_cases i
  · exact ⟨-3, 16879, by norm_num⟩
  · exact ⟨1, 16987, by norm_num⟩
  · exact ⟨0, 17029, by norm_num⟩
  · exact ⟨0, 17041, by norm_num⟩
  · exact ⟨0, 17053, by norm_num⟩
  · exact ⟨4, 16729, by norm_num⟩
  · exact ⟨0, 17077, by norm_num⟩
  · exact ⟨2, 16993, by norm_num⟩
  · exact ⟨-2, 17053, by norm_num⟩
  · exact ⟨-1, 17107, by norm_num⟩
  · exact ⟨2, 17029, by norm_num⟩
  · exact ⟨0, 17137, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1429 (i : ℕ) (lo : 1429 ≤ i) (hi : i ≤ 1440) : Row i := by
  interval_cases i
  · exact ⟨2, 17053, by norm_num⟩
  · exact ⟨3, 16963, by norm_num⟩
  · exact ⟨-1, 17167, by norm_num⟩
  · exact ⟨-2, 17137, by norm_num⟩
  · exact ⟨1, 17167, by norm_num⟩
  · exact ⟨0, 17209, by norm_num⟩
  · exact ⟨1, 17191, by norm_num⟩
  · exact ⟨1, 17203, by norm_num⟩
  · exact ⟨-1, 17239, by norm_num⟩
  · exact ⟨0, 17257, by norm_num⟩
  · exact ⟨1, 17239, by norm_num⟩
  · exact ⟨-4, 17041, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1441 (i : ℕ) (lo : 1441 ≤ i) (hi : i ≤ 1452) : Row i := by
  interval_cases i
  · exact ⟨0, 17293, by norm_num⟩
  · exact ⟨-1, 17299, by norm_num⟩
  · exact ⟨0, 17317, by norm_num⟩
  · exact ⟨1, 17299, by norm_num⟩
  · exact ⟨0, 17341, by norm_num⟩
  · exact ⟨2, 17257, by norm_num⟩
  · exact ⟨-1, 17359, by norm_num⟩
  · exact ⟨0, 17377, by norm_num⟩
  · exact ⟨0, 17389, by norm_num⟩
  · exact ⟨0, 17401, by norm_num⟩
  · exact ⟨1, 17383, by norm_num⟩
  · exact ⟨-1, 17419, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1453 (i : ℕ) (lo : 1453 ≤ i) (hi : i ≤ 1464) : Row i := by
  interval_cases i
  · exact ⟨-1, 17431, by norm_num⟩
  · exact ⟨0, 17449, by norm_num⟩
  · exact ⟨1, 17431, by norm_num⟩
  · exact ⟨1, 17443, by norm_num⟩
  · exact ⟨2, 17389, by norm_num⟩
  · exact ⟨0, 17497, by norm_num⟩
  · exact ⟨0, 17509, by norm_num⟩
  · exact ⟨1, 17491, by norm_num⟩
  · exact ⟨-4, 17293, by norm_num⟩
  · exact ⟨-1, 17539, by norm_num⟩
  · exact ⟨-1, 17551, by norm_num⟩
  · exact ⟨0, 17569, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1465 (i : ℕ) (lo : 1465 ≤ i) (hi : i ≤ 1476) : Row i := by
  interval_cases i
  · exact ⟨0, 17581, by norm_num⟩
  · exact ⟨2, 17497, by norm_num⟩
  · exact ⟨-1, 17599, by norm_num⟩
  · exact ⟨-2, 17569, by norm_num⟩
  · exact ⟨1, 17599, by norm_num⟩
  · exact ⟨3, 17443, by norm_num⟩
  · exact ⟨1, 17623, by norm_num⟩
  · exact ⟨-1, 17659, by norm_num⟩
  · exact ⟨2, 17581, by norm_num⟩
  · exact ⟨1, 17659, by norm_num⟩
  · exact ⟨5, 17191, by norm_num⟩
  · exact ⟨0, 17713, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1477 (i : ℕ) (lo : 1477 ≤ i) (hi : i ≤ 1488) : Row i := by
  interval_cases i
  · exact ⟨-3, 17599, by norm_num⟩
  · exact ⟨0, 17737, by norm_num⟩
  · exact ⟨0, 17749, by norm_num⟩
  · exact ⟨0, 17761, by norm_num⟩
  · exact ⟨-5, 17383, by norm_num⟩
  · exact ⟨-2, 17737, by norm_num⟩
  · exact ⟨-1, 17791, by norm_num⟩
  · exact ⟨2, 17713, by norm_num⟩
  · exact ⟨1, 17791, by norm_num⟩
  · exact ⟨-1, 17827, by norm_num⟩
  · exact ⟨-1, 17839, by norm_num⟩
  · exact ⟨1, 17827, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1489 (i : ℕ) (lo : 1489 ≤ i) (hi : i ≤ 1500) : Row i := by
  interval_cases i
  · exact ⟨1, 17839, by norm_num⟩
  · exact ⟨0, 17881, by norm_num⟩
  · exact ⟨1, 17863, by norm_num⟩
  · exact ⟨3, 17707, by norm_num⟩
  · exact ⟨-1, 17911, by norm_num⟩
  · exact ⟨0, 17929, by norm_num⟩
  · exact ⟨1, 17911, by norm_num⟩
  · exact ⟨1, 17923, by norm_num⟩
  · exact ⟨-1, 17959, by norm_num⟩
  · exact ⟨0, 17977, by norm_num⟩
  · exact ⟨0, 17989, by norm_num⟩
  · exact ⟨1, 17971, by norm_num⟩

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

theorem OMA.solution : OMA.R_mse_2751545_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro n hl hh _
  exact allCases n (by omega) hh
