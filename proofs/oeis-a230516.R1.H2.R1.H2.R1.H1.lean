import OMAReductions.R_oeis_a230516_R1_H2_R1_H2_R1

-- Choose the three twin-pair indices in nondecreasing order.
open OMA.S_oeis_a230516
private abbrev Row (i : ℕ) : Prop :=
  ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a+b+c=i ∧ OMA.S_oeis_a230516.IsTwinPair a ∧ OMA.S_oeis_a230516.IsTwinPair b ∧ OMA.S_oeis_a230516.IsTwinPair c

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1201 (i : ℕ) (lo : 1201 ≤ i) (hi : i ≤ 1210) : Row i := by
  interval_cases i
  · exact ⟨2, 6, 1193, by norm_num [IsTwinPair]⟩
  · exact ⟨3, 6, 1193, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 8, 1193, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 2, 1200, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 3, 1200, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 188, 1016, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 5, 1200, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 6, 1200, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 206, 1001, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 8, 1200, by norm_num [IsTwinPair]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1211 (i : ℕ) (lo : 1211 ≤ i) (hi : i ≤ 1220) : Row i := by
  interval_cases i
  · exact ⟨3, 8, 1200, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 209, 1001, by norm_num [IsTwinPair]⟩
  · exact ⟨3, 209, 1001, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 231, 981, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 20, 1193, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 21, 1193, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 15, 1200, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 215, 1001, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 24, 1193, by norm_num [IsTwinPair]⟩
  · exact ⟨3, 24, 1193, by norm_num [IsTwinPair]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1221 (i : ℕ) (lo : 1221 ≤ i) (hi : i ≤ 1230) : Row i := by
  interval_cases i
  · exact ⟨2, 89, 1130, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 20, 1200, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 21, 1200, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 206, 1016, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 495, 728, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 24, 1200, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 209, 1016, by norm_num [IsTwinPair]⟩
  · exact ⟨3, 209, 1016, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 246, 981, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 500, 728, by norm_num [IsTwinPair]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1231 (i : ℕ) (lo : 1231 ≤ i) (hi : i ≤ 1240) : Row i := by
  interval_cases i
  · exact ⟨2, 131, 1098, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 405, 825, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 38, 1193, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 231, 1001, by norm_num [IsTwinPair]⟩
  · exact ⟨3, 231, 1001, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 41, 1193, by norm_num [IsTwinPair]⟩
  · exact ⟨3, 41, 1193, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 138, 1098, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 236, 1001, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 38, 1200, by norm_num [IsTwinPair]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1241 (i : ℕ) (lo : 1241 ≤ i) (hi : i ≤ 1250) : Row i := by
  interval_cases i
  · exact ⟨2, 141, 1098, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 290, 950, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 41, 1200, by norm_num [IsTwinPair]⟩
  · exact ⟨3, 41, 1200, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 50, 1193, by norm_num [IsTwinPair]⟩
  · exact ⟨3, 50, 1193, by norm_num [IsTwinPair]⟩
  · exact ⟨6, 41, 1200, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 518, 728, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 54, 1193, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 624, 624, by norm_num [IsTwinPair]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1251 (i : ℕ) (lo : 1251 ≤ i) (hi : i ≤ 1260) : Row i := by
  interval_cases i
  · exact ⟨3, 624, 624, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 50, 1200, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 153, 1098, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 59, 1193, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 155, 1098, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 54, 1200, by norm_num [IsTwinPair]⟩
  · exact ⟨3, 54, 1200, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 495, 761, by norm_num [IsTwinPair]⟩
  · exact ⟨3, 495, 761, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 530, 728, by norm_num [IsTwinPair]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1261 (i : ℕ) (lo : 1261 ≤ i) (hi : i ≤ 1270) : Row i := by
  interval_cases i
  · exact ⟨2, 59, 1200, by norm_num [IsTwinPair]⟩
  · exact ⟨3, 59, 1200, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 131, 1130, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 2, 1260, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 3, 1260, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 290, 974, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 5, 1260, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 6, 1260, by norm_num [IsTwinPair]⟩
  · exact ⟨3, 6, 1260, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 8, 1260, by norm_num [IsTwinPair]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1271 (i : ℕ) (lo : 1271 ≤ i) (hi : i ≤ 1280) : Row i := by
  interval_cases i
  · exact ⟨2, 288, 981, by norm_num [IsTwinPair]⟩
  · exact ⟨3, 288, 981, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 141, 1130, by norm_num [IsTwinPair]⟩
  · exact ⟨3, 141, 1130, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 530, 743, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 176, 1098, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 15, 1260, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 2, 1274, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 3, 1274, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 453, 825, by norm_num [IsTwinPair]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1281 (i : ℕ) (lo : 1281 ≤ i) (hi : i ≤ 1290) : Row i := by
  interval_cases i
  · exact ⟨2, 5, 1274, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 6, 1274, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 21, 1260, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 8, 1274, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 153, 1130, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 24, 1260, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 155, 1130, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 188, 1098, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 138, 1149, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 314, 974, by norm_num [IsTwinPair]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1291 (i : ℕ) (lo : 1291 ≤ i) (hi : i ≤ 1300) : Row i := by
  interval_cases i
  · exact ⟨2, 15, 1274, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 141, 1149, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 290, 1001, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 624, 668, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 378, 915, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 20, 1274, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 21, 1274, by norm_num [IsTwinPair]⟩
  · exact ⟨3, 21, 1274, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 2, 1295, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 3, 1295, by norm_num [IsTwinPair]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1301 (i : ℕ) (lo : 1301 ≤ i) (hi : i ≤ 1310) : Row i := by
  interval_cases i
  · exact ⟨3, 3, 1295, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 5, 1295, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 6, 1295, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 153, 1149, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 8, 1295, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 155, 1149, by norm_num [IsTwinPair]⟩
  · exact ⟨3, 155, 1149, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 176, 1130, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 209, 1098, by norm_num [IsTwinPair]⟩
  · exact ⟨3, 209, 1098, by norm_num [IsTwinPair]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1311 (i : ℕ) (lo : 1311 ≤ i) (hi : i ≤ 1320) : Row i := by
  interval_cases i
  · exact ⟨5, 176, 1130, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 2, 1308, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 3, 1308, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 38, 1274, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 5, 1308, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 6, 1308, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 20, 1295, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 8, 1308, by norm_num [IsTwinPair]⟩
  · exact ⟨3, 8, 1308, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 188, 1130, by norm_num [IsTwinPair]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1321 (i : ℕ) (lo : 1321 ≤ i) (hi : i ≤ 1330) : Row i := by
  interval_cases i
  · exact ⟨2, 24, 1295, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 405, 915, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 560, 761, by norm_num [IsTwinPair]⟩
  · exact ⟨3, 560, 761, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 15, 1308, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 50, 1274, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 176, 1149, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 66, 1260, by norm_num [IsTwinPair]⟩
  · exact ⟨3, 66, 1260, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 20, 1308, by norm_num [IsTwinPair]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1331 (i : ℕ) (lo : 1331 ≤ i) (hi : i ≤ 1340) : Row i := by
  interval_cases i
  · exact ⟨2, 21, 1308, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 314, 1016, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 131, 1200, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 24, 1308, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 38, 1295, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 141, 1193, by norm_num [IsTwinPair]⟩
  · exact ⟨3, 141, 1193, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 41, 1295, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 188, 1149, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 138, 1200, by norm_num [IsTwinPair]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1341 (i : ℕ) (lo : 1341 ≤ i) (hi : i ≤ 1350) : Row i := by
  interval_cases i
  · exact ⟨2, 209, 1130, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 66, 1274, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 141, 1200, by norm_num [IsTwinPair]⟩
  · exact ⟨3, 141, 1200, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 453, 890, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 246, 1098, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 2, 1343, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 3, 1343, by norm_num [IsTwinPair]⟩
  · exact ⟨3, 3, 1343, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 5, 1343, by norm_num [IsTwinPair]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1351 (i : ℕ) (lo : 1351 ≤ i) (hi : i ≤ 1360) : Row i := by
  interval_cases i
  · exact ⟨2, 6, 1343, by norm_num [IsTwinPair]⟩
  · exact ⟨3, 6, 1343, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 8, 1343, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 203, 1149, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 153, 1200, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 59, 1295, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 155, 1200, by norm_num [IsTwinPair]⟩
  · exact ⟨3, 155, 1200, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 164, 1193, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 15, 1343, by norm_num [IsTwinPair]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1361 (i : ℕ) (lo : 1361 ≤ i) (hi : i ≤ 1370) : Row i := by
  interval_cases i
  · exact ⟨2, 378, 981, by norm_num [IsTwinPair]⟩
  · exact ⟨3, 378, 981, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 66, 1295, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 54, 1308, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 20, 1343, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 21, 1343, by norm_num [IsTwinPair]⟩
  · exact ⟨3, 21, 1343, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 2, 1364, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 2, 1365, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 3, 1365, by norm_num [IsTwinPair]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1371 (i : ℕ) (lo : 1371 ≤ i) (hi : i ≤ 1380) : Row i := by
  interval_cases i
  · exact ⟨2, 5, 1364, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 5, 1365, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 6, 1365, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 8, 1364, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 8, 1365, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 66, 1308, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 101, 1274, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 176, 1200, by norm_num [IsTwinPair]⟩
  · exact ⟨3, 176, 1200, by norm_num [IsTwinPair]⟩
  · exact ⟨5, 101, 1274, by norm_num [IsTwinPair]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1381 (i : ℕ) (lo : 1381 ≤ i) (hi : i ≤ 1390) : Row i := by
  interval_cases i
  · exact ⟨2, 15, 1364, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 15, 1365, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 38, 1343, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 2, 1380, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 3, 1380, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 20, 1364, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 5, 1380, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 6, 1380, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 644, 743, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 8, 1380, by norm_num [IsTwinPair]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1391 (i : ℕ) (lo : 1391 ≤ i) (hi : i ≤ 1400) : Row i := by
  interval_cases i
  · exact ⟨2, 24, 1365, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 500, 890, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 131, 1260, by norm_num [IsTwinPair]⟩
  · exact ⟨3, 131, 1260, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 50, 1343, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 378, 1016, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 15, 1380, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 101, 1295, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 54, 1343, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 138, 1260, by norm_num [IsTwinPair]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1401 (i : ℕ) (lo : 1401 ≤ i) (hi : i ≤ 1410) : Row i := by
  interval_cases i
  · exact ⟨2, 206, 1193, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 20, 1380, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 21, 1380, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 38, 1364, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 38, 1365, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 24, 1380, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 41, 1364, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 41, 1365, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 309, 1098, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 215, 1193, by norm_num [IsTwinPair]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1411 (i : ℕ) (lo : 1411 ≤ i) (hi : i ≤ 1420) : Row i := by
  interval_cases i
  · exact ⟨2, 66, 1343, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 495, 915, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 218, 1193, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 138, 1274, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 153, 1260, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 50, 1364, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 50, 1365, by norm_num [IsTwinPair]⟩
  · exact ⟨3, 50, 1365, by norm_num [IsTwinPair]⟩
  · exact ⟨5, 50, 1364, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 38, 1380, by norm_num [IsTwinPair]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1421 (i : ℕ) (lo : 1421 ≤ i) (hi : i ≤ 1430) : Row i := by
  interval_cases i
  · exact ⟨2, 54, 1365, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 290, 1130, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 41, 1380, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 624, 798, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 2, 1421, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 3, 1421, by norm_num [IsTwinPair]⟩
  · exact ⟨3, 3, 1421, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 5, 1421, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 6, 1421, by norm_num [IsTwinPair]⟩
  · exact ⟨3, 6, 1421, by norm_num [IsTwinPair]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1431 (i : ℕ) (lo : 1431 ≤ i) (hi : i ≤ 1440) : Row i := by
  interval_cases i
  · exact ⟨2, 8, 1421, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 50, 1380, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 66, 1365, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 89, 1343, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 138, 1295, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 54, 1380, by norm_num [IsTwinPair]⟩
  · exact ⟨3, 54, 1380, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 15, 1421, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 288, 1149, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 164, 1274, by norm_num [IsTwinPair]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1441 (i : ℕ) (lo : 1441 ≤ i) (hi : i ≤ 1450) : Row i := by
  interval_cases i
  · exact ⟨2, 59, 1380, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 720, 720, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 20, 1421, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 21, 1421, by norm_num [IsTwinPair]⟩
  · exact ⟨3, 21, 1421, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 101, 1343, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 24, 1421, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 66, 1380, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 686, 761, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 153, 1295, by norm_num [IsTwinPair]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1451 (i : ℕ) (lo : 1451 ≤ i) (hi : i ≤ 1460) : Row i := by
  interval_cases i
  · exact ⟨2, 141, 1308, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 155, 1295, by norm_num [IsTwinPair]⟩
  · exact ⟨3, 155, 1295, by norm_num [IsTwinPair]⟩
  · exact ⟨5, 141, 1308, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 89, 1364, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 89, 1365, by norm_num [IsTwinPair]⟩
  · exact ⟨3, 89, 1365, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 455, 1001, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 456, 1001, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 309, 1149, by norm_num [IsTwinPair]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1461 (i : ℕ) (lo : 1461 ≤ i) (hi : i ≤ 1470) : Row i := by
  interval_cases i
  · exact ⟨2, 38, 1421, by norm_num [IsTwinPair]⟩
  · exact ⟨3, 38, 1421, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 153, 1308, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 41, 1421, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 155, 1308, by norm_num [IsTwinPair]⟩
  · exact ⟨3, 155, 1308, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 101, 1364, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 101, 1365, by norm_num [IsTwinPair]⟩
  · exact ⟨3, 101, 1365, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 518, 950, by norm_num [IsTwinPair]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1471 (i : ℕ) (lo : 1471 ≤ i) (hi : i ≤ 1480) : Row i := by
  interval_cases i
  · exact ⟨2, 89, 1380, by norm_num [IsTwinPair]⟩
  · exact ⟨3, 89, 1380, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 50, 1421, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 164, 1308, by norm_num [IsTwinPair]⟩
  · exact ⟨3, 164, 1308, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 131, 1343, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 54, 1421, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 378, 1098, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 203, 1274, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 218, 1260, by norm_num [IsTwinPair]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1481 (i : ℕ) (lo : 1481 ≤ i) (hi : i ≤ 1490) : Row i := by
  interval_cases i
  · exact ⟨3, 218, 1260, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 59, 1421, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 101, 1380, by norm_num [IsTwinPair]⟩
  · exact ⟨3, 101, 1380, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 188, 1295, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 141, 1343, by norm_num [IsTwinPair]⟩
  · exact ⟨3, 141, 1343, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 743, 743, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 66, 1421, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 288, 1200, by norm_num [IsTwinPair]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1491 (i : ℕ) (lo : 1491 ≤ i) (hi : i ≤ 1500) : Row i := by
  interval_cases i
  · exact ⟨2, 215, 1274, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 290, 1200, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 231, 1260, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 218, 1274, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 395, 1098, by norm_num [IsTwinPair]⟩
  · exact ⟨3, 395, 1098, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 131, 1364, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 2, 1494, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 3, 1494, by norm_num [IsTwinPair]⟩
  · exact ⟨2, 155, 1343, by norm_num [IsTwinPair]⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 1201 ≤ i) (hi : i ≤ 1500) : Row i := by
  by_cases hb1201 : i ≤ 1210
  · exact cases1201 i (by omega) hb1201
  by_cases hb1211 : i ≤ 1220
  · exact cases1211 i (by omega) hb1211
  by_cases hb1221 : i ≤ 1230
  · exact cases1221 i (by omega) hb1221
  by_cases hb1231 : i ≤ 1240
  · exact cases1231 i (by omega) hb1231
  by_cases hb1241 : i ≤ 1250
  · exact cases1241 i (by omega) hb1241
  by_cases hb1251 : i ≤ 1260
  · exact cases1251 i (by omega) hb1251
  by_cases hb1261 : i ≤ 1270
  · exact cases1261 i (by omega) hb1261
  by_cases hb1271 : i ≤ 1280
  · exact cases1271 i (by omega) hb1271
  by_cases hb1281 : i ≤ 1290
  · exact cases1281 i (by omega) hb1281
  by_cases hb1291 : i ≤ 1300
  · exact cases1291 i (by omega) hb1291
  by_cases hb1301 : i ≤ 1310
  · exact cases1301 i (by omega) hb1301
  by_cases hb1311 : i ≤ 1320
  · exact cases1311 i (by omega) hb1311
  by_cases hb1321 : i ≤ 1330
  · exact cases1321 i (by omega) hb1321
  by_cases hb1331 : i ≤ 1340
  · exact cases1331 i (by omega) hb1331
  by_cases hb1341 : i ≤ 1350
  · exact cases1341 i (by omega) hb1341
  by_cases hb1351 : i ≤ 1360
  · exact cases1351 i (by omega) hb1351
  by_cases hb1361 : i ≤ 1370
  · exact cases1361 i (by omega) hb1361
  by_cases hb1371 : i ≤ 1380
  · exact cases1371 i (by omega) hb1371
  by_cases hb1381 : i ≤ 1390
  · exact cases1381 i (by omega) hb1381
  by_cases hb1391 : i ≤ 1400
  · exact cases1391 i (by omega) hb1391
  by_cases hb1401 : i ≤ 1410
  · exact cases1401 i (by omega) hb1401
  by_cases hb1411 : i ≤ 1420
  · exact cases1411 i (by omega) hb1411
  by_cases hb1421 : i ≤ 1430
  · exact cases1421 i (by omega) hb1421
  by_cases hb1431 : i ≤ 1440
  · exact cases1431 i (by omega) hb1431
  by_cases hb1441 : i ≤ 1450
  · exact cases1441 i (by omega) hb1441
  by_cases hb1451 : i ≤ 1460
  · exact cases1451 i (by omega) hb1451
  by_cases hb1461 : i ≤ 1470
  · exact cases1461 i (by omega) hb1461
  by_cases hb1471 : i ≤ 1480
  · exact cases1471 i (by omega) hb1471
  by_cases hb1481 : i ≤ 1490
  · exact cases1481 i (by omega) hb1481
  exact cases1491 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a230516_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi
  exact allCases n (by omega) hhi
