import OMAReductions.R_mo_509825_R1_H2_R1_H2_R1

-- The first coordinate can always be chosen to be one.
private abbrev Row (i : ℕ) : Prop :=
  ∃ a b : ℕ, 0 < a ∧ a < i ∧ 0 < b ∧ b < i ∧ (a, b) ≠ (1, 1) ∧ (a * i + b).Prime ∧ (b * i + a).Prime

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1151 (i : ℕ) (lo : 1151 ≤ i) (hi : i ≤ 1162) : Row i := by
  interval_cases i
  · exact ⟨1, 20, by norm_num⟩
  · exact ⟨1, 29, by norm_num⟩
  · exact ⟨1, 76, by norm_num⟩
  · exact ⟨1, 27, by norm_num⟩
  · exact ⟨1, 8, by norm_num⟩
  · exact ⟨1, 7, by norm_num⟩
  · exact ⟨1, 44, by norm_num⟩
  · exact ⟨1, 5, by norm_num⟩
  · exact ⟨1, 4, by norm_num⟩
  · exact ⟨1, 27, by norm_num⟩
  · exact ⟨1, 26, by norm_num⟩
  · exact ⟨1, 9, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1163 (i : ℕ) (lo : 1163 ≤ i) (hi : i ≤ 1174) : Row i := by
  interval_cases i
  · exact ⟨1, 50, by norm_num⟩
  · exact ⟨1, 29, by norm_num⟩
  · exact ⟨1, 6, by norm_num⟩
  · exact ⟨1, 15, by norm_num⟩
  · exact ⟨1, 14, by norm_num⟩
  · exact ⟨1, 19, by norm_num⟩
  · exact ⟨1, 2, by norm_num⟩
  · exact ⟨1, 17, by norm_num⟩
  · exact ⟨1, 22, by norm_num⟩
  · exact ⟨1, 15, by norm_num⟩
  · exact ⟨1, 44, by norm_num⟩
  · exact ⟨1, 7, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1175 (i : ℕ) (lo : 1175 ≤ i) (hi : i ≤ 1186) : Row i := by
  interval_cases i
  · exact ⟨1, 38, by norm_num⟩
  · exact ⟨1, 5, by norm_num⟩
  · exact ⟨1, 36, by norm_num⟩
  · exact ⟨1, 35, by norm_num⟩
  · exact ⟨1, 8, by norm_num⟩
  · exact ⟨1, 21, by norm_num⟩
  · exact ⟨1, 12, by norm_num⟩
  · exact ⟨1, 11, by norm_num⟩
  · exact ⟨1, 4, by norm_num⟩
  · exact ⟨1, 9, by norm_num⟩
  · exact ⟨1, 2, by norm_num⟩
  · exact ⟨1, 15, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1187 (i : ℕ) (lo : 1187 ≤ i) (hi : i ≤ 1198) : Row i := by
  interval_cases i
  · exact ⟨1, 14, by norm_num⟩
  · exact ⟨1, 61, by norm_num⟩
  · exact ⟨1, 24, by norm_num⟩
  · exact ⟨1, 3, by norm_num⟩
  · exact ⟨1, 2, by norm_num⟩
  · exact ⟨1, 9, by norm_num⟩
  · exact ⟨1, 56, by norm_num⟩
  · exact ⟨1, 37, by norm_num⟩
  · exact ⟨1, 28, by norm_num⟩
  · exact ⟨1, 5, by norm_num⟩
  · exact ⟨1, 4, by norm_num⟩
  · exact ⟨1, 15, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1199 (i : ℕ) (lo : 1199 ≤ i) (hi : i ≤ 1210) : Row i := by
  interval_cases i
  · exact ⟨1, 2, by norm_num⟩
  · exact ⟨1, 13, by norm_num⟩
  · exact ⟨1, 22, by norm_num⟩
  · exact ⟨1, 21, by norm_num⟩
  · exact ⟨1, 14, by norm_num⟩
  · exact ⟨1, 9, by norm_num⟩
  · exact ⟨1, 12, by norm_num⟩
  · exact ⟨1, 7, by norm_num⟩
  · exact ⟨1, 6, by norm_num⟩
  · exact ⟨1, 15, by norm_num⟩
  · exact ⟨1, 14, by norm_num⟩
  · exact ⟨1, 3, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1211 (i : ℕ) (lo : 1211 ≤ i) (hi : i ≤ 1222) : Row i := by
  interval_cases i
  · exact ⟨1, 2, by norm_num⟩
  · exact ⟨1, 19, by norm_num⟩
  · exact ⟨1, 36, by norm_num⟩
  · exact ⟨1, 3, by norm_num⟩
  · exact ⟨1, 8, by norm_num⟩
  · exact ⟨1, 7, by norm_num⟩
  · exact ⟨1, 74, by norm_num⟩
  · exact ⟨1, 5, by norm_num⟩
  · exact ⟨1, 4, by norm_num⟩
  · exact ⟨1, 11, by norm_num⟩
  · exact ⟨1, 8, by norm_num⟩
  · exact ⟨1, 55, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1223 (i : ℕ) (lo : 1223 ≤ i) (hi : i ≤ 1234) : Row i := by
  interval_cases i
  · exact ⟨1, 14, by norm_num⟩
  · exact ⟨1, 5, by norm_num⟩
  · exact ⟨1, 6, by norm_num⟩
  · exact ⟨1, 5, by norm_num⟩
  · exact ⟨1, 4, by norm_num⟩
  · exact ⟨1, 31, by norm_num⟩
  · exact ⟨1, 2, by norm_num⟩
  · exact ⟨1, 19, by norm_num⟩
  · exact ⟨1, 18, by norm_num⟩
  · exact ⟨1, 45, by norm_num⟩
  · exact ⟨1, 4, by norm_num⟩
  · exact ⟨1, 25, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1235 (i : ℕ) (lo : 1235 ≤ i) (hi : i ≤ 1246) : Row i := by
  interval_cases i
  · exact ⟨1, 14, by norm_num⟩
  · exact ⟨1, 13, by norm_num⟩
  · exact ⟨1, 40, by norm_num⟩
  · exact ⟨1, 11, by norm_num⟩
  · exact ⟨1, 10, by norm_num⟩
  · exact ⟨1, 9, by norm_num⟩
  · exact ⟨1, 8, by norm_num⟩
  · exact ⟨1, 41, by norm_num⟩
  · exact ⟨1, 6, by norm_num⟩
  · exact ⟨1, 5, by norm_num⟩
  · exact ⟨1, 14, by norm_num⟩
  · exact ⟨1, 3, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1247 (i : ℕ) (lo : 1247 ≤ i) (hi : i ≤ 1258) : Row i := by
  interval_cases i
  · exact ⟨1, 36, by norm_num⟩
  · exact ⟨1, 11, by norm_num⟩
  · exact ⟨1, 10, by norm_num⟩
  · exact ⟨1, 9, by norm_num⟩
  · exact ⟨1, 8, by norm_num⟩
  · exact ⟨1, 51, by norm_num⟩
  · exact ⟨1, 26, by norm_num⟩
  · exact ⟨1, 5, by norm_num⟩
  · exact ⟨1, 4, by norm_num⟩
  · exact ⟨1, 3, by norm_num⟩
  · exact ⟨1, 50, by norm_num⟩
  · exact ⟨1, 45, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1259 (i : ℕ) (lo : 1259 ≤ i) (hi : i ≤ 1270) : Row i := by
  interval_cases i
  · exact ⟨1, 32, by norm_num⟩
  · exact ⟨1, 29, by norm_num⟩
  · exact ⟨1, 16, by norm_num⟩
  · exact ⟨1, 29, by norm_num⟩
  · exact ⟨1, 14, by norm_num⟩
  · exact ⟨1, 13, by norm_num⟩
  · exact ⟨1, 36, by norm_num⟩
  · exact ⟨1, 17, by norm_num⟩
  · exact ⟨1, 10, by norm_num⟩
  · exact ⟨1, 35, by norm_num⟩
  · exact ⟨1, 22, by norm_num⟩
  · exact ⟨1, 31, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1271 (i : ℕ) (lo : 1271 ≤ i) (hi : i ≤ 1282) : Row i := by
  interval_cases i
  · exact ⟨1, 8, by norm_num⟩
  · exact ⟨1, 5, by norm_num⟩
  · exact ⟨1, 6, by norm_num⟩
  · exact ⟨1, 3, by norm_num⟩
  · exact ⟨1, 2, by norm_num⟩
  · exact ⟨1, 7, by norm_num⟩
  · exact ⟨1, 20, by norm_num⟩
  · exact ⟨1, 151, by norm_num⟩
  · exact ⟨1, 10, by norm_num⟩
  · exact ⟨1, 11, by norm_num⟩
  · exact ⟨1, 20, by norm_num⟩
  · exact ⟨1, 15, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1283 (i : ℕ) (lo : 1283 ≤ i) (hi : i ≤ 1294) : Row i := by
  interval_cases i
  · exact ⟨1, 6, by norm_num⟩
  · exact ⟨1, 5, by norm_num⟩
  · exact ⟨1, 18, by norm_num⟩
  · exact ⟨1, 17, by norm_num⟩
  · exact ⟨1, 16, by norm_num⟩
  · exact ⟨1, 9, by norm_num⟩
  · exact ⟨1, 2, by norm_num⟩
  · exact ⟨1, 71, by norm_num⟩
  · exact ⟨1, 10, by norm_num⟩
  · exact ⟨1, 15, by norm_num⟩
  · exact ⟨1, 26, by norm_num⟩
  · exact ⟨1, 7, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1295 (i : ℕ) (lo : 1295 ≤ i) (hi : i ≤ 1306) : Row i := by
  interval_cases i
  · exact ⟨1, 2, by norm_num⟩
  · exact ⟨1, 5, by norm_num⟩
  · exact ⟨1, 4, by norm_num⟩
  · exact ⟨1, 5, by norm_num⟩
  · exact ⟨1, 4, by norm_num⟩
  · exact ⟨1, 61, by norm_num⟩
  · exact ⟨1, 20, by norm_num⟩
  · exact ⟨1, 59, by norm_num⟩
  · exact ⟨1, 16, by norm_num⟩
  · exact ⟨1, 63, by norm_num⟩
  · exact ⟨1, 22, by norm_num⟩
  · exact ⟨1, 13, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1307 (i : ℕ) (lo : 1307 ≤ i) (hi : i ≤ 1318) : Row i := by
  interval_cases i
  · exact ⟨1, 20, by norm_num⟩
  · exact ⟨1, 11, by norm_num⟩
  · exact ⟨1, 18, by norm_num⟩
  · exact ⟨1, 11, by norm_num⟩
  · exact ⟨1, 50, by norm_num⟩
  · exact ⟨1, 15, by norm_num⟩
  · exact ⟨1, 6, by norm_num⟩
  · exact ⟨1, 5, by norm_num⟩
  · exact ⟨1, 4, by norm_num⟩
  · exact ⟨1, 5, by norm_num⟩
  · exact ⟨1, 10, by norm_num⟩
  · exact ⟨1, 9, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1319 (i : ℕ) (lo : 1319 ≤ i) (hi : i ≤ 1330) : Row i := by
  interval_cases i
  · exact ⟨1, 42, by norm_num⟩
  · exact ⟨1, 7, by norm_num⟩
  · exact ⟨1, 6, by norm_num⟩
  · exact ⟨1, 59, by norm_num⟩
  · exact ⟨1, 76, by norm_num⟩
  · exact ⟨1, 37, by norm_num⟩
  · exact ⟨1, 36, by norm_num⟩
  · exact ⟨1, 35, by norm_num⟩
  · exact ⟨1, 34, by norm_num⟩
  · exact ⟨1, 101, by norm_num⟩
  · exact ⟨1, 38, by norm_num⟩
  · exact ⟨1, 31, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1331 (i : ℕ) (lo : 1331 ≤ i) (hi : i ≤ 1342) : Row i := by
  interval_cases i
  · exact ⟨1, 36, by norm_num⟩
  · exact ⟨1, 29, by norm_num⟩
  · exact ⟨1, 90, by norm_num⟩
  · exact ⟨1, 39, by norm_num⟩
  · exact ⟨1, 104, by norm_num⟩
  · exact ⟨1, 37, by norm_num⟩
  · exact ⟨1, 24, by norm_num⟩
  · exact ⟨1, 29, by norm_num⟩
  · exact ⟨1, 28, by norm_num⟩
  · exact ⟨1, 33, by norm_num⟩
  · exact ⟨1, 20, by norm_num⟩
  · exact ⟨1, 31, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1343 (i : ℕ) (lo : 1343 ≤ i) (hi : i ≤ 1354) : Row i := by
  interval_cases i
  · exact ⟨1, 24, by norm_num⟩
  · exact ⟨1, 29, by norm_num⟩
  · exact ⟨1, 16, by norm_num⟩
  · exact ⟨1, 27, by norm_num⟩
  · exact ⟨1, 14, by norm_num⟩
  · exact ⟨1, 51, by norm_num⟩
  · exact ⟨1, 12, by norm_num⟩
  · exact ⟨1, 11, by norm_num⟩
  · exact ⟨1, 16, by norm_num⟩
  · exact ⟨1, 21, by norm_num⟩
  · exact ⟨1, 20, by norm_num⟩
  · exact ⟨1, 7, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1355 (i : ℕ) (lo : 1355 ≤ i) (hi : i ≤ 1366) : Row i := by
  interval_cases i
  · exact ⟨1, 18, by norm_num⟩
  · exact ⟨1, 5, by norm_num⟩
  · exact ⟨1, 16, by norm_num⟩
  · exact ⟨1, 51, by norm_num⟩
  · exact ⟨1, 2, by norm_num⟩
  · exact ⟨1, 7, by norm_num⟩
  · exact ⟨1, 6, by norm_num⟩
  · exact ⟨1, 11, by norm_num⟩
  · exact ⟨1, 36, by norm_num⟩
  · exact ⟨1, 3, by norm_num⟩
  · exact ⟨1, 2, by norm_num⟩
  · exact ⟨1, 57, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1367 (i : ℕ) (lo : 1367 ≤ i) (hi : i ≤ 1378) : Row i := by
  interval_cases i
  · exact ⟨1, 14, by norm_num⟩
  · exact ⟨1, 5, by norm_num⟩
  · exact ⟨1, 4, by norm_num⟩
  · exact ⟨1, 3, by norm_num⟩
  · exact ⟨1, 10, by norm_num⟩
  · exact ⟨1, 99, by norm_num⟩
  · exact ⟨1, 36, by norm_num⟩
  · exact ⟨1, 7, by norm_num⟩
  · exact ⟨1, 34, by norm_num⟩
  · exact ⟨1, 23, by norm_num⟩
  · exact ⟨1, 94, by norm_num⟩
  · exact ⟨1, 31, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1379 (i : ℕ) (lo : 1379 ≤ i) (hi : i ≤ 1390) : Row i := by
  interval_cases i
  · exact ⟨1, 20, by norm_num⟩
  · exact ⟨1, 43, by norm_num⟩
  · exact ⟨1, 18, by norm_num⟩
  · exact ⟨1, 41, by norm_num⟩
  · exact ⟨1, 16, by norm_num⟩
  · exact ⟨1, 43, by norm_num⟩
  · exact ⟨1, 14, by norm_num⟩
  · exact ⟨1, 37, by norm_num⟩
  · exact ⟨1, 46, by norm_num⟩
  · exact ⟨1, 11, by norm_num⟩
  · exact ⟨1, 38, by norm_num⟩
  · exact ⟨1, 9, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1391 (i : ℕ) (lo : 1391 ≤ i) (hi : i ≤ 1402) : Row i := by
  interval_cases i
  · exact ⟨1, 36, by norm_num⟩
  · exact ⟨1, 41, by norm_num⟩
  · exact ⟨1, 34, by norm_num⟩
  · exact ⟨1, 5, by norm_num⟩
  · exact ⟨1, 4, by norm_num⟩
  · exact ⟨1, 13, by norm_num⟩
  · exact ⟨1, 30, by norm_num⟩
  · exact ⟨1, 29, by norm_num⟩
  · exact ⟨1, 24, by norm_num⟩
  · exact ⟨1, 9, by norm_num⟩
  · exact ⟨1, 28, by norm_num⟩
  · exact ⟨1, 21, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1403 (i : ℕ) (lo : 1403 ≤ i) (hi : i ≤ 1414) : Row i := by
  interval_cases i
  · exact ⟨1, 6, by norm_num⟩
  · exact ⟨1, 43, by norm_num⟩
  · exact ⟨1, 22, by norm_num⟩
  · exact ⟨1, 3, by norm_num⟩
  · exact ⟨1, 26, by norm_num⟩
  · exact ⟨1, 15, by norm_num⟩
  · exact ⟨1, 14, by norm_num⟩
  · exact ⟨1, 17, by norm_num⟩
  · exact ⟨1, 28, by norm_num⟩
  · exact ⟨1, 69, by norm_num⟩
  · exact ⟨1, 26, by norm_num⟩
  · exact ⟨1, 15, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1415 (i : ℕ) (lo : 1415 ≤ i) (hi : i ≤ 1426) : Row i := by
  interval_cases i
  · exact ⟨1, 8, by norm_num⟩
  · exact ⟨1, 23, by norm_num⟩
  · exact ⟨1, 34, by norm_num⟩
  · exact ⟨1, 9, by norm_num⟩
  · exact ⟨1, 8, by norm_num⟩
  · exact ⟨1, 3, by norm_num⟩
  · exact ⟨1, 2, by norm_num⟩
  · exact ⟨1, 11, by norm_num⟩
  · exact ⟨1, 4, by norm_num⟩
  · exact ⟨1, 3, by norm_num⟩
  · exact ⟨1, 2, by norm_num⟩
  · exact ⟨1, 13, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1427 (i : ℕ) (lo : 1427 ≤ i) (hi : i ≤ 1438) : Row i := by
  interval_cases i
  · exact ⟨1, 6, by norm_num⟩
  · exact ⟨1, 31, by norm_num⟩
  · exact ⟨1, 4, by norm_num⟩
  · exact ⟨1, 41, by norm_num⟩
  · exact ⟨1, 20, by norm_num⟩
  · exact ⟨1, 15, by norm_num⟩
  · exact ⟨1, 6, by norm_num⟩
  · exact ⟨1, 17, by norm_num⟩
  · exact ⟨1, 4, by norm_num⟩
  · exact ⟨1, 11, by norm_num⟩
  · exact ⟨1, 16, by norm_num⟩
  · exact ⟨1, 61, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1439 (i : ℕ) (lo : 1439 ≤ i) (hi : i ≤ 1450) : Row i := by
  interval_cases i
  · exact ⟨1, 14, by norm_num⟩
  · exact ⟨1, 19, by norm_num⟩
  · exact ⟨1, 6, by norm_num⟩
  · exact ⟨1, 5, by norm_num⟩
  · exact ⟨1, 10, by norm_num⟩
  · exact ⟨1, 15, by norm_num⟩
  · exact ⟨1, 14, by norm_num⟩
  · exact ⟨1, 25, by norm_num⟩
  · exact ⟨1, 24, by norm_num⟩
  · exact ⟨1, 39, by norm_num⟩
  · exact ⟨1, 62, by norm_num⟩
  · exact ⟨1, 43, by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 1151 ≤ i) (hi : i ≤ 1450) : Row i := by
  by_cases hb1151 : i ≤ 1162
  · exact cases1151 i (by omega) hb1151
  by_cases hb1163 : i ≤ 1174
  · exact cases1163 i (by omega) hb1163
  by_cases hb1175 : i ≤ 1186
  · exact cases1175 i (by omega) hb1175
  by_cases hb1187 : i ≤ 1198
  · exact cases1187 i (by omega) hb1187
  by_cases hb1199 : i ≤ 1210
  · exact cases1199 i (by omega) hb1199
  by_cases hb1211 : i ≤ 1222
  · exact cases1211 i (by omega) hb1211
  by_cases hb1223 : i ≤ 1234
  · exact cases1223 i (by omega) hb1223
  by_cases hb1235 : i ≤ 1246
  · exact cases1235 i (by omega) hb1235
  by_cases hb1247 : i ≤ 1258
  · exact cases1247 i (by omega) hb1247
  by_cases hb1259 : i ≤ 1270
  · exact cases1259 i (by omega) hb1259
  by_cases hb1271 : i ≤ 1282
  · exact cases1271 i (by omega) hb1271
  by_cases hb1283 : i ≤ 1294
  · exact cases1283 i (by omega) hb1283
  by_cases hb1295 : i ≤ 1306
  · exact cases1295 i (by omega) hb1295
  by_cases hb1307 : i ≤ 1318
  · exact cases1307 i (by omega) hb1307
  by_cases hb1319 : i ≤ 1330
  · exact cases1319 i (by omega) hb1319
  by_cases hb1331 : i ≤ 1342
  · exact cases1331 i (by omega) hb1331
  by_cases hb1343 : i ≤ 1354
  · exact cases1343 i (by omega) hb1343
  by_cases hb1355 : i ≤ 1366
  · exact cases1355 i (by omega) hb1355
  by_cases hb1367 : i ≤ 1378
  · exact cases1367 i (by omega) hb1367
  by_cases hb1379 : i ≤ 1390
  · exact cases1379 i (by omega) hb1379
  by_cases hb1391 : i ≤ 1402
  · exact cases1391 i (by omega) hb1391
  by_cases hb1403 : i ≤ 1414
  · exact cases1403 i (by omega) hb1403
  by_cases hb1415 : i ≤ 1426
  · exact cases1415 i (by omega) hb1415
  by_cases hb1427 : i ≤ 1438
  · exact cases1427 i (by omega) hb1427
  exact cases1439 i (by omega) hi

theorem OMA.solution : OMA.R_mo_509825_R1_H2_R1_H2_R1.H1 := by
  intro n hl hh
  exact allCases n (by omega) hh
