import OMAReductions.R_oeis_a230252_R1_H2_R1_H2_R1_H2_R1

-- For a sum i = x + y take the first x passing all three prime tests.
private abbrev Row (i : ℕ) : Prop :=
  ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = i ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1191 (i : ℕ) (lo : 1191 ≤ i) (hi : i ≤ 1205) : Row i := by
  interval_cases i
  · exact ⟨75, 1116, by norm_num⟩
  · exact ⟨1, 1191, by norm_num⟩
  · exact ⟨2, 1191, by norm_num⟩
  · exact ⟨1, 1193, by norm_num⟩
  · exact ⟨2, 1193, by norm_num⟩
  · exact ⟨3, 1193, by norm_num⟩
  · exact ⟨1, 1196, by norm_num⟩
  · exact ⟨2, 1196, by norm_num⟩
  · exact ⟨3, 1196, by norm_num⟩
  · exact ⟨54, 1146, by norm_num⟩
  · exact ⟨1, 1200, by norm_num⟩
  · exact ⟨2, 1200, by norm_num⟩
  · exact ⟨1, 1202, by norm_num⟩
  · exact ⟨2, 1202, by norm_num⟩
  · exact ⟨3, 1202, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1206 (i : ℕ) (lo : 1206 ≤ i) (hi : i ≤ 1220) : Row i := by
  interval_cases i
  · exact ⟨6, 1200, by norm_num⟩
  · exact ⟨5, 1202, by norm_num⟩
  · exact ⟨6, 1202, by norm_num⟩
  · exact ⟨111, 1098, by norm_num⟩
  · exact ⟨1, 1209, by norm_num⟩
  · exact ⟨2, 1209, by norm_num⟩
  · exact ⟨3, 1209, by norm_num⟩
  · exact ⟨20, 1193, by norm_num⟩
  · exact ⟨5, 1209, by norm_num⟩
  · exact ⟨6, 1209, by norm_num⟩
  · exact ⟨14, 1202, by norm_num⟩
  · exact ⟨8, 1209, by norm_num⟩
  · exact ⟨1, 1217, by norm_num⟩
  · exact ⟨2, 1217, by norm_num⟩
  · exact ⟨3, 1217, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1221 (i : ℕ) (lo : 1221 ≤ i) (hi : i ≤ 1235) : Row i := by
  interval_cases i
  · exact ⟨21, 1200, by norm_num⟩
  · exact ⟨1, 1221, by norm_num⟩
  · exact ⟨2, 1221, by norm_num⟩
  · exact ⟨3, 1221, by norm_num⟩
  · exact ⟨8, 1217, by norm_num⟩
  · exact ⟨5, 1221, by norm_num⟩
  · exact ⟨6, 1221, by norm_num⟩
  · exact ⟨131, 1097, by norm_num⟩
  · exact ⟨8, 1221, by norm_num⟩
  · exact ⟨21, 1209, by norm_num⟩
  · exact ⟨1, 1230, by norm_num⟩
  · exact ⟨2, 1230, by norm_num⟩
  · exact ⟨3, 1230, by norm_num⟩
  · exact ⟨41, 1193, by norm_num⟩
  · exact ⟨5, 1230, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1236 (i : ℕ) (lo : 1236 ≤ i) (hi : i ≤ 1250) : Row i := by
  interval_cases i
  · exact ⟨6, 1230, by norm_num⟩
  · exact ⟨20, 1217, by norm_num⟩
  · exact ⟨8, 1230, by norm_num⟩
  · exact ⟨90, 1149, by norm_num⟩
  · exact ⟨173, 1067, by norm_num⟩
  · exact ⟨20, 1221, by norm_num⟩
  · exact ⟨21, 1221, by norm_num⟩
  · exact ⟨41, 1202, by norm_num⟩
  · exact ⟨14, 1230, by norm_num⟩
  · exact ⟨15, 1230, by norm_num⟩
  · exact ⟨50, 1196, by norm_num⟩
  · exact ⟨54, 1193, by norm_num⟩
  · exact ⟨99, 1149, by norm_num⟩
  · exact ⟨119, 1130, by norm_num⟩
  · exact ⟨20, 1230, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1251 (i : ℕ) (lo : 1251 ≤ i) (hi : i ≤ 1265) : Row i := by
  interval_cases i
  · exact ⟨21, 1230, by norm_num⟩
  · exact ⟨50, 1202, by norm_num⟩
  · exact ⟨90, 1163, by norm_num⟩
  · exact ⟨33, 1221, by norm_num⟩
  · exact ⟨1, 1254, by norm_num⟩
  · exact ⟨2, 1254, by norm_num⟩
  · exact ⟨1, 1256, by norm_num⟩
  · exact ⟨2, 1256, by norm_num⟩
  · exact ⟨3, 1256, by norm_num⟩
  · exact ⟨6, 1254, by norm_num⟩
  · exact ⟨1, 1260, by norm_num⟩
  · exact ⟨2, 1260, by norm_num⟩
  · exact ⟨3, 1260, by norm_num⟩
  · exact ⟨1, 1263, by norm_num⟩
  · exact ⟨2, 1263, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1266 (i : ℕ) (lo : 1266 ≤ i) (hi : i ≤ 1280) : Row i := by
  interval_cases i
  · exact ⟨3, 1263, by norm_num⟩
  · exact ⟨50, 1217, by norm_num⟩
  · exact ⟨5, 1263, by norm_num⟩
  · exact ⟨6, 1263, by norm_num⟩
  · exact ⟨14, 1256, by norm_num⟩
  · exact ⟨8, 1263, by norm_num⟩
  · exact ⟨90, 1182, by norm_num⟩
  · exact ⟨1, 1272, by norm_num⟩
  · exact ⟨2, 1272, by norm_num⟩
  · exact ⟨1, 1274, by norm_num⟩
  · exact ⟨1, 1275, by norm_num⟩
  · exact ⟨2, 1275, by norm_num⟩
  · exact ⟨3, 1275, by norm_num⟩
  · exact ⟨5, 1274, by norm_num⟩
  · exact ⟨5, 1275, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1281 (i : ℕ) (lo : 1281 ≤ i) (hi : i ≤ 1295) : Row i := by
  interval_cases i
  · exact ⟨6, 1275, by norm_num⟩
  · exact ⟨1, 1281, by norm_num⟩
  · exact ⟨2, 1281, by norm_num⟩
  · exact ⟨3, 1281, by norm_num⟩
  · exact ⟨89, 1196, by norm_num⟩
  · exact ⟨5, 1281, by norm_num⟩
  · exact ⟨6, 1281, by norm_num⟩
  · exact ⟨14, 1274, by norm_num⟩
  · exact ⟨8, 1281, by norm_num⟩
  · exact ⟨15, 1275, by norm_num⟩
  · exact ⟨89, 1202, by norm_num⟩
  · exact ⟨20, 1272, by norm_num⟩
  · exact ⟨21, 1272, by norm_num⟩
  · exact ⟨20, 1274, by norm_num⟩
  · exact ⟨14, 1281, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1296 (i : ℕ) (lo : 1296 ≤ i) (hi : i ≤ 1310) : Row i := by
  interval_cases i
  · exact ⟨1, 1295, by norm_num⟩
  · exact ⟨2, 1295, by norm_num⟩
  · exact ⟨3, 1295, by norm_num⟩
  · exact ⟨69, 1230, by norm_num⟩
  · exact ⟨5, 1295, by norm_num⟩
  · exact ⟨6, 1295, by norm_num⟩
  · exact ⟨21, 1281, by norm_num⟩
  · exact ⟨8, 1295, by norm_num⟩
  · exact ⟨41, 1263, by norm_num⟩
  · exact ⟨33, 1272, by norm_num⟩
  · exact ⟨50, 1256, by norm_num⟩
  · exact ⟨33, 1274, by norm_num⟩
  · exact ⟨33, 1275, by norm_num⟩
  · exact ⟨1, 1308, by norm_num⟩
  · exact ⟨2, 1308, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1311 (i : ℕ) (lo : 1311 ≤ i) (hi : i ≤ 1325) : Row i := by
  interval_cases i
  · exact ⟨3, 1308, by norm_num⟩
  · exact ⟨119, 1193, by norm_num⟩
  · exact ⟨5, 1308, by norm_num⟩
  · exact ⟨6, 1308, by norm_num⟩
  · exact ⟨1, 1314, by norm_num⟩
  · exact ⟨2, 1314, by norm_num⟩
  · exact ⟨3, 1314, by norm_num⟩
  · exact ⟨1, 1317, by norm_num⟩
  · exact ⟨2, 1317, by norm_num⟩
  · exact ⟨3, 1317, by norm_num⟩
  · exact ⟨119, 1202, by norm_num⟩
  · exact ⟨5, 1317, by norm_num⟩
  · exact ⟨6, 1317, by norm_num⟩
  · exact ⟨1, 1323, by norm_num⟩
  · exact ⟨2, 1323, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1326 (i : ℕ) (lo : 1326 ≤ i) (hi : i ≤ 1340) : Row i := by
  interval_cases i
  · exact ⟨3, 1323, by norm_num⟩
  · exact ⟨131, 1196, by norm_num⟩
  · exact ⟨5, 1323, by norm_num⟩
  · exact ⟨6, 1323, by norm_num⟩
  · exact ⟨329, 1001, by norm_num⟩
  · exact ⟨8, 1323, by norm_num⟩
  · exact ⟨1, 1331, by norm_num⟩
  · exact ⟨2, 1331, by norm_num⟩
  · exact ⟨3, 1331, by norm_num⟩
  · exact ⟨21, 1314, by norm_num⟩
  · exact ⟨5, 1331, by norm_num⟩
  · exact ⟨6, 1331, by norm_num⟩
  · exact ⟨15, 1323, by norm_num⟩
  · exact ⟨8, 1331, by norm_num⟩
  · exact ⟨119, 1221, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1341 (i : ℕ) (lo : 1341 ≤ i) (hi : i ≤ 1355) : Row i := by
  interval_cases i
  · exact ⟨1, 1340, by norm_num⟩
  · exact ⟨2, 1340, by norm_num⟩
  · exact ⟨3, 1340, by norm_num⟩
  · exact ⟨1, 1343, by norm_num⟩
  · exact ⟨2, 1343, by norm_num⟩
  · exact ⟨3, 1343, by norm_num⟩
  · exact ⟨33, 1314, by norm_num⟩
  · exact ⟨5, 1343, by norm_num⟩
  · exact ⟨6, 1343, by norm_num⟩
  · exact ⟨1, 1349, by norm_num⟩
  · exact ⟨2, 1349, by norm_num⟩
  · exact ⟨3, 1349, by norm_num⟩
  · exact ⟨1, 1352, by norm_num⟩
  · exact ⟨2, 1352, by norm_num⟩
  · exact ⟨3, 1352, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1356 (i : ℕ) (lo : 1356 ≤ i) (hi : i ≤ 1370) : Row i := by
  interval_cases i
  · exact ⟨33, 1323, by norm_num⟩
  · exact ⟨5, 1352, by norm_num⟩
  · exact ⟨6, 1352, by norm_num⟩
  · exact ⟨78, 1281, by norm_num⟩
  · exact ⟨1, 1359, by norm_num⟩
  · exact ⟨2, 1359, by norm_num⟩
  · exact ⟨3, 1359, by norm_num⟩
  · exact ⟨14, 1349, by norm_num⟩
  · exact ⟨5, 1359, by norm_num⟩
  · exact ⟨1, 1364, by norm_num⟩
  · exact ⟨1, 1365, by norm_num⟩
  · exact ⟨2, 1365, by norm_num⟩
  · exact ⟨3, 1365, by norm_num⟩
  · exact ⟨5, 1364, by norm_num⟩
  · exact ⟨5, 1365, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1371 (i : ℕ) (lo : 1371 ≤ i) (hi : i ≤ 1385) : Row i := by
  interval_cases i
  · exact ⟨6, 1365, by norm_num⟩
  · exact ⟨8, 1364, by norm_num⟩
  · exact ⟨8, 1365, by norm_num⟩
  · exact ⟨1, 1373, by norm_num⟩
  · exact ⟨2, 1373, by norm_num⟩
  · exact ⟨3, 1373, by norm_num⟩
  · exact ⟨54, 1323, by norm_num⟩
  · exact ⟨5, 1373, by norm_num⟩
  · exact ⟨6, 1373, by norm_num⟩
  · exact ⟨15, 1365, by norm_num⟩
  · exact ⟨1, 1380, by norm_num⟩
  · exact ⟨2, 1380, by norm_num⟩
  · exact ⟨3, 1380, by norm_num⟩
  · exact ⟨20, 1364, by norm_num⟩
  · exact ⟨5, 1380, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1386 (i : ℕ) (lo : 1386 ≤ i) (hi : i ≤ 1400) : Row i := by
  interval_cases i
  · exact ⟨6, 1380, by norm_num⟩
  · exact ⟨1, 1386, by norm_num⟩
  · exact ⟨2, 1386, by norm_num⟩
  · exact ⟨3, 1386, by norm_num⟩
  · exact ⟨41, 1349, by norm_num⟩
  · exact ⟨5, 1386, by norm_num⟩
  · exact ⟨6, 1386, by norm_num⟩
  · exact ⟨1, 1392, by norm_num⟩
  · exact ⟨2, 1392, by norm_num⟩
  · exact ⟨3, 1392, by norm_num⟩
  · exact ⟨194, 1202, by norm_num⟩
  · exact ⟨5, 1392, by norm_num⟩
  · exact ⟨6, 1392, by norm_num⟩
  · exact ⟨50, 1349, by norm_num⟩
  · exact ⟨8, 1392, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1401 (i : ℕ) (lo : 1401 ≤ i) (hi : i ≤ 1415) : Row i := by
  interval_cases i
  · exact ⟨15, 1386, by norm_num⟩
  · exact ⟨1, 1401, by norm_num⟩
  · exact ⟨2, 1401, by norm_num⟩
  · exact ⟨3, 1401, by norm_num⟩
  · exact ⟨41, 1364, by norm_num⟩
  · exact ⟨5, 1401, by norm_num⟩
  · exact ⟨6, 1401, by norm_num⟩
  · exact ⟨215, 1193, by norm_num⟩
  · exact ⟨8, 1401, by norm_num⟩
  · exact ⟨138, 1272, by norm_num⟩
  · exact ⟨155, 1256, by norm_num⟩
  · exact ⟨20, 1392, by norm_num⟩
  · exact ⟨21, 1392, by norm_num⟩
  · exact ⟨41, 1373, by norm_num⟩
  · exact ⟨14, 1401, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1416 (i : ℕ) (lo : 1416 ≤ i) (hi : i ≤ 1430) : Row i := by
  interval_cases i
  · exact ⟨1, 1415, by norm_num⟩
  · exact ⟨2, 1415, by norm_num⟩
  · exact ⟨3, 1415, by norm_num⟩
  · exact ⟨33, 1386, by norm_num⟩
  · exact ⟨5, 1415, by norm_num⟩
  · exact ⟨6, 1415, by norm_num⟩
  · exact ⟨1, 1421, by norm_num⟩
  · exact ⟨1, 1422, by norm_num⟩
  · exact ⟨2, 1422, by norm_num⟩
  · exact ⟨3, 1422, by norm_num⟩
  · exact ⟨5, 1421, by norm_num⟩
  · exact ⟨5, 1422, by norm_num⟩
  · exact ⟨1, 1427, by norm_num⟩
  · exact ⟨2, 1427, by norm_num⟩
  · exact ⟨3, 1427, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1431 (i : ℕ) (lo : 1431 ≤ i) (hi : i ≤ 1445) : Row i := by
  interval_cases i
  · exact ⟨168, 1263, by norm_num⟩
  · exact ⟨5, 1427, by norm_num⟩
  · exact ⟨6, 1427, by norm_num⟩
  · exact ⟨33, 1401, by norm_num⟩
  · exact ⟨1, 1434, by norm_num⟩
  · exact ⟨2, 1434, by norm_num⟩
  · exact ⟨3, 1434, by norm_num⟩
  · exact ⟨89, 1349, by norm_num⟩
  · exact ⟨5, 1434, by norm_num⟩
  · exact ⟨6, 1434, by norm_num⟩
  · exact ⟨1, 1440, by norm_num⟩
  · exact ⟨2, 1440, by norm_num⟩
  · exact ⟨1, 1442, by norm_num⟩
  · exact ⟨1, 1443, by norm_num⟩
  · exact ⟨2, 1443, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1446 (i : ℕ) (lo : 1446 ≤ i) (hi : i ≤ 1460) : Row i := by
  interval_cases i
  · exact ⟨3, 1443, by norm_num⟩
  · exact ⟨5, 1442, by norm_num⟩
  · exact ⟨5, 1443, by norm_num⟩
  · exact ⟨1, 1448, by norm_num⟩
  · exact ⟨1, 1449, by norm_num⟩
  · exact ⟨2, 1449, by norm_num⟩
  · exact ⟨3, 1449, by norm_num⟩
  · exact ⟨5, 1448, by norm_num⟩
  · exact ⟨5, 1449, by norm_num⟩
  · exact ⟨1, 1454, by norm_num⟩
  · exact ⟨2, 1454, by norm_num⟩
  · exact ⟨3, 1454, by norm_num⟩
  · exact ⟨15, 1443, by norm_num⟩
  · exact ⟨5, 1454, by norm_num⟩
  · exact ⟨6, 1454, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1461 (i : ℕ) (lo : 1461 ≤ i) (hi : i ≤ 1475) : Row i := by
  interval_cases i
  · exact ⟨21, 1440, by norm_num⟩
  · exact ⟨8, 1454, by norm_num⟩
  · exact ⟨14, 1449, by norm_num⟩
  · exact ⟨15, 1449, by norm_num⟩
  · exact ⟨50, 1415, by norm_num⟩
  · exact ⟨194, 1272, by norm_num⟩
  · exact ⟨33, 1434, by norm_num⟩
  · exact ⟨14, 1454, by norm_num⟩
  · exact ⟨15, 1454, by norm_num⟩
  · exact ⟨21, 1449, by norm_num⟩
  · exact ⟨50, 1421, by norm_num⟩
  · exact ⟨50, 1422, by norm_num⟩
  · exact ⟨33, 1440, by norm_num⟩
  · exact ⟨1, 1473, by norm_num⟩
  · exact ⟨2, 1473, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1476 (i : ℕ) (lo : 1476 ≤ i) (hi : i ≤ 1490) : Row i := by
  interval_cases i
  · exact ⟨1, 1475, by norm_num⟩
  · exact ⟨2, 1475, by norm_num⟩
  · exact ⟨3, 1475, by norm_num⟩
  · exact ⟨6, 1473, by norm_num⟩
  · exact ⟨5, 1475, by norm_num⟩
  · exact ⟨6, 1475, by norm_num⟩
  · exact ⟨33, 1449, by norm_num⟩
  · exact ⟨8, 1475, by norm_num⟩
  · exact ⟨41, 1443, by norm_num⟩
  · exact ⟨1, 1484, by norm_num⟩
  · exact ⟨2, 1484, by norm_num⟩
  · exact ⟨3, 1484, by norm_num⟩
  · exact ⟨1, 1487, by norm_num⟩
  · exact ⟨2, 1487, by norm_num⟩
  · exact ⟨3, 1487, by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 1191 ≤ i) (hi : i ≤ 1490) : Row i := by
  by_cases hb1191 : i ≤ 1205
  · exact cases1191 i (by omega) hb1191
  by_cases hb1206 : i ≤ 1220
  · exact cases1206 i (by omega) hb1206
  by_cases hb1221 : i ≤ 1235
  · exact cases1221 i (by omega) hb1221
  by_cases hb1236 : i ≤ 1250
  · exact cases1236 i (by omega) hb1236
  by_cases hb1251 : i ≤ 1265
  · exact cases1251 i (by omega) hb1251
  by_cases hb1266 : i ≤ 1280
  · exact cases1266 i (by omega) hb1266
  by_cases hb1281 : i ≤ 1295
  · exact cases1281 i (by omega) hb1281
  by_cases hb1296 : i ≤ 1310
  · exact cases1296 i (by omega) hb1296
  by_cases hb1311 : i ≤ 1325
  · exact cases1311 i (by omega) hb1311
  by_cases hb1326 : i ≤ 1340
  · exact cases1326 i (by omega) hb1326
  by_cases hb1341 : i ≤ 1355
  · exact cases1341 i (by omega) hb1341
  by_cases hb1356 : i ≤ 1370
  · exact cases1356 i (by omega) hb1356
  by_cases hb1371 : i ≤ 1385
  · exact cases1371 i (by omega) hb1371
  by_cases hb1386 : i ≤ 1400
  · exact cases1386 i (by omega) hb1386
  by_cases hb1401 : i ≤ 1415
  · exact cases1401 i (by omega) hb1401
  by_cases hb1416 : i ≤ 1430
  · exact cases1416 i (by omega) hb1416
  by_cases hb1431 : i ≤ 1445
  · exact cases1431 i (by omega) hb1431
  by_cases hb1446 : i ≤ 1460
  · exact cases1446 i (by omega) hb1446
  by_cases hb1461 : i ≤ 1475
  · exact cases1461 i (by omega) hb1461
  exact cases1476 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a230252_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi _
  exact allCases n (by omega) hhi
