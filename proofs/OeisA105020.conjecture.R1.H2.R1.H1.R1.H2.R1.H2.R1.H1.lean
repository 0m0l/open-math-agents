import OMAReductions.R_OeisA105020_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1

-- Explicit witnesses for OeisA105020.conjecture.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.
private abbrev Row (i : ℕ) : Prop :=
  let k := i
  ∃ a b : ℕ, a + b + 2 = 2 * k ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases501 (i : ℕ) (lo : 501 ≤ i) (hi : i ≤ 515) : Row i := by
  interval_cases i
  · exact ⟨0, 1000, by norm_num⟩
  · exact ⟨2, 1000, by norm_num⟩
  · exact ⟨1, 1003, by norm_num⟩
  · exact ⟨0, 1006, by norm_num⟩
  · exact ⟨1, 1007, by norm_num⟩
  · exact ⟨4, 1006, by norm_num⟩
  · exact ⟨5, 1007, by norm_num⟩
  · exact ⟨1, 1013, by norm_num⟩
  · exact ⟨1, 1015, by norm_num⟩
  · exact ⟨1, 1017, by norm_num⟩
  · exact ⟨0, 1020, by norm_num⟩
  · exact ⟨0, 1022, by norm_num⟩
  · exact ⟨2, 1022, by norm_num⟩
  · exact ⟨4, 1022, by norm_num⟩
  · exact ⟨1, 1027, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases516 (i : ℕ) (lo : 516 ≤ i) (hi : i ≤ 530) : Row i := by
  interval_cases i
  · exact ⟨10, 1020, by norm_num⟩
  · exact ⟨0, 1032, by norm_num⟩
  · exact ⟨2, 1032, by norm_num⟩
  · exact ⟨1, 1035, by norm_num⟩
  · exact ⟨6, 1032, by norm_num⟩
  · exact ⟨5, 1035, by norm_num⟩
  · exact ⟨0, 1042, by norm_num⟩
  · exact ⟨1, 1043, by norm_num⟩
  · exact ⟨0, 1046, by norm_num⟩
  · exact ⟨0, 1048, by norm_num⟩
  · exact ⟨0, 1050, by norm_num⟩
  · exact ⟨0, 1052, by norm_num⟩
  · exact ⟨1, 1053, by norm_num⟩
  · exact ⟨4, 1052, by norm_num⟩
  · exact ⟨0, 1058, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases531 (i : ℕ) (lo : 531 ≤ i) (hi : i ≤ 545) : Row i := by
  interval_cases i
  · exact ⟨2, 1058, by norm_num⟩
  · exact ⟨4, 1058, by norm_num⟩
  · exact ⟨1, 1063, by norm_num⟩
  · exact ⟨9, 1057, by norm_num⟩
  · exact ⟨5, 1063, by norm_num⟩
  · exact ⟨12, 1058, by norm_num⟩
  · exact ⟨9, 1063, by norm_num⟩
  · exact ⟨1, 1073, by norm_num⟩
  · exact ⟨24, 1052, by norm_num⟩
  · exact ⟨1, 1077, by norm_num⟩
  · exact ⟨0, 1080, by norm_num⟩
  · exact ⟨2, 1080, by norm_num⟩
  · exact ⟨4, 1080, by norm_num⟩
  · exact ⟨1, 1085, by norm_num⟩
  · exact ⟨11, 1077, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases546 (i : ℕ) (lo : 546 ≤ i) (hi : i ≤ 560) : Row i := by
  interval_cases i
  · exact ⟨0, 1090, by norm_num⟩
  · exact ⟨0, 1092, by norm_num⟩
  · exact ⟨1, 1093, by norm_num⟩
  · exact ⟨1, 1095, by norm_num⟩
  · exact ⟨0, 1098, by norm_num⟩
  · exact ⟨2, 1098, by norm_num⟩
  · exact ⟨4, 1098, by norm_num⟩
  · exact ⟨6, 1098, by norm_num⟩
  · exact ⟨11, 1095, by norm_num⟩
  · exact ⟨0, 1108, by norm_num⟩
  · exact ⟨2, 1108, by norm_num⟩
  · exact ⟨4, 1108, by norm_num⟩
  · exact ⟨1, 1113, by norm_num⟩
  · exact ⟨1, 1115, by norm_num⟩
  · exact ⟨0, 1118, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases561 (i : ℕ) (lo : 561 ≤ i) (hi : i ≤ 575) : Row i := by
  interval_cases i
  · exact ⟨2, 1118, by norm_num⟩
  · exact ⟨1, 1121, by norm_num⟩
  · exact ⟨6, 1118, by norm_num⟩
  · exact ⟨1, 1125, by norm_num⟩
  · exact ⟨0, 1128, by norm_num⟩
  · exact ⟨0, 1130, by norm_num⟩
  · exact ⟨0, 1132, by norm_num⟩
  · exact ⟨2, 1132, by norm_num⟩
  · exact ⟨0, 1136, by norm_num⟩
  · exact ⟨1, 1137, by norm_num⟩
  · exact ⟨4, 1136, by norm_num⟩
  · exact ⟨0, 1142, by norm_num⟩
  · exact ⟨1, 1143, by norm_num⟩
  · exact ⟨4, 1142, by norm_num⟩
  · exact ⟨0, 1148, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases576 (i : ℕ) (lo : 576 ≤ i) (hi : i ≤ 590) : Row i := by
  interval_cases i
  · exact ⟨0, 1150, by norm_num⟩
  · exact ⟨1, 1151, by norm_num⟩
  · exact ⟨4, 1150, by norm_num⟩
  · exact ⟨0, 1156, by norm_num⟩
  · exact ⟨0, 1158, by norm_num⟩
  · exact ⟨0, 1160, by norm_num⟩
  · exact ⟨0, 1162, by norm_num⟩
  · exact ⟨2, 1162, by norm_num⟩
  · exact ⟨1, 1165, by norm_num⟩
  · exact ⟨0, 1168, by norm_num⟩
  · exact ⟨2, 1168, by norm_num⟩
  · exact ⟨0, 1172, by norm_num⟩
  · exact ⟨2, 1172, by norm_num⟩
  · exact ⟨4, 1172, by norm_num⟩
  · exact ⟨0, 1178, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases591 (i : ℕ) (lo : 591 ≤ i) (hi : i ≤ 605) : Row i := by
  interval_cases i
  · exact ⟨2, 1178, by norm_num⟩
  · exact ⟨0, 1182, by norm_num⟩
  · exact ⟨1, 1183, by norm_num⟩
  · exact ⟨0, 1186, by norm_num⟩
  · exact ⟨2, 1186, by norm_num⟩
  · exact ⟨0, 1190, by norm_num⟩
  · exact ⟨2, 1190, by norm_num⟩
  · exact ⟨4, 1190, by norm_num⟩
  · exact ⟨0, 1196, by norm_num⟩
  · exact ⟨1, 1197, by norm_num⟩
  · exact ⟨0, 1200, by norm_num⟩
  · exact ⟨2, 1200, by norm_num⟩
  · exact ⟨1, 1203, by norm_num⟩
  · exact ⟨0, 1206, by norm_num⟩
  · exact ⟨1, 1207, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases606 (i : ℕ) (lo : 606 ≤ i) (hi : i ≤ 620) : Row i := by
  interval_cases i
  · exact ⟨4, 1206, by norm_num⟩
  · exact ⟨0, 1212, by norm_num⟩
  · exact ⟨2, 1212, by norm_num⟩
  · exact ⟨0, 1216, by norm_num⟩
  · exact ⟨2, 1216, by norm_num⟩
  · exact ⟨0, 1220, by norm_num⟩
  · exact ⟨2, 1220, by norm_num⟩
  · exact ⟨1, 1223, by norm_num⟩
  · exact ⟨6, 1220, by norm_num⟩
  · exact ⟨5, 1223, by norm_num⟩
  · exact ⟨10, 1220, by norm_num⟩
  · exact ⟨9, 1223, by norm_num⟩
  · exact ⟨11, 1223, by norm_num⟩
  · exact ⟨16, 1220, by norm_num⟩
  · exact ⟨1, 1237, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases621 (i : ℕ) (lo : 621 ≤ i) (hi : i ≤ 635) : Row i := by
  interval_cases i
  · exact ⟨0, 1240, by norm_num⟩
  · exact ⟨1, 1241, by norm_num⟩
  · exact ⟨4, 1240, by norm_num⟩
  · exact ⟨0, 1246, by norm_num⟩
  · exact ⟨0, 1248, by norm_num⟩
  · exact ⟨2, 1248, by norm_num⟩
  · exact ⟨0, 1252, by norm_num⟩
  · exact ⟨1, 1253, by norm_num⟩
  · exact ⟨0, 1256, by norm_num⟩
  · exact ⟨0, 1258, by norm_num⟩
  · exact ⟨2, 1258, by norm_num⟩
  · exact ⟨0, 1262, by norm_num⟩
  · exact ⟨1, 1263, by norm_num⟩
  · exact ⟨0, 1266, by norm_num⟩
  · exact ⟨2, 1266, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases636 (i : ℕ) (lo : 636 ≤ i) (hi : i ≤ 650) : Row i := by
  interval_cases i
  · exact ⟨4, 1266, by norm_num⟩
  · exact ⟨0, 1272, by norm_num⟩
  · exact ⟨1, 1273, by norm_num⟩
  · exact ⟨4, 1272, by norm_num⟩
  · exact ⟨1, 1277, by norm_num⟩
  · exact ⟨0, 1280, by norm_num⟩
  · exact ⟨0, 1282, by norm_num⟩
  · exact ⟨2, 1282, by norm_num⟩
  · exact ⟨0, 1286, by norm_num⟩
  · exact ⟨2, 1286, by norm_num⟩
  · exact ⟨4, 1286, by norm_num⟩
  · exact ⟨1, 1291, by norm_num⟩
  · exact ⟨12, 1282, by norm_num⟩
  · exact ⟨5, 1291, by norm_num⟩
  · exact ⟨1, 1297, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases651 (i : ℕ) (lo : 651 ≤ i) (hi : i ≤ 665) : Row i := by
  interval_cases i
  · exact ⟨9, 1291, by norm_num⟩
  · exact ⟨0, 1302, by norm_num⟩
  · exact ⟨1, 1303, by norm_num⟩
  · exact ⟨1, 1305, by norm_num⟩
  · exact ⟨1, 1307, by norm_num⟩
  · exact ⟨5, 1305, by norm_num⟩
  · exact ⟨0, 1312, by norm_num⟩
  · exact ⟨2, 1312, by norm_num⟩
  · exact ⟨0, 1316, by norm_num⟩
  · exact ⟨0, 1318, by norm_num⟩
  · exact ⟨2, 1318, by norm_num⟩
  · exact ⟨1, 1321, by norm_num⟩
  · exact ⟨1, 1323, by norm_num⟩
  · exact ⟨5, 1321, by norm_num⟩
  · exact ⟨5, 1323, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases666 (i : ℕ) (lo : 666 ≤ i) (hi : i ≤ 680) : Row i := by
  interval_cases i
  · exact ⟨9, 1321, by norm_num⟩
  · exact ⟨9, 1323, by norm_num⟩
  · exact ⟨1, 1333, by norm_num⟩
  · exact ⟨15, 1321, by norm_num⟩
  · exact ⟨0, 1338, by norm_num⟩
  · exact ⟨2, 1338, by norm_num⟩
  · exact ⟨4, 1338, by norm_num⟩
  · exact ⟨1, 1343, by norm_num⟩
  · exact ⟨0, 1346, by norm_num⟩
  · exact ⟨1, 1347, by norm_num⟩
  · exact ⟨0, 1350, by norm_num⟩
  · exact ⟨0, 1352, by norm_num⟩
  · exact ⟨2, 1352, by norm_num⟩
  · exact ⟨0, 1356, by norm_num⟩
  · exact ⟨2, 1356, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases681 (i : ℕ) (lo : 681 ≤ i) (hi : i ≤ 695) : Row i := by
  interval_cases i
  · exact ⟨0, 1360, by norm_num⟩
  · exact ⟨2, 1360, by norm_num⟩
  · exact ⟨4, 1360, by norm_num⟩
  · exact ⟨6, 1360, by norm_num⟩
  · exact ⟨0, 1368, by norm_num⟩
  · exact ⟨0, 1370, by norm_num⟩
  · exact ⟨0, 1372, by norm_num⟩
  · exact ⟨2, 1372, by norm_num⟩
  · exact ⟨4, 1372, by norm_num⟩
  · exact ⟨1, 1377, by norm_num⟩
  · exact ⟨0, 1380, by norm_num⟩
  · exact ⟨1, 1381, by norm_num⟩
  · exact ⟨4, 1380, by norm_num⟩
  · exact ⟨5, 1381, by norm_num⟩
  · exact ⟨11, 1377, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases696 (i : ℕ) (lo : 696 ≤ i) (hi : i ≤ 710) : Row i := by
  interval_cases i
  · exact ⟨9, 1381, by norm_num⟩
  · exact ⟨0, 1392, by norm_num⟩
  · exact ⟨1, 1393, by norm_num⟩
  · exact ⟨0, 1396, by norm_num⟩
  · exact ⟨2, 1396, by norm_num⟩
  · exact ⟨4, 1396, by norm_num⟩
  · exact ⟨0, 1402, by norm_num⟩
  · exact ⟨1, 1403, by norm_num⟩
  · exact ⟨0, 1406, by norm_num⟩
  · exact ⟨2, 1406, by norm_num⟩
  · exact ⟨4, 1406, by norm_num⟩
  · exact ⟨6, 1406, by norm_num⟩
  · exact ⟨11, 1403, by norm_num⟩
  · exact ⟨1, 1415, by norm_num⟩
  · exact ⟨1, 1417, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases711 (i : ℕ) (lo : 711 ≤ i) (hi : i ≤ 725) : Row i := by
  interval_cases i
  · exact ⟨5, 1415, by norm_num⟩
  · exact ⟨0, 1422, by norm_num⟩
  · exact ⟨2, 1422, by norm_num⟩
  · exact ⟨4, 1422, by norm_num⟩
  · exact ⟨1, 1427, by norm_num⟩
  · exact ⟨9, 1421, by norm_num⟩
  · exact ⟨1, 1431, by norm_num⟩
  · exact ⟨1, 1433, by norm_num⟩
  · exact ⟨0, 1436, by norm_num⟩
  · exact ⟨2, 1436, by norm_num⟩
  · exact ⟨4, 1436, by norm_num⟩
  · exact ⟨0, 1442, by norm_num⟩
  · exact ⟨1, 1443, by norm_num⟩
  · exact ⟨1, 1445, by norm_num⟩
  · exact ⟨0, 1448, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases726 (i : ℕ) (lo : 726 ≤ i) (hi : i ≤ 740) : Row i := by
  interval_cases i
  · exact ⟨2, 1448, by norm_num⟩
  · exact ⟨4, 1448, by norm_num⟩
  · exact ⟨6, 1448, by norm_num⟩
  · exact ⟨0, 1456, by norm_num⟩
  · exact ⟨1, 1457, by norm_num⟩
  · exact ⟨4, 1456, by norm_num⟩
  · exact ⟨0, 1462, by norm_num⟩
  · exact ⟨2, 1462, by norm_num⟩
  · exact ⟨0, 1466, by norm_num⟩
  · exact ⟨0, 1468, by norm_num⟩
  · exact ⟨0, 1470, by norm_num⟩
  · exact ⟨1, 1471, by norm_num⟩
  · exact ⟨1, 1473, by norm_num⟩
  · exact ⟨0, 1476, by norm_num⟩
  · exact ⟨2, 1476, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases741 (i : ℕ) (lo : 741 ≤ i) (hi : i ≤ 755) : Row i := by
  interval_cases i
  · exact ⟨4, 1476, by norm_num⟩
  · exact ⟨6, 1476, by norm_num⟩
  · exact ⟨9, 1475, by norm_num⟩
  · exact ⟨10, 1476, by norm_num⟩
  · exact ⟨1, 1487, by norm_num⟩
  · exact ⟨0, 1490, by norm_num⟩
  · exact ⟨0, 1492, by norm_num⟩
  · exact ⟨1, 1493, by norm_num⟩
  · exact ⟨4, 1492, by norm_num⟩
  · exact ⟨0, 1498, by norm_num⟩
  · exact ⟨0, 1500, by norm_num⟩
  · exact ⟨2, 1500, by norm_num⟩
  · exact ⟨1, 1503, by norm_num⟩
  · exact ⟨1, 1505, by norm_num⟩
  · exact ⟨0, 1508, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases756 (i : ℕ) (lo : 756 ≤ i) (hi : i ≤ 770) : Row i := by
  interval_cases i
  · exact ⟨2, 1508, by norm_num⟩
  · exact ⟨4, 1508, by norm_num⟩
  · exact ⟨6, 1508, by norm_num⟩
  · exact ⟨11, 1505, by norm_num⟩
  · exact ⟨10, 1508, by norm_num⟩
  · exact ⟨12, 1508, by norm_num⟩
  · exact ⟨1, 1521, by norm_num⟩
  · exact ⟨16, 1508, by norm_num⟩
  · exact ⟨1, 1525, by norm_num⟩
  · exact ⟨1, 1527, by norm_num⟩
  · exact ⟨5, 1525, by norm_num⟩
  · exact ⟨0, 1532, by norm_num⟩
  · exact ⟨1, 1533, by norm_num⟩
  · exact ⟨0, 1536, by norm_num⟩
  · exact ⟨0, 1538, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases771 (i : ℕ) (lo : 771 ≤ i) (hi : i ≤ 785) : Row i := by
  interval_cases i
  · exact ⟨2, 1538, by norm_num⟩
  · exact ⟨1, 1541, by norm_num⟩
  · exact ⟨6, 1538, by norm_num⟩
  · exact ⟨1, 1545, by norm_num⟩
  · exact ⟨1, 1547, by norm_num⟩
  · exact ⟨0, 1550, by norm_num⟩
  · exact ⟨0, 1552, by norm_num⟩
  · exact ⟨2, 1552, by norm_num⟩
  · exact ⟨1, 1555, by norm_num⟩
  · exact ⟨6, 1552, by norm_num⟩
  · exact ⟨0, 1560, by norm_num⟩
  · exact ⟨1, 1561, by norm_num⟩
  · exact ⟨4, 1560, by norm_num⟩
  · exact ⟨5, 1561, by norm_num⟩
  · exact ⟨0, 1568, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases786 (i : ℕ) (lo : 786 ≤ i) (hi : i ≤ 800) : Row i := by
  interval_cases i
  · exact ⟨0, 1570, by norm_num⟩
  · exact ⟨1, 1571, by norm_num⟩
  · exact ⟨4, 1570, by norm_num⟩
  · exact ⟨0, 1576, by norm_num⟩
  · exact ⟨0, 1578, by norm_num⟩
  · exact ⟨0, 1580, by norm_num⟩
  · exact ⟨1, 1581, by norm_num⟩
  · exact ⟨4, 1580, by norm_num⟩
  · exact ⟨1, 1585, by norm_num⟩
  · exact ⟨0, 1588, by norm_num⟩
  · exact ⟨0, 1590, by norm_num⟩
  · exact ⟨2, 1590, by norm_num⟩
  · exact ⟨4, 1590, by norm_num⟩
  · exact ⟨0, 1596, by norm_num⟩
  · exact ⟨2, 1596, by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 501 ≤ i) (hi : i ≤ 800) : Row i := by
  by_cases hb501 : i ≤ 515
  · exact cases501 i (by omega) hb501
  by_cases hb516 : i ≤ 530
  · exact cases516 i (by omega) hb516
  by_cases hb531 : i ≤ 545
  · exact cases531 i (by omega) hb531
  by_cases hb546 : i ≤ 560
  · exact cases546 i (by omega) hb546
  by_cases hb561 : i ≤ 575
  · exact cases561 i (by omega) hb561
  by_cases hb576 : i ≤ 590
  · exact cases576 i (by omega) hb576
  by_cases hb591 : i ≤ 605
  · exact cases591 i (by omega) hb591
  by_cases hb606 : i ≤ 620
  · exact cases606 i (by omega) hb606
  by_cases hb621 : i ≤ 635
  · exact cases621 i (by omega) hb621
  by_cases hb636 : i ≤ 650
  · exact cases636 i (by omega) hb636
  by_cases hb651 : i ≤ 665
  · exact cases651 i (by omega) hb651
  by_cases hb666 : i ≤ 680
  · exact cases666 i (by omega) hb666
  by_cases hb681 : i ≤ 695
  · exact cases681 i (by omega) hb681
  by_cases hb696 : i ≤ 710
  · exact cases696 i (by omega) hb696
  by_cases hb711 : i ≤ 725
  · exact cases711 i (by omega) hb711
  by_cases hb726 : i ≤ 740
  · exact cases726 i (by omega) hb726
  by_cases hb741 : i ≤ 755
  · exact cases741 i (by omega) hb741
  by_cases hb756 : i ≤ 770
  · exact cases756 i (by omega) hb756
  by_cases hb771 : i ≤ 785
  · exact cases771 i (by omega) hb771
  exact cases786 i (by omega) hi

theorem OMA.solution : OMA.R_OeisA105020_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n hl hu h0
  exact allCases n (by omega) hu
