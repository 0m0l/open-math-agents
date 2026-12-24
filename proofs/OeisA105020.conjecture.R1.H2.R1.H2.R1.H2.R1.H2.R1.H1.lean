import OMAReductions.R_OeisA105020_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Explicit witnesses for OeisA105020.conjecture.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.
private abbrev Row (i : ℕ) : Prop :=
  let k := i
  ∃ a b : ℕ, a + b + 2 = 2 * k ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases501 (i : ℕ) (lo : 501 ≤ i) (hi : i ≤ 515) : Row i := by
  interval_cases i
  · exact ⟨0, 1000, by norm_num⟩
  · exact ⟨2, 1000, by norm_num⟩
  · exact ⟨4, 1000, by norm_num⟩
  · exact ⟨0, 1006, by norm_num⟩
  · exact ⟨2, 1006, by norm_num⟩
  · exact ⟨0, 1010, by norm_num⟩
  · exact ⟨0, 1012, by norm_num⟩
  · exact ⟨0, 1014, by norm_num⟩
  · exact ⟨2, 1014, by norm_num⟩
  · exact ⟨4, 1014, by norm_num⟩
  · exact ⟨1, 1019, by norm_num⟩
  · exact ⟨1, 1021, by norm_num⟩
  · exact ⟨0, 1024, by norm_num⟩
  · exact ⟨0, 1026, by norm_num⟩
  · exact ⟨2, 1026, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases516 (i : ℕ) (lo : 516 ≤ i) (hi : i ≤ 530) : Row i := by
  interval_cases i
  · exact ⟨4, 1026, by norm_num⟩
  · exact ⟨0, 1032, by norm_num⟩
  · exact ⟨0, 1034, by norm_num⟩
  · exact ⟨1, 1035, by norm_num⟩
  · exact ⟨1, 1037, by norm_num⟩
  · exact ⟨0, 1040, by norm_num⟩
  · exact ⟨2, 1040, by norm_num⟩
  · exact ⟨0, 1044, by norm_num⟩
  · exact ⟨1, 1045, by norm_num⟩
  · exact ⟨4, 1044, by norm_num⟩
  · exact ⟨1, 1049, by norm_num⟩
  · exact ⟨12, 1040, by norm_num⟩
  · exact ⟨5, 1049, by norm_num⟩
  · exact ⟨0, 1056, by norm_num⟩
  · exact ⟨2, 1056, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases531 (i : ℕ) (lo : 531 ≤ i) (hi : i ≤ 545) : Row i := by
  interval_cases i
  · exact ⟨0, 1060, by norm_num⟩
  · exact ⟨0, 1062, by norm_num⟩
  · exact ⟨2, 1062, by norm_num⟩
  · exact ⟨1, 1065, by norm_num⟩
  · exact ⟨6, 1062, by norm_num⟩
  · exact ⟨0, 1070, by norm_num⟩
  · exact ⟨2, 1070, by norm_num⟩
  · exact ⟨0, 1074, by norm_num⟩
  · exact ⟨2, 1074, by norm_num⟩
  · exact ⟨1, 1077, by norm_num⟩
  · exact ⟨1, 1079, by norm_num⟩
  · exact ⟨5, 1077, by norm_num⟩
  · exact ⟨5, 1079, by norm_num⟩
  · exact ⟨9, 1077, by norm_num⟩
  · exact ⟨1, 1087, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases546 (i : ℕ) (lo : 546 ≤ i) (hi : i ≤ 560) : Row i := by
  interval_cases i
  · exact ⟨0, 1090, by norm_num⟩
  · exact ⟨1, 1091, by norm_num⟩
  · exact ⟨0, 1094, by norm_num⟩
  · exact ⟨1, 1095, by norm_num⟩
  · exact ⟨4, 1094, by norm_num⟩
  · exact ⟨0, 1100, by norm_num⟩
  · exact ⟨0, 1102, by norm_num⟩
  · exact ⟨2, 1102, by norm_num⟩
  · exact ⟨1, 1105, by norm_num⟩
  · exact ⟨6, 1102, by norm_num⟩
  · exact ⟨1, 1109, by norm_num⟩
  · exact ⟨0, 1112, by norm_num⟩
  · exact ⟨0, 1114, by norm_num⟩
  · exact ⟨0, 1116, by norm_num⟩
  · exact ⟨1, 1117, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases561 (i : ℕ) (lo : 561 ≤ i) (hi : i ≤ 575) : Row i := by
  interval_cases i
  · exact ⟨4, 1116, by norm_num⟩
  · exact ⟨1, 1121, by norm_num⟩
  · exact ⟨10, 1114, by norm_num⟩
  · exact ⟨0, 1126, by norm_num⟩
  · exact ⟨2, 1126, by norm_num⟩
  · exact ⟨1, 1129, by norm_num⟩
  · exact ⟨1, 1131, by norm_num⟩
  · exact ⟨5, 1129, by norm_num⟩
  · exact ⟨0, 1136, by norm_num⟩
  · exact ⟨1, 1137, by norm_num⟩
  · exact ⟨1, 1139, by norm_num⟩
  · exact ⟨5, 1137, by norm_num⟩
  · exact ⟨0, 1144, by norm_num⟩
  · exact ⟨0, 1146, by norm_num⟩
  · exact ⟨2, 1146, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases576 (i : ℕ) (lo : 576 ≤ i) (hi : i ≤ 590) : Row i := by
  interval_cases i
  · exact ⟨0, 1150, by norm_num⟩
  · exact ⟨2, 1150, by norm_num⟩
  · exact ⟨4, 1150, by norm_num⟩
  · exact ⟨6, 1150, by norm_num⟩
  · exact ⟨1, 1157, by norm_num⟩
  · exact ⟨0, 1160, by norm_num⟩
  · exact ⟨2, 1160, by norm_num⟩
  · exact ⟨0, 1164, by norm_num⟩
  · exact ⟨1, 1165, by norm_num⟩
  · exact ⟨4, 1164, by norm_num⟩
  · exact ⟨0, 1170, by norm_num⟩
  · exact ⟨0, 1172, by norm_num⟩
  · exact ⟨2, 1172, by norm_num⟩
  · exact ⟨1, 1175, by norm_num⟩
  · exact ⟨1, 1177, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases591 (i : ℕ) (lo : 591 ≤ i) (hi : i ≤ 605) : Row i := by
  interval_cases i
  · exact ⟨5, 1175, by norm_num⟩
  · exact ⟨5, 1177, by norm_num⟩
  · exact ⟨9, 1175, by norm_num⟩
  · exact ⟨9, 1177, by norm_num⟩
  · exact ⟨1, 1187, by norm_num⟩
  · exact ⟨15, 1175, by norm_num⟩
  · exact ⟨0, 1192, by norm_num⟩
  · exact ⟨2, 1192, by norm_num⟩
  · exact ⟨1, 1195, by norm_num⟩
  · exact ⟨6, 1192, by norm_num⟩
  · exact ⟨0, 1200, by norm_num⟩
  · exact ⟨0, 1202, by norm_num⟩
  · exact ⟨2, 1202, by norm_num⟩
  · exact ⟨0, 1206, by norm_num⟩
  · exact ⟨2, 1206, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases606 (i : ℕ) (lo : 606 ≤ i) (hi : i ≤ 620) : Row i := by
  interval_cases i
  · exact ⟨4, 1206, by norm_num⟩
  · exact ⟨6, 1206, by norm_num⟩
  · exact ⟨9, 1205, by norm_num⟩
  · exact ⟨1, 1215, by norm_num⟩
  · exact ⟨1, 1217, by norm_num⟩
  · exact ⟨1, 1219, by norm_num⟩
  · exact ⟨1, 1221, by norm_num⟩
  · exact ⟨0, 1224, by norm_num⟩
  · exact ⟨2, 1224, by norm_num⟩
  · exact ⟨1, 1227, by norm_num⟩
  · exact ⟨6, 1224, by norm_num⟩
  · exact ⟨1, 1231, by norm_num⟩
  · exact ⟨0, 1234, by norm_num⟩
  · exact ⟨1, 1235, by norm_num⟩
  · exact ⟨4, 1234, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases621 (i : ℕ) (lo : 621 ≤ i) (hi : i ≤ 635) : Row i := by
  interval_cases i
  · exact ⟨5, 1235, by norm_num⟩
  · exact ⟨0, 1242, by norm_num⟩
  · exact ⟨2, 1242, by norm_num⟩
  · exact ⟨1, 1245, by norm_num⟩
  · exact ⟨1, 1247, by norm_num⟩
  · exact ⟨0, 1250, by norm_num⟩
  · exact ⟨2, 1250, by norm_num⟩
  · exact ⟨4, 1250, by norm_num⟩
  · exact ⟨1, 1255, by norm_num⟩
  · exact ⟨1, 1257, by norm_num⟩
  · exact ⟨1, 1259, by norm_num⟩
  · exact ⟨1, 1261, by norm_num⟩
  · exact ⟨0, 1264, by norm_num⟩
  · exact ⟨0, 1266, by norm_num⟩
  · exact ⟨2, 1266, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases636 (i : ℕ) (lo : 636 ≤ i) (hi : i ≤ 650) : Row i := by
  interval_cases i
  · exact ⟨1, 1269, by norm_num⟩
  · exact ⟨0, 1272, by norm_num⟩
  · exact ⟨2, 1272, by norm_num⟩
  · exact ⟨4, 1272, by norm_num⟩
  · exact ⟨1, 1277, by norm_num⟩
  · exact ⟨0, 1280, by norm_num⟩
  · exact ⟨0, 1282, by norm_num⟩
  · exact ⟨2, 1282, by norm_num⟩
  · exact ⟨0, 1286, by norm_num⟩
  · exact ⟨2, 1286, by norm_num⟩
  · exact ⟨1, 1289, by norm_num⟩
  · exact ⟨0, 1292, by norm_num⟩
  · exact ⟨2, 1292, by norm_num⟩
  · exact ⟨4, 1292, by norm_num⟩
  · exact ⟨1, 1297, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases651 (i : ℕ) (lo : 651 ≤ i) (hi : i ≤ 665) : Row i := by
  interval_cases i
  · exact ⟨9, 1291, by norm_num⟩
  · exact ⟨5, 1297, by norm_num⟩
  · exact ⟨12, 1292, by norm_num⟩
  · exact ⟨9, 1297, by norm_num⟩
  · exact ⟨11, 1297, by norm_num⟩
  · exact ⟨0, 1310, by norm_num⟩
  · exact ⟨0, 1312, by norm_num⟩
  · exact ⟨2, 1312, by norm_num⟩
  · exact ⟨4, 1312, by norm_num⟩
  · exact ⟨6, 1312, by norm_num⟩
  · exact ⟨0, 1320, by norm_num⟩
  · exact ⟨1, 1321, by norm_num⟩
  · exact ⟨0, 1324, by norm_num⟩
  · exact ⟨0, 1326, by norm_num⟩
  · exact ⟨2, 1326, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases666 (i : ℕ) (lo : 666 ≤ i) (hi : i ≤ 680) : Row i := by
  interval_cases i
  · exact ⟨4, 1326, by norm_num⟩
  · exact ⟨1, 1331, by norm_num⟩
  · exact ⟨0, 1334, by norm_num⟩
  · exact ⟨1, 1335, by norm_num⟩
  · exact ⟨4, 1334, by norm_num⟩
  · exact ⟨5, 1335, by norm_num⟩
  · exact ⟨0, 1342, by norm_num⟩
  · exact ⟨2, 1342, by norm_num⟩
  · exact ⟨4, 1342, by norm_num⟩
  · exact ⟨1, 1347, by norm_num⟩
  · exact ⟨1, 1349, by norm_num⟩
  · exact ⟨5, 1347, by norm_num⟩
  · exact ⟨5, 1349, by norm_num⟩
  · exact ⟨9, 1347, by norm_num⟩
  · exact ⟨9, 1349, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases681 (i : ℕ) (lo : 681 ≤ i) (hi : i ≤ 695) : Row i := by
  interval_cases i
  · exact ⟨0, 1360, by norm_num⟩
  · exact ⟨0, 1362, by norm_num⟩
  · exact ⟨0, 1364, by norm_num⟩
  · exact ⟨2, 1364, by norm_num⟩
  · exact ⟨1, 1367, by norm_num⟩
  · exact ⟨1, 1369, by norm_num⟩
  · exact ⟨1, 1371, by norm_num⟩
  · exact ⟨5, 1369, by norm_num⟩
  · exact ⟨0, 1376, by norm_num⟩
  · exact ⟨1, 1377, by norm_num⟩
  · exact ⟨0, 1380, by norm_num⟩
  · exact ⟨1, 1381, by norm_num⟩
  · exact ⟨0, 1384, by norm_num⟩
  · exact ⟨1, 1385, by norm_num⟩
  · exact ⟨1, 1387, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases696 (i : ℕ) (lo : 696 ≤ i) (hi : i ≤ 710) : Row i := by
  interval_cases i
  · exact ⟨5, 1385, by norm_num⟩
  · exact ⟨1, 1391, by norm_num⟩
  · exact ⟨9, 1385, by norm_num⟩
  · exact ⟨1, 1395, by norm_num⟩
  · exact ⟨1, 1397, by norm_num⟩
  · exact ⟨5, 1395, by norm_num⟩
  · exact ⟨0, 1402, by norm_num⟩
  · exact ⟨0, 1404, by norm_num⟩
  · exact ⟨0, 1406, by norm_num⟩
  · exact ⟨2, 1406, by norm_num⟩
  · exact ⟨0, 1410, by norm_num⟩
  · exact ⟨2, 1410, by norm_num⟩
  · exact ⟨4, 1410, by norm_num⟩
  · exact ⟨6, 1410, by norm_num⟩
  · exact ⟨9, 1409, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases711 (i : ℕ) (lo : 711 ≤ i) (hi : i ≤ 725) : Row i := by
  interval_cases i
  · exact ⟨0, 1420, by norm_num⟩
  · exact ⟨0, 1422, by norm_num⟩
  · exact ⟨2, 1422, by norm_num⟩
  · exact ⟨0, 1426, by norm_num⟩
  · exact ⟨2, 1426, by norm_num⟩
  · exact ⟨1, 1429, by norm_num⟩
  · exact ⟨0, 1432, by norm_num⟩
  · exact ⟨2, 1432, by norm_num⟩
  · exact ⟨0, 1436, by norm_num⟩
  · exact ⟨1, 1437, by norm_num⟩
  · exact ⟨0, 1440, by norm_num⟩
  · exact ⟨2, 1440, by norm_num⟩
  · exact ⟨4, 1440, by norm_num⟩
  · exact ⟨1, 1445, by norm_num⟩
  · exact ⟨1, 1447, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases726 (i : ℕ) (lo : 726 ≤ i) (hi : i ≤ 740) : Row i := by
  interval_cases i
  · exact ⟨0, 1450, by norm_num⟩
  · exact ⟨0, 1452, by norm_num⟩
  · exact ⟨0, 1454, by norm_num⟩
  · exact ⟨1, 1455, by norm_num⟩
  · exact ⟨4, 1454, by norm_num⟩
  · exact ⟨1, 1459, by norm_num⟩
  · exact ⟨0, 1462, by norm_num⟩
  · exact ⟨2, 1462, by norm_num⟩
  · exact ⟨0, 1466, by norm_num⟩
  · exact ⟨2, 1466, by norm_num⟩
  · exact ⟨1, 1469, by norm_num⟩
  · exact ⟨0, 1472, by norm_num⟩
  · exact ⟨2, 1472, by norm_num⟩
  · exact ⟨0, 1476, by norm_num⟩
  · exact ⟨2, 1476, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases741 (i : ℕ) (lo : 741 ≤ i) (hi : i ≤ 755) : Row i := by
  interval_cases i
  · exact ⟨0, 1480, by norm_num⟩
  · exact ⟨1, 1481, by norm_num⟩
  · exact ⟨4, 1480, by norm_num⟩
  · exact ⟨0, 1486, by norm_num⟩
  · exact ⟨1, 1487, by norm_num⟩
  · exact ⟨1, 1489, by norm_num⟩
  · exact ⟨5, 1487, by norm_num⟩
  · exact ⟨0, 1494, by norm_num⟩
  · exact ⟨2, 1494, by norm_num⟩
  · exact ⟨4, 1494, by norm_num⟩
  · exact ⟨0, 1500, by norm_num⟩
  · exact ⟨1, 1501, by norm_num⟩
  · exact ⟨4, 1500, by norm_num⟩
  · exact ⟨0, 1506, by norm_num⟩
  · exact ⟨1, 1507, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases756 (i : ℕ) (lo : 756 ≤ i) (hi : i ≤ 770) : Row i := by
  interval_cases i
  · exact ⟨0, 1510, by norm_num⟩
  · exact ⟨2, 1510, by norm_num⟩
  · exact ⟨0, 1514, by norm_num⟩
  · exact ⟨0, 1516, by norm_num⟩
  · exact ⟨1, 1517, by norm_num⟩
  · exact ⟨0, 1520, by norm_num⟩
  · exact ⟨1, 1521, by norm_num⟩
  · exact ⟨0, 1524, by norm_num⟩
  · exact ⟨1, 1525, by norm_num⟩
  · exact ⟨4, 1524, by norm_num⟩
  · exact ⟨0, 1530, by norm_num⟩
  · exact ⟨0, 1532, by norm_num⟩
  · exact ⟨2, 1532, by norm_num⟩
  · exact ⟨4, 1532, by norm_num⟩
  · exact ⟨6, 1532, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases771 (i : ℕ) (lo : 771 ≤ i) (hi : i ≤ 785) : Row i := by
  interval_cases i
  · exact ⟨1, 1539, by norm_num⟩
  · exact ⟨10, 1532, by norm_num⟩
  · exact ⟨5, 1539, by norm_num⟩
  · exact ⟨0, 1546, by norm_num⟩
  · exact ⟨2, 1546, by norm_num⟩
  · exact ⟨4, 1546, by norm_num⟩
  · exact ⟨0, 1552, by norm_num⟩
  · exact ⟨2, 1552, by norm_num⟩
  · exact ⟨0, 1556, by norm_num⟩
  · exact ⟨1, 1557, by norm_num⟩
  · exact ⟨4, 1556, by norm_num⟩
  · exact ⟨5, 1557, by norm_num⟩
  · exact ⟨0, 1564, by norm_num⟩
  · exact ⟨0, 1566, by norm_num⟩
  · exact ⟨2, 1566, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases786 (i : ℕ) (lo : 786 ≤ i) (hi : i ≤ 800) : Row i := by
  interval_cases i
  · exact ⟨1, 1569, by norm_num⟩
  · exact ⟨0, 1572, by norm_num⟩
  · exact ⟨2, 1572, by norm_num⟩
  · exact ⟨0, 1576, by norm_num⟩
  · exact ⟨2, 1576, by norm_num⟩
  · exact ⟨4, 1576, by norm_num⟩
  · exact ⟨6, 1576, by norm_num⟩
  · exact ⟨0, 1584, by norm_num⟩
  · exact ⟨2, 1584, by norm_num⟩
  · exact ⟨4, 1584, by norm_num⟩
  · exact ⟨0, 1590, by norm_num⟩
  · exact ⟨2, 1590, by norm_num⟩
  · exact ⟨4, 1590, by norm_num⟩
  · exact ⟨6, 1590, by norm_num⟩
  · exact ⟨22, 1576, by norm_num⟩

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

theorem OMA.solution : OMA.R_OeisA105020_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hl hu h0 h1
  exact allCases n (by omega) hu
