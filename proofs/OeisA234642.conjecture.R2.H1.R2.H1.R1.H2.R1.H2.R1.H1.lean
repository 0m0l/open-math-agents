import OMAReductions.R_OeisA234642_conjecture_R2_H1_R2_H1_R1_H2_R1_H2_R1

-- Explicit witnesses for OeisA234642.conjecture.R2.H1.R2.H1.R1.H2.R1.H2.R1.H1.
private abbrev Row (i : ℕ) : Prop :=
  let t := i
  ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * t

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases501 (i : ℕ) (lo : 501 ≤ i) (hi : i ≤ 515) : Row i := by
  interval_cases i
  · exact ⟨5, 997, by norm_num⟩
  · exact ⟨7, 997, by norm_num⟩
  · exact ⟨23, 983, by norm_num⟩
  · exact ⟨11, 997, by norm_num⟩
  · exact ⟨13, 997, by norm_num⟩
  · exact ⟨3, 1009, by norm_num⟩
  · exact ⟨5, 1009, by norm_num⟩
  · exact ⟨3, 1013, by norm_num⟩
  · exact ⟨5, 1013, by norm_num⟩
  · exact ⟨7, 1013, by norm_num⟩
  · exact ⟨3, 1019, by norm_num⟩
  · exact ⟨3, 1021, by norm_num⟩
  · exact ⟨5, 1021, by norm_num⟩
  · exact ⟨7, 1021, by norm_num⟩
  · exact ⟨11, 1019, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases516 (i : ℕ) (lo : 516 ≤ i) (hi : i ≤ 530) : Row i := by
  interval_cases i
  · exact ⟨11, 1021, by norm_num⟩
  · exact ⟨3, 1031, by norm_num⟩
  · exact ⟨3, 1033, by norm_num⟩
  · exact ⟨5, 1033, by norm_num⟩
  · exact ⟨7, 1033, by norm_num⟩
  · exact ⟨3, 1039, by norm_num⟩
  · exact ⟨5, 1039, by norm_num⟩
  · exact ⟨7, 1039, by norm_num⟩
  · exact ⟨17, 1031, by norm_num⟩
  · exact ⟨11, 1039, by norm_num⟩
  · exact ⟨3, 1049, by norm_num⟩
  · exact ⟨3, 1051, by norm_num⟩
  · exact ⟨5, 1051, by norm_num⟩
  · exact ⟨7, 1051, by norm_num⟩
  · exact ⟨11, 1049, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases531 (i : ℕ) (lo : 531 ≤ i) (hi : i ≤ 545) : Row i := by
  interval_cases i
  · exact ⟨11, 1051, by norm_num⟩
  · exact ⟨3, 1061, by norm_num⟩
  · exact ⟨3, 1063, by norm_num⟩
  · exact ⟨5, 1063, by norm_num⟩
  · exact ⟨7, 1063, by norm_num⟩
  · exact ⟨3, 1069, by norm_num⟩
  · exact ⟨5, 1069, by norm_num⟩
  · exact ⟨7, 1069, by norm_num⟩
  · exact ⟨17, 1061, by norm_num⟩
  · exact ⟨11, 1069, by norm_num⟩
  · exact ⟨13, 1069, by norm_num⟩
  · exact ⟨23, 1061, by norm_num⟩
  · exact ⟨17, 1069, by norm_num⟩
  · exact ⟨19, 1069, by norm_num⟩
  · exact ⟨3, 1087, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases546 (i : ℕ) (lo : 546 ≤ i) (hi : i ≤ 560) : Row i := by
  interval_cases i
  · exact ⟨5, 1087, by norm_num⟩
  · exact ⟨3, 1091, by norm_num⟩
  · exact ⟨3, 1093, by norm_num⟩
  · exact ⟨5, 1093, by norm_num⟩
  · exact ⟨3, 1097, by norm_num⟩
  · exact ⟨5, 1097, by norm_num⟩
  · exact ⟨7, 1097, by norm_num⟩
  · exact ⟨3, 1103, by norm_num⟩
  · exact ⟨5, 1103, by norm_num⟩
  · exact ⟨7, 1103, by norm_num⟩
  · exact ⟨3, 1109, by norm_num⟩
  · exact ⟨5, 1109, by norm_num⟩
  · exact ⟨7, 1109, by norm_num⟩
  · exact ⟨31, 1087, by norm_num⟩
  · exact ⟨3, 1117, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases561 (i : ℕ) (lo : 561 ≤ i) (hi : i ≤ 575) : Row i := by
  interval_cases i
  · exact ⟨5, 1117, by norm_num⟩
  · exact ⟨7, 1117, by norm_num⟩
  · exact ⟨3, 1123, by norm_num⟩
  · exact ⟨5, 1123, by norm_num⟩
  · exact ⟨7, 1123, by norm_num⟩
  · exact ⟨3, 1129, by norm_num⟩
  · exact ⟨5, 1129, by norm_num⟩
  · exact ⟨7, 1129, by norm_num⟩
  · exact ⟨29, 1109, by norm_num⟩
  · exact ⟨11, 1129, by norm_num⟩
  · exact ⟨13, 1129, by norm_num⟩
  · exact ⟨41, 1103, by norm_num⟩
  · exact ⟨17, 1129, by norm_num⟩
  · exact ⟨19, 1129, by norm_num⟩
  · exact ⟨41, 1109, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases576 (i : ℕ) (lo : 576 ≤ i) (hi : i ≤ 590) : Row i := by
  interval_cases i
  · exact ⟨23, 1129, by norm_num⟩
  · exact ⟨3, 1151, by norm_num⟩
  · exact ⟨3, 1153, by norm_num⟩
  · exact ⟨5, 1153, by norm_num⟩
  · exact ⟨7, 1153, by norm_num⟩
  · exact ⟨11, 1151, by norm_num⟩
  · exact ⟨11, 1153, by norm_num⟩
  · exact ⟨3, 1163, by norm_num⟩
  · exact ⟨5, 1163, by norm_num⟩
  · exact ⟨7, 1163, by norm_num⟩
  · exact ⟨19, 1153, by norm_num⟩
  · exact ⟨3, 1171, by norm_num⟩
  · exact ⟨5, 1171, by norm_num⟩
  · exact ⟨7, 1171, by norm_num⟩
  · exact ⟨17, 1163, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases591 (i : ℕ) (lo : 591 ≤ i) (hi : i ≤ 605) : Row i := by
  interval_cases i
  · exact ⟨11, 1171, by norm_num⟩
  · exact ⟨3, 1181, by norm_num⟩
  · exact ⟨5, 1181, by norm_num⟩
  · exact ⟨7, 1181, by norm_num⟩
  · exact ⟨3, 1187, by norm_num⟩
  · exact ⟨5, 1187, by norm_num⟩
  · exact ⟨7, 1187, by norm_num⟩
  · exact ⟨3, 1193, by norm_num⟩
  · exact ⟨5, 1193, by norm_num⟩
  · exact ⟨7, 1193, by norm_num⟩
  · exact ⟨31, 1171, by norm_num⟩
  · exact ⟨3, 1201, by norm_num⟩
  · exact ⟨5, 1201, by norm_num⟩
  · exact ⟨7, 1201, by norm_num⟩
  · exact ⟨17, 1193, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases606 (i : ℕ) (lo : 606 ≤ i) (hi : i ≤ 620) : Row i := by
  interval_cases i
  · exact ⟨11, 1201, by norm_num⟩
  · exact ⟨13, 1201, by norm_num⟩
  · exact ⟨3, 1213, by norm_num⟩
  · exact ⟨5, 1213, by norm_num⟩
  · exact ⟨3, 1217, by norm_num⟩
  · exact ⟨5, 1217, by norm_num⟩
  · exact ⟨7, 1217, by norm_num⟩
  · exact ⟨3, 1223, by norm_num⟩
  · exact ⟨5, 1223, by norm_num⟩
  · exact ⟨7, 1223, by norm_num⟩
  · exact ⟨3, 1229, by norm_num⟩
  · exact ⟨3, 1231, by norm_num⟩
  · exact ⟨5, 1231, by norm_num⟩
  · exact ⟨7, 1231, by norm_num⟩
  · exact ⟨3, 1237, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases621 (i : ℕ) (lo : 621 ≤ i) (hi : i ≤ 635) : Row i := by
  interval_cases i
  · exact ⟨5, 1237, by norm_num⟩
  · exact ⟨7, 1237, by norm_num⟩
  · exact ⟨17, 1229, by norm_num⟩
  · exact ⟨11, 1237, by norm_num⟩
  · exact ⟨13, 1237, by norm_num⟩
  · exact ⟨3, 1249, by norm_num⟩
  · exact ⟨5, 1249, by norm_num⟩
  · exact ⟨7, 1249, by norm_num⟩
  · exact ⟨29, 1229, by norm_num⟩
  · exact ⟨11, 1249, by norm_num⟩
  · exact ⟨3, 1259, by norm_num⟩
  · exact ⟨5, 1259, by norm_num⟩
  · exact ⟨7, 1259, by norm_num⟩
  · exact ⟨19, 1249, by norm_num⟩
  · exact ⟨11, 1259, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases636 (i : ℕ) (lo : 636 ≤ i) (hi : i ≤ 650) : Row i := by
  interval_cases i
  · exact ⟨13, 1259, by norm_num⟩
  · exact ⟨37, 1237, by norm_num⟩
  · exact ⟨17, 1259, by norm_num⟩
  · exact ⟨19, 1259, by norm_num⟩
  · exact ⟨3, 1277, by norm_num⟩
  · exact ⟨3, 1279, by norm_num⟩
  · exact ⟨5, 1279, by norm_num⟩
  · exact ⟨3, 1283, by norm_num⟩
  · exact ⟨5, 1283, by norm_num⟩
  · exact ⟨7, 1283, by norm_num⟩
  · exact ⟨3, 1289, by norm_num⟩
  · exact ⟨3, 1291, by norm_num⟩
  · exact ⟨5, 1291, by norm_num⟩
  · exact ⟨7, 1291, by norm_num⟩
  · exact ⟨3, 1297, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases651 (i : ℕ) (lo : 651 ≤ i) (hi : i ≤ 665) : Row i := by
  interval_cases i
  · exact ⟨5, 1297, by norm_num⟩
  · exact ⟨3, 1301, by norm_num⟩
  · exact ⟨3, 1303, by norm_num⟩
  · exact ⟨5, 1303, by norm_num⟩
  · exact ⟨3, 1307, by norm_num⟩
  · exact ⟨5, 1307, by norm_num⟩
  · exact ⟨7, 1307, by norm_num⟩
  · exact ⟨13, 1303, by norm_num⟩
  · exact ⟨11, 1307, by norm_num⟩
  · exact ⟨13, 1307, by norm_num⟩
  · exact ⟨3, 1319, by norm_num⟩
  · exact ⟨3, 1321, by norm_num⟩
  · exact ⟨5, 1321, by norm_num⟩
  · exact ⟨7, 1321, by norm_num⟩
  · exact ⟨3, 1327, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases666 (i : ℕ) (lo : 666 ≤ i) (hi : i ≤ 680) : Row i := by
  interval_cases i
  · exact ⟨5, 1327, by norm_num⟩
  · exact ⟨7, 1327, by norm_num⟩
  · exact ⟨17, 1319, by norm_num⟩
  · exact ⟨11, 1327, by norm_num⟩
  · exact ⟨13, 1327, by norm_num⟩
  · exact ⟨23, 1319, by norm_num⟩
  · exact ⟨17, 1327, by norm_num⟩
  · exact ⟨19, 1327, by norm_num⟩
  · exact ⟨29, 1319, by norm_num⟩
  · exact ⟨23, 1327, by norm_num⟩
  · exact ⟨31, 1321, by norm_num⟩
  · exact ⟨47, 1307, by norm_num⟩
  · exact ⟨29, 1327, by norm_num⟩
  · exact ⟨31, 1327, by norm_num⟩
  · exact ⟨41, 1319, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases681 (i : ℕ) (lo : 681 ≤ i) (hi : i ≤ 695) : Row i := by
  interval_cases i
  · exact ⟨41, 1321, by norm_num⟩
  · exact ⟨3, 1361, by norm_num⟩
  · exact ⟨5, 1361, by norm_num⟩
  · exact ⟨7, 1361, by norm_num⟩
  · exact ⟨3, 1367, by norm_num⟩
  · exact ⟨5, 1367, by norm_num⟩
  · exact ⟨7, 1367, by norm_num⟩
  · exact ⟨3, 1373, by norm_num⟩
  · exact ⟨5, 1373, by norm_num⟩
  · exact ⟨7, 1373, by norm_num⟩
  · exact ⟨61, 1321, by norm_num⟩
  · exact ⟨3, 1381, by norm_num⟩
  · exact ⟨5, 1381, by norm_num⟩
  · exact ⟨7, 1381, by norm_num⟩
  · exact ⟨17, 1373, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases696 (i : ℕ) (lo : 696 ≤ i) (hi : i ≤ 710) : Row i := by
  interval_cases i
  · exact ⟨11, 1381, by norm_num⟩
  · exact ⟨13, 1381, by norm_num⟩
  · exact ⟨23, 1373, by norm_num⟩
  · exact ⟨17, 1381, by norm_num⟩
  · exact ⟨19, 1381, by norm_num⟩
  · exact ⟨3, 1399, by norm_num⟩
  · exact ⟨5, 1399, by norm_num⟩
  · exact ⟨7, 1399, by norm_num⟩
  · exact ⟨41, 1367, by norm_num⟩
  · exact ⟨11, 1399, by norm_num⟩
  · exact ⟨3, 1409, by norm_num⟩
  · exact ⟨5, 1409, by norm_num⟩
  · exact ⟨7, 1409, by norm_num⟩
  · exact ⟨19, 1399, by norm_num⟩
  · exact ⟨11, 1409, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases711 (i : ℕ) (lo : 711 ≤ i) (hi : i ≤ 725) : Row i := by
  interval_cases i
  · exact ⟨13, 1409, by norm_num⟩
  · exact ⟨43, 1381, by norm_num⟩
  · exact ⟨3, 1423, by norm_num⟩
  · exact ⟨5, 1423, by norm_num⟩
  · exact ⟨3, 1427, by norm_num⟩
  · exact ⟨3, 1429, by norm_num⟩
  · exact ⟨5, 1429, by norm_num⟩
  · exact ⟨3, 1433, by norm_num⟩
  · exact ⟨5, 1433, by norm_num⟩
  · exact ⟨7, 1433, by norm_num⟩
  · exact ⟨3, 1439, by norm_num⟩
  · exact ⟨5, 1439, by norm_num⟩
  · exact ⟨7, 1439, by norm_num⟩
  · exact ⟨19, 1429, by norm_num⟩
  · exact ⟨3, 1447, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases726 (i : ℕ) (lo : 726 ≤ i) (hi : i ≤ 740) : Row i := by
  interval_cases i
  · exact ⟨5, 1447, by norm_num⟩
  · exact ⟨3, 1451, by norm_num⟩
  · exact ⟨3, 1453, by norm_num⟩
  · exact ⟨5, 1453, by norm_num⟩
  · exact ⟨7, 1453, by norm_num⟩
  · exact ⟨3, 1459, by norm_num⟩
  · exact ⟨5, 1459, by norm_num⟩
  · exact ⟨7, 1459, by norm_num⟩
  · exact ⟨17, 1451, by norm_num⟩
  · exact ⟨11, 1459, by norm_num⟩
  · exact ⟨13, 1459, by norm_num⟩
  · exact ⟨3, 1471, by norm_num⟩
  · exact ⟨5, 1471, by norm_num⟩
  · exact ⟨7, 1471, by norm_num⟩
  · exact ⟨29, 1451, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases741 (i : ℕ) (lo : 741 ≤ i) (hi : i ≤ 755) : Row i := by
  interval_cases i
  · exact ⟨11, 1471, by norm_num⟩
  · exact ⟨3, 1481, by norm_num⟩
  · exact ⟨3, 1483, by norm_num⟩
  · exact ⟨5, 1483, by norm_num⟩
  · exact ⟨3, 1487, by norm_num⟩
  · exact ⟨3, 1489, by norm_num⟩
  · exact ⟨5, 1489, by norm_num⟩
  · exact ⟨3, 1493, by norm_num⟩
  · exact ⟨5, 1493, by norm_num⟩
  · exact ⟨7, 1493, by norm_num⟩
  · exact ⟨3, 1499, by norm_num⟩
  · exact ⟨5, 1499, by norm_num⟩
  · exact ⟨7, 1499, by norm_num⟩
  · exact ⟨19, 1489, by norm_num⟩
  · exact ⟨11, 1499, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases756 (i : ℕ) (lo : 756 ≤ i) (hi : i ≤ 770) : Row i := by
  interval_cases i
  · exact ⟨13, 1499, by norm_num⟩
  · exact ⟨3, 1511, by norm_num⟩
  · exact ⟨5, 1511, by norm_num⟩
  · exact ⟨7, 1511, by norm_num⟩
  · exact ⟨31, 1489, by norm_num⟩
  · exact ⟨11, 1511, by norm_num⟩
  · exact ⟨13, 1511, by norm_num⟩
  · exact ⟨3, 1523, by norm_num⟩
  · exact ⟨5, 1523, by norm_num⟩
  · exact ⟨7, 1523, by norm_num⟩
  · exact ⟨43, 1489, by norm_num⟩
  · exact ⟨3, 1531, by norm_num⟩
  · exact ⟨5, 1531, by norm_num⟩
  · exact ⟨7, 1531, by norm_num⟩
  · exact ⟨17, 1523, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases771 (i : ℕ) (lo : 771 ≤ i) (hi : i ≤ 785) : Row i := by
  interval_cases i
  · exact ⟨11, 1531, by norm_num⟩
  · exact ⟨13, 1531, by norm_num⟩
  · exact ⟨3, 1543, by norm_num⟩
  · exact ⟨5, 1543, by norm_num⟩
  · exact ⟨7, 1543, by norm_num⟩
  · exact ⟨3, 1549, by norm_num⟩
  · exact ⟨5, 1549, by norm_num⟩
  · exact ⟨3, 1553, by norm_num⟩
  · exact ⟨5, 1553, by norm_num⟩
  · exact ⟨7, 1553, by norm_num⟩
  · exact ⟨3, 1559, by norm_num⟩
  · exact ⟨5, 1559, by norm_num⟩
  · exact ⟨7, 1559, by norm_num⟩
  · exact ⟨19, 1549, by norm_num⟩
  · exact ⟨3, 1567, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases786 (i : ℕ) (lo : 786 ≤ i) (hi : i ≤ 800) : Row i := by
  interval_cases i
  · exact ⟨5, 1567, by norm_num⟩
  · exact ⟨3, 1571, by norm_num⟩
  · exact ⟨5, 1571, by norm_num⟩
  · exact ⟨7, 1571, by norm_num⟩
  · exact ⟨13, 1567, by norm_num⟩
  · exact ⟨3, 1579, by norm_num⟩
  · exact ⟨5, 1579, by norm_num⟩
  · exact ⟨3, 1583, by norm_num⟩
  · exact ⟨5, 1583, by norm_num⟩
  · exact ⟨7, 1583, by norm_num⟩
  · exact ⟨13, 1579, by norm_num⟩
  · exact ⟨11, 1583, by norm_num⟩
  · exact ⟨13, 1583, by norm_num⟩
  · exact ⟨19, 1579, by norm_num⟩
  · exact ⟨3, 1597, by norm_num⟩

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

theorem OMA.solution : OMA.R_OeisA234642_conjecture_R2_H1_R2_H1_R1_H2_R1_H2_R1.H1 := by
  intro n hl hu h0 h1
  exact allCases n (by omega) hu
