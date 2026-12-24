import OMAReductions.R_oeis_a053728_R1_H2_R1_H2_R1_H2_R1

-- Explicit witnesses for oeis-a053728.R1.H2.R1.H2.R1.H2.R1.H1.
private abbrev Row (i : ℕ) : Prop :=
  let q := i
  ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * q

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases455 (i : ℕ) (lo : 455 ≤ i) (hi : i ≤ 469) : Row i := by
  interval_cases i
  · exact ⟨3, 907, by norm_num⟩
  · exact ⟨5, 907, by norm_num⟩
  · exact ⟨3, 911, by norm_num⟩
  · exact ⟨5, 911, by norm_num⟩
  · exact ⟨7, 911, by norm_num⟩
  · exact ⟨13, 907, by norm_num⟩
  · exact ⟨3, 919, by norm_num⟩
  · exact ⟨5, 919, by norm_num⟩
  · exact ⟨7, 919, by norm_num⟩
  · exact ⟨17, 911, by norm_num⟩
  · exact ⟨11, 919, by norm_num⟩
  · exact ⟨3, 929, by norm_num⟩
  · exact ⟨5, 929, by norm_num⟩
  · exact ⟨7, 929, by norm_num⟩
  · exact ⟨19, 919, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases470 (i : ℕ) (lo : 470 ≤ i) (hi : i ≤ 484) : Row i := by
  interval_cases i
  · exact ⟨3, 937, by norm_num⟩
  · exact ⟨5, 937, by norm_num⟩
  · exact ⟨3, 941, by norm_num⟩
  · exact ⟨5, 941, by norm_num⟩
  · exact ⟨7, 941, by norm_num⟩
  · exact ⟨3, 947, by norm_num⟩
  · exact ⟨5, 947, by norm_num⟩
  · exact ⟨7, 947, by norm_num⟩
  · exact ⟨3, 953, by norm_num⟩
  · exact ⟨5, 953, by norm_num⟩
  · exact ⟨7, 953, by norm_num⟩
  · exact ⟨43, 919, by norm_num⟩
  · exact ⟨11, 953, by norm_num⟩
  · exact ⟨13, 953, by norm_num⟩
  · exact ⟨31, 937, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases485 (i : ℕ) (lo : 485 ≤ i) (hi : i ≤ 499) : Row i := by
  interval_cases i
  · exact ⟨3, 967, by norm_num⟩
  · exact ⟨5, 967, by norm_num⟩
  · exact ⟨3, 971, by norm_num⟩
  · exact ⟨5, 971, by norm_num⟩
  · exact ⟨7, 971, by norm_num⟩
  · exact ⟨3, 977, by norm_num⟩
  · exact ⟨5, 977, by norm_num⟩
  · exact ⟨7, 977, by norm_num⟩
  · exact ⟨3, 983, by norm_num⟩
  · exact ⟨5, 983, by norm_num⟩
  · exact ⟨7, 983, by norm_num⟩
  · exact ⟨73, 919, by norm_num⟩
  · exact ⟨3, 991, by norm_num⟩
  · exact ⟨5, 991, by norm_num⟩
  · exact ⟨7, 991, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases500 (i : ℕ) (lo : 500 ≤ i) (hi : i ≤ 514) : Row i := by
  interval_cases i
  · exact ⟨3, 997, by norm_num⟩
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

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases515 (i : ℕ) (lo : 515 ≤ i) (hi : i ≤ 529) : Row i := by
  interval_cases i
  · exact ⟨11, 1019, by norm_num⟩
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

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases530 (i : ℕ) (lo : 530 ≤ i) (hi : i ≤ 544) : Row i := by
  interval_cases i
  · exact ⟨11, 1049, by norm_num⟩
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

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases545 (i : ℕ) (lo : 545 ≤ i) (hi : i ≤ 559) : Row i := by
  interval_cases i
  · exact ⟨3, 1087, by norm_num⟩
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

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases560 (i : ℕ) (lo : 560 ≤ i) (hi : i ≤ 574) : Row i := by
  interval_cases i
  · exact ⟨3, 1117, by norm_num⟩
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

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases575 (i : ℕ) (lo : 575 ≤ i) (hi : i ≤ 589) : Row i := by
  interval_cases i
  · exact ⟨41, 1109, by norm_num⟩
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

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases590 (i : ℕ) (lo : 590 ≤ i) (hi : i ≤ 604) : Row i := by
  interval_cases i
  · exact ⟨17, 1163, by norm_num⟩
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

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases605 (i : ℕ) (lo : 605 ≤ i) (hi : i ≤ 619) : Row i := by
  interval_cases i
  · exact ⟨17, 1193, by norm_num⟩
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

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases620 (i : ℕ) (lo : 620 ≤ i) (hi : i ≤ 634) : Row i := by
  interval_cases i
  · exact ⟨3, 1237, by norm_num⟩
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

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases635 (i : ℕ) (lo : 635 ≤ i) (hi : i ≤ 649) : Row i := by
  interval_cases i
  · exact ⟨11, 1259, by norm_num⟩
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

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases650 (i : ℕ) (lo : 650 ≤ i) (hi : i ≤ 664) : Row i := by
  interval_cases i
  · exact ⟨3, 1297, by norm_num⟩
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

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases665 (i : ℕ) (lo : 665 ≤ i) (hi : i ≤ 679) : Row i := by
  interval_cases i
  · exact ⟨3, 1327, by norm_num⟩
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

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases680 (i : ℕ) (lo : 680 ≤ i) (hi : i ≤ 694) : Row i := by
  interval_cases i
  · exact ⟨41, 1319, by norm_num⟩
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

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases695 (i : ℕ) (lo : 695 ≤ i) (hi : i ≤ 709) : Row i := by
  interval_cases i
  · exact ⟨17, 1373, by norm_num⟩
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

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases710 (i : ℕ) (lo : 710 ≤ i) (hi : i ≤ 724) : Row i := by
  interval_cases i
  · exact ⟨11, 1409, by norm_num⟩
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

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases725 (i : ℕ) (lo : 725 ≤ i) (hi : i ≤ 739) : Row i := by
  interval_cases i
  · exact ⟨3, 1447, by norm_num⟩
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

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases740 (i : ℕ) (lo : 740 ≤ i) (hi : i ≤ 754) : Row i := by
  interval_cases i
  · exact ⟨29, 1451, by norm_num⟩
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

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 455 ≤ i) (hi : i ≤ 754) : Row i := by
  by_cases hb455 : i ≤ 469
  · exact cases455 i (by omega) hb455
  by_cases hb470 : i ≤ 484
  · exact cases470 i (by omega) hb470
  by_cases hb485 : i ≤ 499
  · exact cases485 i (by omega) hb485
  by_cases hb500 : i ≤ 514
  · exact cases500 i (by omega) hb500
  by_cases hb515 : i ≤ 529
  · exact cases515 i (by omega) hb515
  by_cases hb530 : i ≤ 544
  · exact cases530 i (by omega) hb530
  by_cases hb545 : i ≤ 559
  · exact cases545 i (by omega) hb545
  by_cases hb560 : i ≤ 574
  · exact cases560 i (by omega) hb560
  by_cases hb575 : i ≤ 589
  · exact cases575 i (by omega) hb575
  by_cases hb590 : i ≤ 604
  · exact cases590 i (by omega) hb590
  by_cases hb605 : i ≤ 619
  · exact cases605 i (by omega) hb605
  by_cases hb620 : i ≤ 634
  · exact cases620 i (by omega) hb620
  by_cases hb635 : i ≤ 649
  · exact cases635 i (by omega) hb635
  by_cases hb650 : i ≤ 664
  · exact cases650 i (by omega) hb650
  by_cases hb665 : i ≤ 679
  · exact cases665 i (by omega) hb665
  by_cases hb680 : i ≤ 694
  · exact cases680 i (by omega) hb680
  by_cases hb695 : i ≤ 709
  · exact cases695 i (by omega) hb695
  by_cases hb710 : i ≤ 724
  · exact cases710 i (by omega) hb710
  by_cases hb725 : i ≤ 739
  · exact cases725 i (by omega) hb725
  exact cases740 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a053728_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hl hu h0
  exact allCases n (by omega) hu
