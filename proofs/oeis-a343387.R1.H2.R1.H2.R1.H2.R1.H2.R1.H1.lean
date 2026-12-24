import OMAReductions.R_oeis_a343387_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Triangular terms and two floored powers.
private abbrev Row (i : ℕ) : Prop :=
  ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = i

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases500450 (i : ℕ) (lo : 500450 ≤ i) (hi : i ≤ 500464) : Row i := by
  interval_cases i
  · exact ⟨83, 1395, 1, by decide, by decide, rfl⟩
  · exact ⟨83, 1395, 2, by decide, by decide, rfl⟩
  · exact ⟨89, 1392, 4, by decide, by decide, rfl⟩
  · exact ⟨433, 706, 1, by decide, by decide, rfl⟩
  · exact ⟨257, 1213, 1, by decide, by decide, rfl⟩
  · exact ⟨257, 1213, 2, by decide, by decide, rfl⟩
  · exact ⟨334, 1052, 1, by decide, by decide, rfl⟩
  · exact ⟨334, 1052, 2, by decide, by decide, rfl⟩
  · exact ⟨433, 706, 3, by decide, by decide, rfl⟩
  · exact ⟨257, 1213, 3, by decide, by decide, rfl⟩
  · exact ⟨45, 1409, 1, by decide, by decide, rfl⟩
  · exact ⟨17, 1414, 1, by decide, by decide, rfl⟩
  · exact ⟨17, 1414, 2, by decide, by decide, rfl⟩
  · exact ⟨52, 1407, 5, by decide, by decide, rfl⟩
  · exact ⟨91, 1391, 1, by decide, by decide, rfl⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases500465 (i : ℕ) (lo : 500465 ≤ i) (hi : i ≤ 500479) : Row i := by
  interval_cases i
  · exact ⟨220, 1270, 1, by decide, by decide, rfl⟩
  · exact ⟨220, 1270, 2, by decide, by decide, rfl⟩
  · exact ⟨184, 1315, 6, by decide, by decide, rfl⟩
  · exact ⟨362, 975, 1, by decide, by decide, rfl⟩
  · exact ⟨41, 1410, 1, by decide, by decide, rfl⟩
  · exact ⟨41, 1410, 2, by decide, by decide, rfl⟩
  · exact ⟨105, 1383, 5, by decide, by decide, rfl⟩
  · exact ⟨334, 1052, 4, by decide, by decide, rfl⟩
  · exact ⟨362, 975, 3, by decide, by decide, rfl⟩
  · exact ⟨41, 1410, 3, by decide, by decide, rfl⟩
  · exact ⟨89, 1392, 5, by decide, by decide, rfl⟩
  · exact ⟨269, 1192, 1, by decide, by decide, rfl⟩
  · exact ⟨269, 1192, 2, by decide, by decide, rfl⟩
  · exact ⟨252, 1221, 8, by decide, by decide, rfl⟩
  · exact ⟨418, 775, 5, by decide, by decide, rfl⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases500480 (i : ℕ) (lo : 500480 ≤ i) (hi : i ≤ 500494) : Row i := by
  interval_cases i
  · exact ⟨91, 1391, 4, by decide, by decide, rfl⟩
  · exact ⟨135, 1362, 1, by decide, by decide, rfl⟩
  · exact ⟨397, 859, 1, by decide, by decide, rfl⟩
  · exact ⟨397, 859, 2, by decide, by decide, rfl⟩
  · exact ⟨425, 744, 1, by decide, by decide, rfl⟩
  · exact ⟨113, 1378, 1, by decide, by decide, rfl⟩
  · exact ⟨366, 963, 1, by decide, by decide, rfl⟩
  · exact ⟨366, 963, 2, by decide, by decide, rfl⟩
  · exact ⟨81, 1396, 1, by decide, by decide, rfl⟩
  · exact ⟨81, 1396, 2, by decide, by decide, rfl⟩
  · exact ⟨275, 1181, 1, by decide, by decide, rfl⟩
  · exact ⟨275, 1181, 2, by decide, by decide, rfl⟩
  · exact ⟨225, 1263, 1, by decide, by decide, rfl⟩
  · exact ⟨461, 546, 1, by decide, by decide, rfl⟩
  · exact ⟨461, 546, 2, by decide, by decide, rfl⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases500495 (i : ℕ) (lo : 500495 ≤ i) (hi : i ≤ 500509) : Row i := by
  interval_cases i
  · exact ⟨275, 1181, 3, by decide, by decide, rfl⟩
  · exact ⟨98, 1387, 7, by decide, by decide, rfl⟩
  · exact ⟨225, 1263, 3, by decide, by decide, rfl⟩
  · exact ⟨461, 546, 3, by decide, by decide, rfl⟩
  · exact ⟨45, 1409, 5, by decide, by decide, rfl⟩
  · exact ⟨248, 1228, 1, by decide, by decide, rfl⟩
  · exact ⟨490, 278, 1, by decide, by decide, rfl⟩
  · exact ⟨490, 278, 2, by decide, by decide, rfl⟩
  · exact ⟨91, 1391, 5, by decide, by decide, rfl⟩
  · exact ⟨438, 681, 1, by decide, by decide, rfl⟩
  · exact ⟨438, 681, 2, by decide, by decide, rfl⟩
  · exact ⟨175, 1325, 1, by decide, by decide, rfl⟩
  · exact ⟨175, 1325, 2, by decide, by decide, rfl⟩
  · exact ⟨243, 1236, 1, by decide, by decide, rfl⟩
  · exact ⟨93, 1390, 1, by decide, by decide, rfl⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases500510 (i : ℕ) (lo : 500510 ≤ i) (hi : i ≤ 500524) : Row i := by
  interval_cases i
  · exact ⟨360, 981, 1, by decide, by decide, rfl⟩
  · exact ⟨360, 981, 2, by decide, by decide, rfl⟩
  · exact ⟨72, 1400, 1, by decide, by decide, rfl⟩
  · exact ⟨67, 1402, 1, by decide, by decide, rfl⟩
  · exact ⟨67, 1402, 2, by decide, by decide, rfl⟩
  · exact ⟨360, 981, 3, by decide, by decide, rfl⟩
  · exact ⟨49, 1408, 1, by decide, by decide, rfl⟩
  · exact ⟨49, 1408, 2, by decide, by decide, rfl⟩
  · exact ⟨67, 1402, 3, by decide, by decide, rfl⟩
  · exact ⟨55, 1406, 7, by decide, by decide, rfl⟩
  · exact ⟨110, 1380, 1, by decide, by decide, rfl⟩
  · exact ⟨140, 1358, 1, by decide, by decide, rfl⟩
  · exact ⟨140, 1358, 2, by decide, by decide, rfl⟩
  · exact ⟨425, 744, 5, by decide, by decide, rfl⟩
  · exact ⟨157, 1343, 1, by decide, by decide, rfl⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases500525 (i : ℕ) (lo : 500525 ≤ i) (hi : i ≤ 500539) : Row i := by
  interval_cases i
  · exact ⟨157, 1343, 2, by decide, by decide, rfl⟩
  · exact ⟨140, 1358, 3, by decide, by decide, rfl⟩
  · exact ⟨81, 1396, 5, by decide, by decide, rfl⟩
  · exact ⟨72, 1400, 4, by decide, by decide, rfl⟩
  · exact ⟨119, 1374, 1, by decide, by decide, rfl⟩
  · exact ⟨119, 1374, 2, by decide, by decide, rfl⟩
  · exact ⟨225, 1263, 5, by decide, by decide, rfl⟩
  · exact ⟨49, 1408, 4, by decide, by decide, rfl⟩
  · exact ⟨18, 1414, 1, by decide, by decide, rfl⟩
  · exact ⟨18, 1414, 2, by decide, by decide, rfl⟩
  · exact ⟨257, 1213, 6, by decide, by decide, rfl⟩
  · exact ⟨260, 1208, 1, by decide, by decide, rfl⟩
  · exact ⟨260, 1208, 2, by decide, by decide, rfl⟩
  · exact ⟨18, 1414, 3, by decide, by decide, rfl⟩
  · exact ⟨248, 1228, 5, by decide, by decide, rfl⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases500540 (i : ℕ) (lo : 500540 ≤ i) (hi : i ≤ 500554) : Row i := by
  interval_cases i
  · exact ⟨493, 232, 1, by decide, by decide, rfl⟩
  · exact ⟨493, 232, 2, by decide, by decide, rfl⟩
  · exact ⟨37, 1411, 1, by decide, by decide, rfl⟩
  · exact ⟨37, 1411, 2, by decide, by decide, rfl⟩
  · exact ⟨126, 1369, 1, by decide, by decide, rfl⟩
  · exact ⟨126, 1369, 2, by decide, by decide, rfl⟩
  · exact ⟨26, 1413, 1, by decide, by decide, rfl⟩
  · exact ⟨26, 1413, 2, by decide, by decide, rfl⟩
  · exact ⟨32, 1412, 1, by decide, by decide, rfl⟩
  · exact ⟨130, 1366, 1, by decide, by decide, rfl⟩
  · exact ⟨130, 1366, 2, by decide, by decide, rfl⟩
  · exact ⟨26, 1413, 3, by decide, by decide, rfl⟩
  · exact ⟨212, 1281, 1, by decide, by decide, rfl⟩
  · exact ⟨287, 1158, 1, by decide, by decide, rfl⟩
  · exact ⟨287, 1158, 2, by decide, by decide, rfl⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases500555 (i : ℕ) (lo : 500555 ≤ i) (hi : i ≤ 500569) : Row i := by
  interval_cases i
  · exact ⟨49, 1408, 5, by decide, by decide, rfl⟩
  · exact ⟨0, 1415, 1, by decide, by decide, rfl⟩
  · exact ⟨0, 1415, 2, by decide, by decide, rfl⟩
  · exact ⟨287, 1158, 3, by decide, by decide, rfl⟩
  · exact ⟨110, 1380, 5, by decide, by decide, rfl⟩
  · exact ⟨1, 1415, 1, by decide, by decide, rfl⟩
  · exact ⟨379, 922, 1, by decide, by decide, rfl⟩
  · exact ⟨215, 1277, 1, by decide, by decide, rfl⟩
  · exact ⟨215, 1277, 2, by decide, by decide, rfl⟩
  · exact ⟨286, 1160, 1, by decide, by decide, rfl⟩
  · exact ⟨286, 1160, 2, by decide, by decide, rfl⟩
  · exact ⟨478, 413, 1, by decide, by decide, rfl⟩
  · exact ⟨478, 413, 2, by decide, by decide, rfl⟩
  · exact ⟨2, 1415, 1, by decide, by decide, rfl⟩
  · exact ⟨291, 1150, 1, by decide, by decide, rfl⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases500570 (i : ℕ) (lo : 500570 ≤ i) (hi : i ≤ 500584) : Row i := by
  interval_cases i
  · exact ⟨95, 1389, 1, by decide, by decide, rfl⟩
  · exact ⟨95, 1389, 2, by decide, by decide, rfl⟩
  · exact ⟨274, 1183, 1, by decide, by decide, rfl⟩
  · exact ⟨274, 1183, 2, by decide, by decide, rfl⟩
  · exact ⟨291, 1150, 3, by decide, by decide, rfl⟩
  · exact ⟨95, 1389, 3, by decide, by decide, rfl⟩
  · exact ⟨146, 1353, 1, by decide, by decide, rfl⟩
  · exact ⟨146, 1353, 2, by decide, by decide, rfl⟩
  · exact ⟨215, 1277, 4, by decide, by decide, rfl⟩
  · exact ⟨493, 232, 5, by decide, by decide, rfl⟩
  · exact ⟨3, 1415, 1, by decide, by decide, rfl⟩
  · exact ⟨285, 1162, 1, by decide, by decide, rfl⟩
  · exact ⟨324, 1077, 1, by decide, by decide, rfl⟩
  · exact ⟨324, 1077, 2, by decide, by decide, rfl⟩
  · exact ⟨391, 881, 1, by decide, by decide, rfl⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases500585 (i : ℕ) (lo : 500585 ≤ i) (hi : i ≤ 500599) : Row i := by
  interval_cases i
  · exact ⟨391, 881, 2, by decide, by decide, rfl⟩
  · exact ⟨59, 1405, 1, by decide, by decide, rfl⟩
  · exact ⟨59, 1405, 2, by decide, by decide, rfl⟩
  · exact ⟨292, 1148, 1, by decide, by decide, rfl⟩
  · exact ⟨369, 954, 1, by decide, by decide, rfl⟩
  · exact ⟨369, 954, 2, by decide, by decide, rfl⟩
  · exact ⟨59, 1405, 3, by decide, by decide, rfl⟩
  · exact ⟨146, 1353, 4, by decide, by decide, rfl⟩
  · exact ⟨56, 1406, 1, by decide, by decide, rfl⟩
  · exact ⟨177, 1323, 1, by decide, by decide, rfl⟩
  · exact ⟨177, 1323, 2, by decide, by decide, rfl⟩
  · exact ⟨4, 1415, 1, by decide, by decide, rfl⟩
  · exact ⟨4, 1415, 2, by decide, by decide, rfl⟩
  · exact ⟨56, 1406, 3, by decide, by decide, rfl⟩
  · exact ⟨177, 1323, 3, by decide, by decide, rfl⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases500600 (i : ℕ) (lo : 500600 ≤ i) (hi : i ≤ 500614) : Row i := by
  interval_cases i
  · exact ⟨475, 440, 1, by decide, by decide, rfl⟩
  · exact ⟨475, 440, 2, by decide, by decide, rfl⟩
  · exact ⟨59, 1405, 4, by decide, by decide, rfl⟩
  · exact ⟨286, 1160, 5, by decide, by decide, rfl⟩
  · exact ⟨284, 1164, 1, by decide, by decide, rfl⟩
  · exact ⟨234, 1250, 1, by decide, by decide, rfl⟩
  · exact ⟨234, 1250, 2, by decide, by decide, rfl⟩
  · exact ⟨2, 1415, 5, by decide, by decide, rfl⟩
  · exact ⟨122, 1372, 1, by decide, by decide, rfl⟩
  · exact ⟨19, 1414, 1, by decide, by decide, rfl⟩
  · exact ⟨19, 1414, 2, by decide, by decide, rfl⟩
  · exact ⟨274, 1183, 5, by decide, by decide, rfl⟩
  · exact ⟨245, 1233, 1, by decide, by decide, rfl⟩
  · exact ⟨77, 1398, 1, by decide, by decide, rfl⟩
  · exact ⟨232, 1253, 1, by decide, by decide, rfl⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases500615 (i : ℕ) (lo : 500615 ≤ i) (hi : i ≤ 500629) : Row i := by
  interval_cases i
  · exact ⟨232, 1253, 2, by decide, by decide, rfl⟩
  · exact ⟨5, 1415, 1, by decide, by decide, rfl⟩
  · exact ⟨5, 1415, 2, by decide, by decide, rfl⟩
  · exact ⟨77, 1398, 3, by decide, by decide, rfl⟩
  · exact ⟨232, 1253, 3, by decide, by decide, rfl⟩
  · exact ⟨430, 721, 1, by decide, by decide, rfl⟩
  · exact ⟨202, 1294, 1, by decide, by decide, rfl⟩
  · exact ⟨134, 1363, 1, by decide, by decide, rfl⟩
  · exact ⟨134, 1363, 2, by decide, by decide, rfl⟩
  · exact ⟨253, 1220, 1, by decide, by decide, rfl⟩
  · exact ⟨253, 1220, 2, by decide, by decide, rfl⟩
  · exact ⟨202, 1294, 3, by decide, by decide, rfl⟩
  · exact ⟨134, 1363, 3, by decide, by decide, rfl⟩
  · exact ⟨245, 1233, 4, by decide, by decide, rfl⟩
  · exact ⟨253, 1220, 3, by decide, by decide, rfl⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases500630 (i : ℕ) (lo : 500630 ≤ i) (hi : i ≤ 500644) : Row i := by
  interval_cases i
  · exact ⟨303, 1125, 1, by decide, by decide, rfl⟩
  · exact ⟨303, 1125, 2, by decide, by decide, rfl⟩
  · exact ⟨484, 353, 1, by decide, by decide, rfl⟩
  · exact ⟨283, 1166, 1, by decide, by decide, rfl⟩
  · exact ⟨283, 1166, 2, by decide, by decide, rfl⟩
  · exact ⟨303, 1125, 3, by decide, by decide, rfl⟩
  · exact ⟨53, 1407, 1, by decide, by decide, rfl⟩
  · exact ⟨42, 1410, 1, by decide, by decide, rfl⟩
  · exact ⟨42, 1410, 2, by decide, by decide, rfl⟩
  · exact ⟨475, 440, 5, by decide, by decide, rfl⟩
  · exact ⟨6, 1415, 1, by decide, by decide, rfl⟩
  · exact ⟨6, 1415, 2, by decide, by decide, rfl⟩
  · exact ⟨42, 1410, 3, by decide, by decide, rfl⟩
  · exact ⟨284, 1164, 5, by decide, by decide, rfl⟩
  · exact ⟨46, 1409, 1, by decide, by decide, rfl⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases500645 (i : ℕ) (lo : 500645 ≤ i) (hi : i ≤ 500659) : Row i := by
  interval_cases i
  · exact ⟨178, 1322, 1, by decide, by decide, rfl⟩
  · exact ⟨178, 1322, 2, by decide, by decide, rfl⟩
  · exact ⟨122, 1372, 5, by decide, by decide, rfl⟩
  · exact ⟨97, 1388, 1, by decide, by decide, rfl⟩
  · exact ⟨97, 1388, 2, by decide, by decide, rfl⟩
  · exact ⟨424, 749, 1, by decide, by decide, rfl⟩
  · exact ⟨424, 749, 2, by decide, by decide, rfl⟩
  · exact ⟨53, 1407, 4, by decide, by decide, rfl⟩
  · exact ⟨393, 874, 1, by decide, by decide, rfl⟩
  · exact ⟨27, 1413, 1, by decide, by decide, rfl⟩
  · exact ⟨27, 1413, 2, by decide, by decide, rfl⟩
  · exact ⟨250, 1225, 1, by decide, by decide, rfl⟩
  · exact ⟨250, 1225, 2, by decide, by decide, rfl⟩
  · exact ⟨393, 874, 3, by decide, by decide, rfl⟩
  · exact ⟨27, 1413, 3, by decide, by decide, rfl⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases500660 (i : ℕ) (lo : 500660 ≤ i) (hi : i ≤ 500674) : Row i := by
  interval_cases i
  · exact ⟨273, 1185, 1, by decide, by decide, rfl⟩
  · exact ⟨485, 342, 1, by decide, by decide, rfl⟩
  · exact ⟨485, 342, 2, by decide, by decide, rfl⟩
  · exact ⟨253, 1220, 5, by decide, by decide, rfl⟩
  · exact ⟨206, 1289, 1, by decide, by decide, rfl⟩
  · exact ⟨206, 1289, 2, by decide, by decide, rfl⟩
  · exact ⟨263, 1203, 1, by decide, by decide, rfl⟩
  · exact ⟨263, 1203, 2, by decide, by decide, rfl⟩
  · exact ⟨7, 1415, 1, by decide, by decide, rfl⟩
  · exact ⟨145, 1354, 1, by decide, by decide, rfl⟩
  · exact ⟨405, 829, 1, by decide, by decide, rfl⟩
  · exact ⟨405, 829, 2, by decide, by decide, rfl⟩
  · exact ⟨250, 1225, 4, by decide, by decide, rfl⟩
  · exact ⟨488, 306, 1, by decide, by decide, rfl⟩
  · exact ⟨488, 306, 2, by decide, by decide, rfl⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases500675 (i : ℕ) (lo : 500675 ≤ i) (hi : i ≤ 500689) : Row i := by
  interval_cases i
  · exact ⟨405, 829, 3, by decide, by decide, rfl⟩
  · exact ⟨399, 852, 1, by decide, by decide, rfl⟩
  · exact ⟨399, 852, 2, by decide, by decide, rfl⟩
  · exact ⟨488, 306, 3, by decide, by decide, rfl⟩
  · exact ⟨6, 1415, 5, by decide, by decide, rfl⟩
  · exact ⟨33, 1412, 1, by decide, by decide, rfl⟩
  · exact ⟨295, 1142, 1, by decide, by decide, rfl⟩
  · exact ⟨65, 1403, 1, by decide, by decide, rfl⟩
  · exact ⟨65, 1403, 2, by decide, by decide, rfl⟩
  · exact ⟨331, 1060, 1, by decide, by decide, rfl⟩
  · exact ⟨331, 1060, 2, by decide, by decide, rfl⟩
  · exact ⟨463, 533, 1, by decide, by decide, rfl⟩
  · exact ⟨463, 533, 2, by decide, by decide, rfl⟩
  · exact ⟨105, 1383, 8, by decide, by decide, rfl⟩
  · exact ⟨20, 1414, 1, by decide, by decide, rfl⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases500690 (i : ℕ) (lo : 500690 ≤ i) (hi : i ≤ 500704) : Row i := by
  interval_cases i
  · exact ⟨20, 1414, 2, by decide, by decide, rfl⟩
  · exact ⟨463, 533, 3, by decide, by decide, rfl⟩
  · exact ⟨399, 852, 4, by decide, by decide, rfl⟩
  · exact ⟨322, 1082, 1, by decide, by decide, rfl⟩
  · exact ⟨38, 1411, 1, by decide, by decide, rfl⟩
  · exact ⟨38, 1411, 2, by decide, by decide, rfl⟩
  · exact ⟨329, 1065, 1, by decide, by decide, rfl⟩
  · exact ⟨329, 1065, 2, by decide, by decide, rfl⟩
  · exact ⟨322, 1082, 3, by decide, by decide, rfl⟩
  · exact ⟨38, 1411, 3, by decide, by decide, rfl⟩
  · exact ⟨8, 1415, 1, by decide, by decide, rfl⟩
  · exact ⟨8, 1415, 2, by decide, by decide, rfl⟩
  · exact ⟨463, 533, 4, by decide, by decide, rfl⟩
  · exact ⟨206, 1289, 5, by decide, by decide, rfl⟩
  · exact ⟨104, 1384, 1, by decide, by decide, rfl⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases500705 (i : ℕ) (lo : 500705 ≤ i) (hi : i ≤ 500719) : Row i := by
  interval_cases i
  · exact ⟨259, 1210, 1, by decide, by decide, rfl⟩
  · exact ⟨259, 1210, 2, by decide, by decide, rfl⟩
  · exact ⟨7, 1415, 5, by decide, by decide, rfl⟩
  · exact ⟨145, 1354, 5, by decide, by decide, rfl⟩
  · exact ⟨281, 1170, 1, by decide, by decide, rfl⟩
  · exact ⟨281, 1170, 2, by decide, by decide, rfl⟩
  · exact ⟨303, 1125, 6, by decide, by decide, rfl⟩
  · exact ⟨115, 1377, 1, by decide, by decide, rfl⟩
  · exact ⟨115, 1377, 2, by decide, by decide, rfl⟩
  · exact ⟨221, 1269, 1, by decide, by decide, rfl⟩
  · exact ⟨221, 1269, 2, by decide, by decide, rfl⟩
  · exact ⟨50, 1408, 1, by decide, by decide, rfl⟩
  · exact ⟨50, 1408, 2, by decide, by decide, rfl⟩
  · exact ⟨42, 1410, 6, by decide, by decide, rfl⟩
  · exact ⟨221, 1269, 3, by decide, by decide, rfl⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases500720 (i : ℕ) (lo : 500720 ≤ i) (hi : i ≤ 500734) : Row i := by
  interval_cases i
  · exact ⟨465, 519, 1, by decide, by decide, rfl⟩
  · exact ⟨465, 519, 2, by decide, by decide, rfl⟩
  · exact ⟨112, 1379, 1, by decide, by decide, rfl⟩
  · exact ⟨112, 1379, 2, by decide, by decide, rfl⟩
  · exact ⟨296, 1140, 1, by decide, by decide, rfl⟩
  · exact ⟨125, 1370, 1, by decide, by decide, rfl⟩
  · exact ⟨153, 1347, 1, by decide, by decide, rfl⟩
  · exact ⟨153, 1347, 2, by decide, by decide, rfl⟩
  · exact ⟨115, 1377, 4, by decide, by decide, rfl⟩
  · exact ⟨451, 610, 1, by decide, by decide, rfl⟩
  · exact ⟨451, 610, 2, by decide, by decide, rfl⟩
  · exact ⟨153, 1347, 3, by decide, by decide, rfl⟩
  · exact ⟨50, 1408, 4, by decide, by decide, rfl⟩
  · exact ⟨441, 666, 1, by decide, by decide, rfl⟩
  · exact ⟨346, 1021, 1, by decide, by decide, rfl⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases500735 (i : ℕ) (lo : 500735 ≤ i) (hi : i ≤ 500749) : Row i := by
  interval_cases i
  · exact ⟨346, 1021, 2, by decide, by decide, rfl⟩
  · exact ⟨9, 1415, 1, by decide, by decide, rfl⟩
  · exact ⟨247, 1230, 1, by decide, by decide, rfl⟩
  · exact ⟨247, 1230, 2, by decide, by decide, rfl⟩
  · exact ⟨346, 1021, 3, by decide, by decide, rfl⟩
  · exact ⟨118, 1375, 1, by decide, by decide, rfl⟩
  · exact ⟨118, 1375, 2, by decide, by decide, rfl⟩
  · exact ⟨99, 1387, 1, by decide, by decide, rfl⟩
  · exact ⟨99, 1387, 2, by decide, by decide, rfl⟩
  · exact ⟨188, 1311, 1, by decide, by decide, rfl⟩
  · exact ⟨335, 1050, 1, by decide, by decide, rfl⟩
  · exact ⟨335, 1050, 2, by decide, by decide, rfl⟩
  · exact ⟨99, 1387, 3, by decide, by decide, rfl⟩
  · exact ⟨281, 1170, 5, by decide, by decide, rfl⟩
  · exact ⟨188, 1311, 3, by decide, by decide, rfl⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 500450 ≤ i) (hi : i ≤ 500749) : Row i := by
  by_cases hb500450 : i ≤ 500464
  · exact cases500450 i (by omega) hb500450
  by_cases hb500465 : i ≤ 500479
  · exact cases500465 i (by omega) hb500465
  by_cases hb500480 : i ≤ 500494
  · exact cases500480 i (by omega) hb500480
  by_cases hb500495 : i ≤ 500509
  · exact cases500495 i (by omega) hb500495
  by_cases hb500510 : i ≤ 500524
  · exact cases500510 i (by omega) hb500510
  by_cases hb500525 : i ≤ 500539
  · exact cases500525 i (by omega) hb500525
  by_cases hb500540 : i ≤ 500554
  · exact cases500540 i (by omega) hb500540
  by_cases hb500555 : i ≤ 500569
  · exact cases500555 i (by omega) hb500555
  by_cases hb500570 : i ≤ 500584
  · exact cases500570 i (by omega) hb500570
  by_cases hb500585 : i ≤ 500599
  · exact cases500585 i (by omega) hb500585
  by_cases hb500600 : i ≤ 500614
  · exact cases500600 i (by omega) hb500600
  by_cases hb500615 : i ≤ 500629
  · exact cases500615 i (by omega) hb500615
  by_cases hb500630 : i ≤ 500644
  · exact cases500630 i (by omega) hb500630
  by_cases hb500645 : i ≤ 500659
  · exact cases500645 i (by omega) hb500645
  by_cases hb500660 : i ≤ 500674
  · exact cases500660 i (by omega) hb500660
  by_cases hb500675 : i ≤ 500689
  · exact cases500675 i (by omega) hb500675
  by_cases hb500690 : i ≤ 500704
  · exact cases500690 i (by omega) hb500690
  by_cases hb500705 : i ≤ 500719
  · exact cases500705 i (by omega) hb500705
  by_cases hb500720 : i ≤ 500734
  · exact cases500720 i (by omega) hb500720
  exact cases500735 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a343387_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hl hh
  exact allCases n hl hh
