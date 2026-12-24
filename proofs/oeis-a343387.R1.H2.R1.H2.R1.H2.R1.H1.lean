import OMAReductions.R_oeis_a343387_R1_H2_R1_H2_R1_H2_R1

-- Fix the fourth power, then test the remaining quadratic expression.
private abbrev Row (i : ℕ) : Prop :=
  ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1)+y^2/4+z^4/16=i

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases500150 (i : ℕ) (lo : 500150 ≤ i) (hi : i ≤ 500164) : Row i := by
  interval_cases i
  · exact ⟨216, 1275, 1, by decide +kernel⟩
  · exact ⟨216, 1275, 2, by decide +kernel⟩
  · exact ⟨199, 1297, 1, by decide +kernel⟩
  · exact ⟨199, 1297, 2, by decide +kernel⟩
  · exact ⟨22, 1413, 1, by decide +kernel⟩
  · exact ⟨22, 1413, 2, by decide +kernel⟩
  · exact ⟨499, 68, 1, by decide +kernel⟩
  · exact ⟨499, 68, 2, by decide +kernel⟩
  · exact ⟨210, 1283, 4, by decide +kernel⟩
  · exact ⟨22, 1413, 3, by decide +kernel⟩
  · exact ⟨101, 1385, 1, by decide +kernel⟩
  · exact ⟨12, 1414, 1, by decide +kernel⟩
  · exact ⟨12, 1414, 2, by decide +kernel⟩
  · exact ⟨60, 1404, 5, by decide +kernel⟩
  · exact ⟨80, 1396, 1, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases500165 (i : ℕ) (lo : 500165 ≤ i) (hi : i ≤ 500179) : Row i := by
  interval_cases i
  · exact ⟨106, 1382, 1, by decide +kernel⟩
  · exact ⟨63, 1403, 1, by decide +kernel⟩
  · exact ⟨63, 1403, 2, by decide +kernel⟩
  · exact ⟨199, 1297, 4, by decide +kernel⟩
  · exact ⟨80, 1396, 3, by decide +kernel⟩
  · exact ⟨280, 1171, 1, by decide +kernel⟩
  · exact ⟨280, 1171, 2, by decide +kernel⟩
  · exact ⟨499, 68, 4, by decide +kernel⟩
  · exact ⟨333, 1054, 1, by decide +kernel⟩
  · exact ⟨491, 261, 1, by decide +kernel⟩
  · exact ⟨491, 261, 2, by decide +kernel⟩
  · exact ⟨29, 1412, 1, by decide +kernel⟩
  · exact ⟨29, 1412, 2, by decide +kernel⟩
  · exact ⟨333, 1054, 3, by decide +kernel⟩
  · exact ⟨491, 261, 3, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases500180 (i : ℕ) (lo : 500180 ≤ i) (hi : i ≤ 500194) : Row i := by
  interval_cases i
  · exact ⟨151, 1348, 1, by decide +kernel⟩
  · exact ⟨151, 1348, 2, by decide +kernel⟩
  · exact ⟨442, 659, 1, by decide +kernel⟩
  · exact ⟨442, 659, 2, by decide +kernel⟩
  · exact ⟨39, 1410, 5, by decide +kernel⟩
  · exact ⟨396, 862, 1, by decide +kernel⟩
  · exact ⟨396, 862, 2, by decide +kernel⟩
  · exact ⟨442, 659, 3, by decide +kernel⟩
  · exact ⟨54, 1406, 5, by decide +kernel⟩
  · exact ⟨333, 1054, 4, by decide +kernel⟩
  · exact ⟨94, 1389, 1, by decide +kernel⟩
  · exact ⟨94, 1389, 2, by decide +kernel⟩
  · exact ⟨29, 1412, 4, by decide +kernel⟩
  · exact ⟨22, 1413, 5, by decide +kernel⟩
  · exact ⟨376, 931, 1, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases500195 (i : ℕ) (lo : 500195 ≤ i) (hi : i ≤ 500209) : Row i := by
  interval_cases i
  · exact ⟨376, 931, 2, by decide +kernel⟩
  · exact ⟨128, 1367, 1, by decide +kernel⟩
  · exact ⟨128, 1367, 2, by decide +kernel⟩
  · exact ⟨442, 659, 4, by decide +kernel⟩
  · exact ⟨376, 931, 3, by decide +kernel⟩
  · exact ⟨356, 992, 1, by decide +kernel⟩
  · exact ⟨427, 734, 1, by decide +kernel⟩
  · exact ⟨327, 1069, 1, by decide +kernel⟩
  · exact ⟨327, 1069, 2, by decide +kernel⟩
  · exact ⟨207, 1287, 1, by decide +kernel⟩
  · exact ⟨207, 1287, 2, by decide +kernel⟩
  · exact ⟨427, 734, 3, by decide +kernel⟩
  · exact ⟨327, 1069, 3, by decide +kernel⟩
  · exact ⟨408, 816, 1, by decide +kernel⟩
  · exact ⟨408, 816, 2, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases500210 (i : ℕ) (lo : 500210 ≤ i) (hi : i ≤ 500224) : Row i := by
  interval_cases i
  · exact ⟨376, 931, 4, by decide +kernel⟩
  · exact ⟨93, 1387, 13, by decide +kernel⟩
  · exact ⟨137, 1360, 1, by decide +kernel⟩
  · exact ⟨13, 1414, 1, by decide +kernel⟩
  · exact ⟨13, 1414, 2, by decide +kernel⟩
  · exact ⟨29, 1412, 5, by decide +kernel⟩
  · exact ⟨51, 1407, 1, by decide +kernel⟩
  · exact ⟨51, 1407, 2, by decide +kernel⟩
  · exact ⟨13, 1414, 3, by decide +kernel⟩
  · exact ⟨151, 1348, 5, by decide +kernel⟩
  · exact ⟨219, 1271, 1, by decide +kernel⟩
  · exact ⟨219, 1271, 2, by decide +kernel⟩
  · exact ⟨252, 1221, 1, by decide +kernel⟩
  · exact ⟨252, 1221, 2, by decide +kernel⟩
  · exact ⟨71, 1400, 1, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases500225 (i : ℕ) (lo : 500225 ≤ i) (hi : i ≤ 500239) : Row i := by
  interval_cases i
  · exact ⟨124, 1370, 1, by decide +kernel⟩
  · exact ⟨78, 1397, 1, by decide +kernel⟩
  · exact ⟨78, 1397, 2, by decide +kernel⟩
  · exact ⟨406, 824, 1, by decide +kernel⟩
  · exact ⟨406, 824, 2, by decide +kernel⟩
  · exact ⟨124, 1370, 3, by decide +kernel⟩
  · exact ⟨78, 1397, 3, by decide +kernel⟩
  · exact ⟨51, 1407, 4, by decide +kernel⟩
  · exact ⟨406, 824, 3, by decide +kernel⟩
  · exact ⟨182, 1317, 1, by decide +kernel⟩
  · exact ⟨182, 1317, 2, by decide +kernel⟩
  · exact ⟨132, 1364, 1, by decide +kernel⟩
  · exact ⟨132, 1364, 2, by decide +kernel⟩
  · exact ⟨252, 1221, 4, by decide +kernel⟩
  · exact ⟨182, 1317, 3, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases500240 (i : ℕ) (lo : 500240 ≤ i) (hi : i ≤ 500254) : Row i := by
  interval_cases i
  · exact ⟨468, 495, 1, by decide +kernel⟩
  · exact ⟨195, 1302, 1, by decide +kernel⟩
  · exact ⟨195, 1302, 2, by decide +kernel⟩
  · exact ⟨207, 1287, 5, by decide +kernel⟩
  · exact ⟨406, 824, 4, by decide +kernel⟩
  · exact ⟨66, 1402, 1, by decide +kernel⟩
  · exact ⟨23, 1413, 1, by decide +kernel⟩
  · exact ⟨23, 1413, 2, by decide +kernel⟩
  · exact ⟨145, 1353, 8, by decide +kernel⟩
  · exact ⟨244, 1234, 1, by decide +kernel⟩
  · exact ⟨35, 1411, 1, by decide +kernel⟩
  · exact ⟨35, 1411, 2, by decide +kernel⟩
  · exact ⟨114, 1377, 1, by decide +kernel⟩
  · exact ⟨498, 114, 1, by decide +kernel⟩
  · exact ⟨498, 114, 2, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases500255 (i : ℕ) (lo : 500255 ≤ i) (hi : i ≤ 500269) : Row i := by
  interval_cases i
  · exact ⟨35, 1411, 3, by decide +kernel⟩
  · exact ⟨405, 828, 1, by decide +kernel⟩
  · exact ⟨405, 828, 2, by decide +kernel⟩
  · exact ⟨498, 114, 3, by decide +kernel⟩
  · exact ⟨219, 1271, 5, by decide +kernel⟩
  · exact ⟨96, 1388, 1, by decide +kernel⟩
  · exact ⟨96, 1388, 2, by decide +kernel⟩
  · exact ⟨23, 1413, 4, by decide +kernel⟩
  · exact ⟨71, 1400, 5, by decide +kernel⟩
  · exact ⟨124, 1370, 5, by decide +kernel⟩
  · exact ⟨96, 1388, 3, by decide +kernel⟩
  · exact ⟨355, 995, 1, by decide +kernel⟩
  · exact ⟨355, 995, 2, by decide +kernel⟩
  · exact ⟨117, 1375, 1, by decide +kernel⟩
  · exact ⟨14, 1414, 1, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases500270 (i : ℕ) (lo : 500270 ≤ i) (hi : i ≤ 500284) : Row i := by
  interval_cases i
  · exact ⟨14, 1414, 2, by decide +kernel⟩
  · exact ⟨355, 995, 3, by decide +kernel⟩
  · exact ⟨405, 828, 4, by decide +kernel⟩
  · exact ⟨448, 626, 1, by decide +kernel⟩
  · exact ⟨111, 1379, 1, by decide +kernel⟩
  · exact ⟨111, 1379, 2, by decide +kernel⟩
  · exact ⟨424, 748, 1, by decide +kernel⟩
  · exact ⟨424, 748, 2, by decide +kernel⟩
  · exact ⟨448, 626, 3, by decide +kernel⟩
  · exact ⟨111, 1379, 3, by decide +kernel⟩
  · exact ⟨44, 1409, 1, by decide +kernel⟩
  · exact ⟨44, 1409, 2, by decide +kernel⟩
  · exact ⟨355, 995, 4, by decide +kernel⟩
  · exact ⟨327, 1069, 6, by decide +kernel⟩
  · exact ⟨117, 1375, 4, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases500285 (i : ℕ) (lo : 500285 ≤ i) (hi : i ≤ 500299) : Row i := by
  interval_cases i
  · exact ⟨44, 1409, 3, by decide +kernel⟩
  · exact ⟨444, 648, 7, by decide +kernel⟩
  · exact ⟨92, 1390, 7, by decide +kernel⟩
  · exact ⟨103, 1384, 1, by decide +kernel⟩
  · exact ⟨320, 1086, 1, by decide +kernel⟩
  · exact ⟨310, 1109, 1, by decide +kernel⟩
  · exact ⟨310, 1109, 2, by decide +kernel⟩
  · exact ⟨424, 748, 4, by decide +kernel⟩
  · exact ⟨103, 1384, 3, by decide +kernel⟩
  · exact ⟨233, 1251, 1, by decide +kernel⟩
  · exact ⟨233, 1251, 2, by decide +kernel⟩
  · exact ⟨30, 1412, 1, by decide +kernel⟩
  · exact ⟨30, 1412, 2, by decide +kernel⟩
  · exact ⟨74, 1397, 12, by decide +kernel⟩
  · exact ⟨233, 1251, 3, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases500300 (i : ℕ) (lo : 500300 ≤ i) (hi : i ≤ 500314) : Row i := by
  interval_cases i
  · exact ⟨216, 1275, 7, by decide +kernel⟩
  · exact ⟨30, 1412, 3, by decide +kernel⟩
  · exact ⟨445, 643, 1, by decide +kernel⟩
  · exact ⟨445, 643, 2, by decide +kernel⟩
  · exact ⟨200, 1296, 1, by decide +kernel⟩
  · exact ⟨40, 1410, 1, by decide +kernel⟩
  · exact ⟨40, 1410, 2, by decide +kernel⟩
  · exact ⟨445, 643, 3, by decide +kernel⟩
  · exact ⟨183, 1316, 1, by decide +kernel⟩
  · exact ⟨493, 230, 1, by decide +kernel⟩
  · exact ⟨204, 1291, 1, by decide +kernel⟩
  · exact ⟨204, 1291, 2, by decide +kernel⟩
  · exact ⟨412, 800, 1, by decide +kernel⟩
  · exact ⟨231, 1254, 1, by decide +kernel⟩
  · exact ⟨231, 1254, 2, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases500315 (i : ℕ) (lo : 500315 ≤ i) (hi : i ≤ 500329) : Row i := by
  interval_cases i
  · exact ⟨204, 1291, 3, by decide +kernel⟩
  · exact ⟨63, 1403, 7, by decide +kernel⟩
  · exact ⟨412, 800, 3, by decide +kernel⟩
  · exact ⟨237, 1245, 1, by decide +kernel⟩
  · exact ⟨237, 1245, 2, by decide +kernel⟩
  · exact ⟨48, 1408, 1, by decide +kernel⟩
  · exact ⟨48, 1408, 2, by decide +kernel⟩
  · exact ⟨120, 1373, 1, by decide +kernel⟩
  · exact ⟨120, 1373, 2, by decide +kernel⟩
  · exact ⟨183, 1316, 4, by decide +kernel⟩
  · exact ⟨149, 1350, 1, by decide +kernel⟩
  · exact ⟨149, 1350, 2, by decide +kernel⟩
  · exact ⟨120, 1373, 3, by decide +kernel⟩
  · exact ⟨412, 800, 4, by decide +kernel⟩
  · exact ⟨15, 1414, 1, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases500330 (i : ℕ) (lo : 500330 ≤ i) (hi : i ≤ 500344) : Row i := by
  interval_cases i
  · exact ⟨15, 1414, 2, by decide +kernel⟩
  · exact ⟨35, 1411, 6, by decide +kernel⟩
  · exact ⟨499, 73, 1, by decide +kernel⟩
  · exact ⟨166, 1334, 1, by decide +kernel⟩
  · exact ⟨108, 1381, 1, by decide +kernel⟩
  · exact ⟨108, 1381, 2, by decide +kernel⟩
  · exact ⟨165, 1335, 1, by decide +kernel⟩
  · exact ⟨165, 1335, 2, by decide +kernel⟩
  · exact ⟨166, 1334, 3, by decide +kernel⟩
  · exact ⟨108, 1381, 3, by decide +kernel⟩
  · exact ⟨168, 1332, 1, by decide +kernel⟩
  · exact ⟨214, 1278, 1, by decide +kernel⟩
  · exact ⟨24, 1413, 1, by decide +kernel⟩
  · exact ⟨24, 1413, 2, by decide +kernel⟩
  · exact ⟨136, 1361, 1, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases500345 (i : ℕ) (lo : 500345 ≤ i) (hi : i ≤ 500359) : Row i := by
  interval_cases i
  · exact ⟨211, 1282, 1, by decide +kernel⟩
  · exact ⟨98, 1387, 1, by decide +kernel⟩
  · exact ⟨98, 1387, 2, by decide +kernel⟩
  · exact ⟨403, 836, 1, by decide +kernel⟩
  · exact ⟨403, 836, 2, by decide +kernel⟩
  · exact ⟨58, 1405, 1, by decide +kernel⟩
  · exact ⟨58, 1405, 2, by decide +kernel⟩
  · exact ⟨229, 1257, 1, by decide +kernel⟩
  · exact ⟨229, 1257, 2, by decide +kernel⟩
  · exact ⟨448, 626, 6, by decide +kernel⟩
  · exact ⟨58, 1405, 3, by decide +kernel⟩
  · exact ⟨163, 1337, 1, by decide +kernel⟩
  · exact ⟨163, 1337, 2, by decide +kernel⟩
  · exact ⟨24, 1413, 4, by decide +kernel⟩
  · exact ⟨48, 1408, 5, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases500360 (i : ℕ) (lo : 500360 ≤ i) (hi : i ≤ 500374) : Row i := by
  interval_cases i
  · exact ⟨69, 1401, 1, by decide +kernel⟩
  · exact ⟨239, 1242, 1, by decide +kernel⟩
  · exact ⟨490, 277, 1, by decide +kernel⟩
  · exact ⟨490, 277, 2, by decide +kernel⟩
  · exact ⟨246, 1231, 1, by decide +kernel⟩
  · exact ⟨170, 1330, 1, by decide +kernel⟩
  · exact ⟨170, 1330, 2, by decide +kernel⟩
  · exact ⟨490, 277, 3, by decide +kernel⟩
  · exact ⟨61, 1404, 1, by decide +kernel⟩
  · exact ⟨55, 1406, 1, by decide +kernel⟩
  · exact ⟨55, 1406, 2, by decide +kernel⟩
  · exact ⟨499, 73, 5, by decide +kernel⟩
  · exact ⟨345, 1023, 1, by decide +kernel⟩
  · exact ⟨162, 1338, 1, by decide +kernel⟩
  · exact ⟨196, 1301, 1, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases500375 (i : ℕ) (lo : 500375 ≤ i) (hi : i ≤ 500389) : Row i := by
  interval_cases i
  · exact ⟨196, 1301, 2, by decide +kernel⟩
  · exact ⟨69, 1401, 4, by decide +kernel⟩
  · exact ⟨345, 1023, 3, by decide +kernel⟩
  · exact ⟨162, 1338, 3, by decide +kernel⟩
  · exact ⟨196, 1301, 3, by decide +kernel⟩
  · exact ⟨265, 1199, 1, by decide +kernel⟩
  · exact ⟨217, 1274, 1, by decide +kernel⟩
  · exact ⟨217, 1274, 2, by decide +kernel⟩
  · exact ⟨136, 1361, 5, by decide +kernel⟩
  · exact ⟨171, 1329, 1, by decide +kernel⟩
  · exact ⟨171, 1329, 2, by decide +kernel⟩
  · exact ⟨184, 1315, 1, by decide +kernel⟩
  · exact ⟨184, 1315, 2, by decide +kernel⟩
  · exact ⟨473, 456, 1, by decide +kernel⟩
  · exact ⟨473, 456, 2, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases500390 (i : ℕ) (lo : 500390 ≤ i) (hi : i ≤ 500404) : Row i := by
  interval_cases i
  · exact ⟨131, 1365, 1, by decide +kernel⟩
  · exact ⟨131, 1365, 2, by decide +kernel⟩
  · exact ⟨444, 648, 8, by decide +kernel⟩
  · exact ⟨16, 1414, 1, by decide +kernel⟩
  · exact ⟨36, 1411, 1, by decide +kernel⟩
  · exact ⟨36, 1411, 2, by decide +kernel⟩
  · exact ⟨469, 488, 1, by decide +kernel⟩
  · exact ⟨469, 488, 2, by decide +kernel⟩
  · exact ⟨16, 1414, 3, by decide +kernel⟩
  · exact ⟨36, 1411, 3, by decide +kernel⟩
  · exact ⟨74, 1399, 1, by decide +kernel⟩
  · exact ⟨74, 1399, 2, by decide +kernel⟩
  · exact ⟨494, 213, 1, by decide +kernel⟩
  · exact ⟨494, 213, 2, by decide +kernel⟩
  · exact ⟨148, 1351, 1, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases500405 (i : ℕ) (lo : 500405 ≤ i) (hi : i ≤ 500419) : Row i := by
  interval_cases i
  · exact ⟨148, 1351, 2, by decide +kernel⟩
  · exact ⟨141, 1357, 1, by decide +kernel⟩
  · exact ⟨141, 1357, 2, by decide +kernel⟩
  · exact ⟨172, 1328, 1, by decide +kernel⟩
  · exact ⟨172, 1328, 2, by decide +kernel⟩
  · exact ⟨36, 1411, 4, by decide +kernel⟩
  · exact ⟨141, 1357, 3, by decide +kernel⟩
  · exact ⟨227, 1260, 1, by decide +kernel⟩
  · exact ⟨227, 1260, 2, by decide +kernel⟩
  · exact ⟨123, 1371, 1, by decide +kernel⟩
  · exact ⟨123, 1371, 2, by decide +kernel⟩
  · exact ⟨74, 1399, 4, by decide +kernel⟩
  · exact ⟨227, 1260, 3, by decide +kernel⟩
  · exact ⟨494, 213, 4, by decide +kernel⟩
  · exact ⟨123, 1371, 3, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases500420 (i : ℕ) (lo : 500420 ≤ i) (hi : i ≤ 500434) : Row i := by
  interval_cases i
  · exact ⟨31, 1412, 1, by decide +kernel⟩
  · exact ⟨254, 1218, 1, by decide +kernel⟩
  · exact ⟨64, 1403, 1, by decide +kernel⟩
  · exact ⟨64, 1403, 2, by decide +kernel⟩
  · exact ⟨52, 1407, 1, by decide +kernel⟩
  · exact ⟨52, 1407, 2, by decide +kernel⟩
  · exact ⟨311, 1107, 1, by decide +kernel⟩
  · exact ⟨311, 1107, 2, by decide +kernel⟩
  · exact ⟨227, 1260, 4, by decide +kernel⟩
  · exact ⟨85, 1394, 1, by decide +kernel⟩
  · exact ⟨378, 925, 1, by decide +kernel⟩
  · exact ⟨378, 925, 2, by decide +kernel⟩
  · exact ⟨105, 1383, 1, by decide +kernel⟩
  · exact ⟨105, 1383, 2, by decide +kernel⟩
  · exact ⟨436, 691, 1, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases500435 (i : ℕ) (lo : 500435 ≤ i) (hi : i ≤ 500449) : Row i := by
  interval_cases i
  · exact ⟨436, 691, 2, by decide +kernel⟩
  · exact ⟨89, 1392, 1, by decide +kernel⟩
  · exact ⟨89, 1392, 2, by decide +kernel⟩
  · exact ⟨64, 1403, 4, by decide +kernel⟩
  · exact ⟨436, 691, 3, by decide +kernel⟩
  · exact ⟨418, 775, 1, by decide +kernel⟩
  · exact ⟨418, 775, 2, by decide +kernel⟩
  · exact ⟨25, 1413, 1, by decide +kernel⟩
  · exact ⟨25, 1413, 2, by decide +kernel⟩
  · exact ⟨499, 76, 1, by decide +kernel⟩
  · exact ⟨499, 76, 2, by decide +kernel⟩
  · exact ⟨328, 1067, 1, by decide +kernel⟩
  · exact ⟨328, 1067, 2, by decide +kernel⟩
  · exact ⟨105, 1383, 4, by decide +kernel⟩
  · exact ⟨100, 1386, 1, by decide +kernel⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 500150 ≤ i) (hi : i ≤ 500449) : Row i := by
  by_cases hb500150 : i ≤ 500164
  · exact cases500150 i (by omega) hb500150
  by_cases hb500165 : i ≤ 500179
  · exact cases500165 i (by omega) hb500165
  by_cases hb500180 : i ≤ 500194
  · exact cases500180 i (by omega) hb500180
  by_cases hb500195 : i ≤ 500209
  · exact cases500195 i (by omega) hb500195
  by_cases hb500210 : i ≤ 500224
  · exact cases500210 i (by omega) hb500210
  by_cases hb500225 : i ≤ 500239
  · exact cases500225 i (by omega) hb500225
  by_cases hb500240 : i ≤ 500254
  · exact cases500240 i (by omega) hb500240
  by_cases hb500255 : i ≤ 500269
  · exact cases500255 i (by omega) hb500255
  by_cases hb500270 : i ≤ 500284
  · exact cases500270 i (by omega) hb500270
  by_cases hb500285 : i ≤ 500299
  · exact cases500285 i (by omega) hb500285
  by_cases hb500300 : i ≤ 500314
  · exact cases500300 i (by omega) hb500300
  by_cases hb500315 : i ≤ 500329
  · exact cases500315 i (by omega) hb500315
  by_cases hb500330 : i ≤ 500344
  · exact cases500330 i (by omega) hb500330
  by_cases hb500345 : i ≤ 500359
  · exact cases500345 i (by omega) hb500345
  by_cases hb500360 : i ≤ 500374
  · exact cases500360 i (by omega) hb500360
  by_cases hb500375 : i ≤ 500389
  · exact cases500375 i (by omega) hb500375
  by_cases hb500390 : i ≤ 500404
  · exact cases500390 i (by omega) hb500390
  by_cases hb500405 : i ≤ 500419
  · exact cases500405 i (by omega) hb500405
  by_cases hb500420 : i ≤ 500434
  · exact cases500420 i (by omega) hb500420
  exact cases500435 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a343387_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi
  exact allCases n (by omega) hhi
