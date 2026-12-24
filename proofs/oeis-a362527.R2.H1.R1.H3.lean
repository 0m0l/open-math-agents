import OMAReductions.R_oeis_a362527_R2_H1_R1

-- Retrigger check-proof after GitHub rate limiting

-- Step oeis-a362527.R2.H1.R1.H3: shorter gap-compressed replacement of the proof on main
-- Credit: @thread3d; gap-compressed H3 certificate

open Nat OMA.S_oeis_a362527

namespace OMA.R_oeis_a362527_R2_H1_R1

/-- The largest prime not exceeding `m`, as a computable function. -/
private def nextPrime (m : ℕ) : ℕ :=
  Nat.findGreatest (fun p => p.Prime) m

private lemma sSup_prime_eq_findGreatest (m : ℕ) (hm : 2 ≤ m) :
    sSup {p : ℕ | p.Prime ∧ p ≤ m} = nextPrime m := by
  let g := nextPrime m
  have hg_mem : g.Prime ∧ g ≤ m :=
    ⟨Nat.findGreatest_spec (P := fun p => p.Prime) (n := m) (m := 2) hm Nat.prime_two,
      Nat.findGreatest_le (P := fun p => p.Prime) m⟩
  apply le_antisymm
  · refine csSup_le ?_ ?_
    · exact ⟨2, Nat.prime_two, hm⟩
    · intro p hp
      unfold nextPrime
      exact Nat.le_findGreatest hp.2 hp.1
  · apply le_csSup
    · exact ⟨m, fun p hp => hp.2⟩
    · exact hg_mem

private theorem cutoff (n : ℕ) (hn : 1 ≤ n) :
    a (n + 1) = sSup {p : ℕ | p.Prime ∧ p ≤ a n + n} := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 1 t]
  rfl

private theorem a_succ (n : ℕ) (hn : 1 ≤ n) :
    a (n + 1) = nextPrime (a n + n) := by
  rw [cutoff n hn]
  apply sSup_prime_eq_findGreatest
  exact le_trans (OMA.R_oeis_a362527_R2.prime_at hn).two_le (Nat.le_add_right _ _)

/-- The computed values `a 1025, ..., a 1537`. -/
private def gaps : List ℕ := [
  1000, 1022, 1018, 1020, 1028, 1020, 1020, 1024, 1014, 1034, 1000, 1026, 1032, 1010, 1024, 1038,
  1038, 1032, 1038, 1034, 1036, 1022, 1042, 1040, 1024, 1044, 1040, 1050, 1050, 1050, 1042, 1034,
  1036, 1056, 1050, 1050, 1040, 1038, 1044, 1026, 1054, 1052, 1060, 1064, 1066, 1070, 1054, 1070,
  1072, 1058, 1074, 1068, 1072, 1070, 1062, 1080, 1080, 1078, 1058, 1080, 1060, 1080, 1082, 1080,
  1078, 1064, 1074, 1066, 1086, 1092, 1092, 1086, 1088, 1092, 1092, 1096, 1100, 1102, 1092, 1100,
  1086, 1096, 1086, 1098, 1106, 1110, 1096, 1110, 1092, 1110, 1100, 1098, 1108, 1116, 1118, 1102,
  1116, 1092, 1110, 1122, 1124, 1120, 1124, 1126, 1110, 1106, 1116, 1110, 1132, 1106, 1126, 1130,
  1080, 1120, 1136, 1110, 1122, 1132, 1128, 1130, 1132, 1134, 1146, 1134, 1140, 1130, 1140, 1140,
  1144, 1152, 1140, 1136, 1144, 1158, 1152, 1160, 1156, 1160, 1158, 1164, 1162, 1166, 1158, 1156,
  1166, 1162, 1160, 1150, 1172, 1170, 1174, 1176, 1170, 1178, 1176, 1176, 1174, 1166, 1174, 1166,
  1180, 1170, 1148, 1188, 1180, 1164, 1190, 1188, 1180, 1172, 1188, 1192, 1194, 1196, 1176, 1194,
  1170, 1194, 1194, 1198, 1194, 1188, 1200, 1208, 1194, 1204, 1196, 1210, 1200, 1208, 1206, 1200,
  1204, 1218, 1202, 1216, 1214, 1200, 1216, 1202, 1210, 1184, 1224, 1224, 1228, 1224, 1224, 1232,
  1224, 1224, 1216, 1224, 1224, 1226, 1224, 1240, 1232, 1240, 1208, 1228, 1244, 1234, 1244, 1248,
  1234, 1248, 1218, 1232, 1240, 1250, 1246, 1254, 1248, 1244, 1254, 1260, 1254, 1252, 1230, 1248,
  1262, 1260, 1240, 1260, 1256, 1254, 1270, 1260, 1260, 1248, 1272, 1274, 1272, 1272, 1260, 1270,
  1280, 1272, 1276, 1280, 1270, 1278, 1280, 1264, 1278, 1274, 1260, 1290, 1284, 1282, 1292, 1290,
  1282, 1290, 1286, 1294, 1298, 1302, 1300, 1304, 1296, 1278, 1302, 1266, 1290, 1302, 1308, 1312,
  1310, 1308, 1294, 1314, 1310, 1314, 1318, 1314, 1298, 1308, 1314, 1324, 1322, 1318, 1326, 1328,
  1318, 1328, 1320, 1326, 1330, 1328, 1330, 1326, 1322, 1278, 1326, 1338, 1288, 1328, 1342, 1338,
  1344, 1340, 1338, 1348, 1346, 1348, 1346, 1344, 1350, 1342, 1344, 1356, 1340, 1350, 1356, 1350,
  1348, 1334, 1362, 1330, 1356, 1340, 1362, 1368, 1360, 1350, 1358, 1372, 1362, 1346, 1356, 1368,
  1348, 1364, 1368, 1360, 1370, 1366, 1376, 1374, 1356, 1330, 1386, 1388, 1386, 1386, 1372, 1392,
  1386, 1392, 1392, 1388, 1386, 1386, 1398, 1396, 1394, 1396, 1382, 1398, 1402, 1404, 1400, 1408,
  1388, 1384, 1394, 1384, 1388, 1410, 1404, 1414, 1400, 1392, 1414, 1418, 1390, 1422, 1418, 1408,
  1410, 1412, 1422, 1426, 1410, 1424, 1416, 1422, 1416, 1432, 1398, 1424, 1428, 1408, 1424, 1428,
  1428, 1440, 1440, 1444, 1442, 1428, 1426, 1442, 1444, 1448, 1446, 1452, 1428, 1432, 1428, 1434,
  1452, 1448, 1456, 1406, 1446, 1458, 1414, 1440, 1460, 1462, 1460, 1456, 1460, 1462, 1466, 1470,
  1452, 1452, 1468, 1472, 1462, 1476, 1478, 1456, 1476, 1472, 1482, 1458, 1468, 1442, 1470, 1488,
  1474, 1478, 1488, 1492, 1478, 1482, 1488, 1482, 1492, 1484, 1486, 1500, 1496, 1500, 1498, 1472,
  1504, 1488, 1476, 1490, 1506, 1504, 1506, 1496, 1482, 1512, 1500, 1494, 1512, 1504, 1518, 1502,
  1486, 1484, 1498, 1512, 1514, 1516, 1520, 1528, 1508, 1528, 1520, 1492, 1530, 1532, 1530, 1530
]

private def buildVals (start : ℕ) : List ℕ → List ℕ
  | [] => [start]
  | g :: gs => start :: buildVals (start + g) gs

private def vals : List ℕ := buildVals 516091 gaps

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem vals_ok : ∀ j : ℕ, j < 512 →
    nextPrime (vals.getD j 0 + (1025 + j)) = vals.getD (j + 1) 0 ∧
      vals.getD j 0 < vals.getD (j + 1) 0 := by
  intro j hj
  interval_cases j <;>
    simp only [vals, buildVals, gaps, List.getD_cons_zero, List.getD_cons_succ]
  all_goals constructor
  all_goals first
    | (unfold nextPrime
       rw [Nat.findGreatest_eq_iff]
       refine ⟨by norm_num, fun _ => by norm_num, ?_⟩
       intro n h1 h2
       first | omega | (interval_cases n <;> norm_num))
    | norm_num

set_option maxRecDepth 1000000 in
private theorem vals_zero : vals.getD 0 0 = 516091 := by
  simp only [vals, buildVals, gaps, List.getD_cons_zero]

set_option maxRecDepth 1000000 in
private theorem vals_last : vals.getD 512 0 = 1166041 := by
  simp only [vals, buildVals, gaps, List.getD_cons_zero, List.getD_cons_succ]

end OMA.R_oeis_a362527_R2_H1_R1

theorem OMA.solution : OMA.R_oeis_a362527_R2_H1_R1.H3 := by
  unfold OMA.R_oeis_a362527_R2_H1_R1.H3
  intro hstart
  open OMA.R_oeis_a362527_R2_H1_R1 in
  have hvals : ∀ j ≤ 512, OMA.S_oeis_a362527.a (1025 + j) =
      OMA.R_oeis_a362527_R2_H1_R1.vals.getD j 0 := by
    intro j hj
    induction j with
    | zero =>
        rw [show 1025 + 0 = 1025 by omega, hstart, vals_zero]
    | succ j ih =>
        have hprev := ih (by omega)
        have hstep := (OMA.R_oeis_a362527_R2_H1_R1.vals_ok j (by omega)).1
        rw [show 1025 + (j + 1) = (1025 + j) + 1 by omega]
        rw [OMA.R_oeis_a362527_R2_H1_R1.a_succ (1025 + j) (by omega)]
        rw [hprev, hstep]
  constructor
  · have h := hvals 512 (le_refl 512)
    rw [show 1025 + 512 = 1537 by omega] at h
    rw [h, OMA.R_oeis_a362527_R2_H1_R1.vals_last]
  · intro i hi1 hi2
    let j := i - 1025
    have hj : j < 512 := by omega
    have hi : i = 1025 + j := by omega
    have hi' : i + 1 = 1025 + (j + 1) := by omega
    rw [hi, hvals j (by omega)]
    have hnext : OMA.S_oeis_a362527.a (1025 + j + 1) =
        OMA.R_oeis_a362527_R2_H1_R1.vals.getD (j + 1) 0 := by
      rw [show 1025 + j + 1 = 1025 + (j + 1) by omega, hvals (j + 1) (by omega)]
    rw [hnext]
    exact (OMA.R_oeis_a362527_R2_H1_R1.vals_ok j hj).2
