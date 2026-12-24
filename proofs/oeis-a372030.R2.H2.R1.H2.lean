import OMAReductions.R_oeis_a372030_R2_H2_R1

/-!
Proof of `oeis-a372030.R2.H2.R1.H2`:
Verifies `100 * ∑ i ∈ Icc 1 n, |61 * a (2*i) - 98*i| ≤ 61 * (49*n/61)^2` for all `249 ≤ n ≤ 1150`
using a precomputed certificate of `a(2*1), ..., a(2*1150)` checked in linear time by a bitmask +
Okasaki queue verifier (`decide +kernel`).
-/

namespace Proof_oeis_a372030_R2_H2_R1_H2

open OMA.S_oeis_a372030 Finset

private def cert : List ℕ :=
[
  2, 4, 5, 7, 9, 12, 10, 13, 14, 19, 16, 21, 22, 24, 23, 27, 26, 29, 30, 32,
  35, 36, 37, 38, 42, 44, 45, 47, 48, 49, 50, 53, 54, 57, 56, 58, 60, 62, 61, 64,
  67, 65, 69, 70, 73, 74, 76, 77, 78, 79, 81, 85, 86, 88, 89, 93, 90, 95, 97, 98,
  99, 101, 104, 105, 107, 108, 109, 110, 113, 112, 114, 117, 119, 120, 122, 123, 126, 127, 124, 128,
  130, 131, 134, 135, 136, 138, 139, 141, 142, 146, 145, 148, 149, 153, 150, 154, 157, 155, 159, 160,
  163, 164, 165, 166, 169, 170, 172, 174, 176, 177, 178, 181, 182, 183, 184, 186, 189, 190, 191, 193,
  194, 201, 197, 202, 199, 204, 205, 208, 209, 210, 212, 215, 213, 217, 214, 220, 221, 223, 224, 227,
  228, 230, 232, 235, 234, 237, 238, 241, 242, 243, 244, 246, 247, 250, 249, 253, 254, 255, 257, 258,
  259, 261, 263, 264, 265, 267, 268, 269, 275, 276, 277, 278, 279, 280, 282, 283, 285, 286, 288, 289,
  290, 292, 293, 295, 297, 301, 299, 302, 304, 306, 305, 307, 310, 311, 312, 315, 314, 318, 316, 319,
  325, 320, 327, 328, 329, 333, 331, 334, 335, 337, 338, 340, 342, 343, 346, 347, 348, 349, 353, 354,
  355, 357, 358, 359, 360, 362, 363, 366, 364, 371, 372, 374, 373, 377, 378, 381, 382, 384, 383, 385,
  387, 389, 390, 392, 393, 394, 397, 398, 402, 403, 405, 410, 406, 408, 407, 411, 413, 414, 415, 418,
  421, 423, 425, 426, 427, 429, 430, 431, 433, 436, 434, 438, 439, 440, 441, 445, 447, 449, 446, 452,
  453, 454, 457, 458, 459, 460, 462, 464, 465, 466, 471, 474, 472, 478, 473, 480, 476, 481, 482, 484,
  485, 488, 487, 490, 491, 493, 494, 495, 499, 502, 501, 503, 504, 507, 505, 508, 511, 514, 512, 516,
  517, 518, 522, 523, 524, 526, 527, 529, 528, 530, 532, 534, 537, 538, 539, 542, 545, 543, 546, 550,
  548, 554, 551, 552, 556, 557, 558, 561, 562, 565, 567, 569, 568, 570, 572, 573, 576, 577, 579, 580,
  582, 581, 585, 587, 588, 589, 590, 592, 594, 595, 597, 596, 601, 603, 604, 605, 606, 607, 608, 615,
  609, 617, 616, 618, 620, 622, 624, 625, 627, 629, 626, 630, 631, 632, 633, 639, 640, 638, 643, 644,
  645, 646, 647, 649, 651, 653, 655, 656, 657, 659, 660, 663, 664, 666, 665, 667, 671, 672, 674, 675,
  676, 677, 680, 683, 681, 684, 686, 687, 689, 690, 691, 694, 695, 697, 696, 698, 701, 702, 703, 704,
  706, 707, 708, 712, 713, 715, 718, 719, 722, 720, 724, 725, 728, 729, 730, 733, 734, 739, 735, 737,
  741, 742, 743, 744, 747, 746, 748, 749, 752, 754, 757, 758, 760, 762, 764, 766, 767, 768, 770, 772,
  773, 779, 775, 778, 776, 780, 781, 785, 786, 788, 787, 790, 791, 796, 794, 797, 798, 799, 800, 802,
  804, 808, 809, 810, 812, 813, 814, 815, 816, 820, 819, 821, 822, 823, 825, 827, 832, 834, 833, 835,
  838, 840, 839, 842, 843, 844, 845, 848, 846, 849, 854, 856, 857, 858, 861, 862, 863, 864, 868, 867,
  870, 874, 872, 873, 876, 881, 877, 883, 878, 885, 886, 888, 889, 891, 893, 894, 895, 898, 896, 900,
  899, 901, 905, 906, 908, 909, 912, 913, 914, 916, 918, 920, 919, 924, 927, 928, 929, 930, 931, 933,
  934, 937, 935, 939, 940, 942, 943, 944, 948, 950, 951, 952, 953, 955, 958, 959, 961, 962, 965, 964,
  966, 967, 970, 974, 975, 976, 977, 978, 982, 979, 983, 986, 985, 987, 989, 990, 991, 993, 998, 994,
  999, 1000, 1002, 1003, 1005, 1006, 1008, 1010, 1011, 1013, 1014, 1018, 1019, 1020, 1022, 1024, 1027, 1028, 1029, 1031,
  1032, 1033, 1034, 1035, 1039, 1038, 1040, 1042, 1043, 1046, 1048, 1049, 1050, 1052, 1053, 1054, 1056, 1057, 1060, 1063,
  1066, 1067, 1070, 1071, 1074, 1072, 1076, 1075, 1077, 1079, 1082, 1083, 1084, 1085, 1086, 1088, 1089, 1090, 1091, 1093,
  1096, 1097, 1098, 1100, 1104, 1102, 1105, 1106, 1109, 1107, 1110, 1111, 1112, 1113, 1121, 1122, 1123, 1125, 1127, 1129,
  1128, 1131, 1130, 1133, 1135, 1136, 1137, 1138, 1140, 1142, 1143, 1146, 1145, 1148, 1147, 1152, 1154, 1155, 1156, 1158,
  1159, 1160, 1161, 1164, 1168, 1169, 1172, 1173, 1174, 1175, 1176, 1178, 1179, 1183, 1185, 1186, 1187, 1189, 1188, 1190,
  1192, 1194, 1196, 1197, 1198, 1199, 1200, 1202, 1203, 1206, 1207, 1208, 1209, 1212, 1214, 1217, 1221, 1218, 1222, 1225,
  1224, 1229, 1228, 1230, 1231, 1235, 1233, 1238, 1239, 1240, 1242, 1243, 1244, 1246, 1245, 1247, 1250, 1251, 1252, 1256,
  1254, 1258, 1257, 1259, 1263, 1267, 1264, 1268, 1270, 1271, 1273, 1275, 1277, 1278, 1279, 1281, 1282, 1280, 1286, 1287,
  1289, 1291, 1290, 1292, 1294, 1295, 1298, 1300, 1299, 1301, 1302, 1304, 1305, 1310, 1309, 1312, 1313, 1314, 1315, 1319,
  1321, 1322, 1324, 1325, 1328, 1327, 1330, 1332, 1334, 1335, 1336, 1339, 1340, 1337, 1341, 1345, 1346, 1347, 1348, 1349,
  1350, 1353, 1355, 1356, 1357, 1362, 1363, 1364, 1367, 1368, 1369, 1370, 1373, 1374, 1376, 1377, 1378, 1381, 1383, 1385,
  1384, 1387, 1388, 1389, 1390, 1391, 1393, 1394, 1396, 1397, 1400, 1401, 1403, 1405, 1404, 1407, 1410, 1411, 1409, 1416,
  1412, 1417, 1418, 1419, 1420, 1425, 1421, 1424, 1428, 1430, 1434, 1435, 1437, 1436, 1438, 1439, 1442, 1445, 1443, 1446,
  1447, 1449, 1450, 1454, 1451, 1456, 1457, 1458, 1459, 1461, 1464, 1465, 1469, 1471, 1472, 1473, 1474, 1475, 1476, 1477,
  1482, 1483, 1484, 1486, 1488, 1489, 1490, 1491, 1493, 1494, 1495, 1497, 1498, 1500, 1502, 1504, 1503, 1507, 1508, 1509,
  1513, 1515, 1514, 1516, 1519, 1521, 1522, 1524, 1525, 1527, 1529, 1530, 1533, 1532, 1535, 1536, 1537, 1541, 1542, 1543,
  1544, 1545, 1546, 1548, 1549, 1554, 1552, 1555, 1556, 1558, 1561, 1562, 1563, 1567, 1566, 1569, 1571, 1572, 1573, 1576,
  1580, 1574, 1581, 1584, 1582, 1586, 1587, 1588, 1589, 1591, 1592, 1594, 1595, 1596, 1597, 1598, 1600, 1601, 1603, 1607,
  1606, 1608, 1610, 1614, 1612, 1616, 1617, 1619, 1620, 1621, 1622, 1624, 1623, 1629, 1632, 1637, 1633, 1635, 1638, 1639,
  1640, 1641, 1642, 1647, 1644, 1649, 1648, 1650, 1652, 1655, 1656, 1657, 1659, 1661, 1660, 1662, 1665, 1667, 1670, 1672,
  1673, 1675, 1677, 1678, 1679, 1680, 1681, 1682, 1686, 1685, 1688, 1689, 1690, 1691, 1692, 1695, 1696, 1699, 1700, 1701,
  1703, 1705, 1706, 1709, 1711, 1710, 1712, 1713, 1716, 1717, 1720, 1722, 1726, 1728, 1727, 1730, 1731, 1732, 1733, 1737,
  1735, 1740, 1739, 1741, 1743, 1744, 1746, 1747, 1749, 1751, 1752, 1753, 1755, 1756, 1757, 1758, 1759, 1764, 1766, 1769,
  1768, 1770, 1774, 1775, 1776, 1777, 1779, 1780, 1781, 1784, 1786, 1787, 1788, 1789, 1790, 1792, 1794, 1796, 1797, 1799,
  1801, 1803, 1802, 1807, 1804, 1808, 1809, 1811, 1812, 1814, 1817, 1819, 1822, 1823, 1821, 1825, 1828, 1829, 1830, 1831,
  1833, 1834, 1832, 1836, 1835, 1841, 1842, 1844, 1845, 1846
]

/-- Advance `lo` while `mask.testBit lo = true`, with explicit fuel. -/
private def advanceLo : ℕ → ℕ → ℕ → ℕ
  | 0, _, lo => lo
  | fuel + 1, mask, lo => if mask.testBit lo then advanceLo fuel mask (lo + 1) else lo

/-- Check that every `j` in `[lo, lo + gap)` has `mask.testBit j ∨ mask.testBit (j + ak)`. -/
private def checkGap : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | gap + 1, mask, ak, j =>
    (mask.testBit j || mask.testBit (j + ak)) && checkGap gap mask ak (j + 1)

/-- Pop one element from an Okasaki queue `(front, back)`. -/
private def qPop (front back : List ℕ) : Option (ℕ × List ℕ × List ℕ) :=
  match front with
  | x :: xs => some (x, xs, back)
  | [] =>
    match back.reverse with
    | x :: xs => some (x, xs, [])
    | [] => none

/-- Linear-time verifier for `cert` and the prefix-sum inequality `H2`. -/
private def verifyLoop : List ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → ℤ → Bool
  | [], _, _, _, _, _, _ => true
  | m :: ms, k, mask, lo, front, back, acc =>
    match qPop front back with
    | none => false
    | some (ak, front', back') =>
      let lo' := advanceLo 20 mask lo
      let okStep :=
        decide (0 < m) && decide (0 < ak) && decide (lo' ≤ m) &&
        !(mask.testBit m) && !(mask.testBit (m + ak)) &&
        checkGap (m - lo') mask ak lo'
      let n := k + 1
      let acc' := acc + |61 * (m : ℤ) - 98 * (n : ℤ)|
      let okBound :=
        decide (n < 249 ∨ 100 * acc' ≤ 61 * ((↑(49 * n / 61 : ℕ) : ℤ) ^ 2))
      if okStep && okBound then
        let mask' := mask ||| (1 <<< m) ||| (1 <<< (m + ak))
        verifyLoop ms n mask' lo' front' ((m + ak) :: m :: back') acc'
      else false

private lemma verify_cert : verifyLoop cert 0 2 2 [1] [] 0 = true := by
  decide +kernel

private lemma cert_length : cert.length = 1150 := by
  decide +kernel

private lemma terms_length (k : ℕ) : (terms k).length = 2 * k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [terms, List.length_append, List.length_cons, List.length_nil]
    omega

private lemma terms_getD_le {k₁ k₂ i : ℕ} (h : k₁ ≤ k₂) (hi : i < (terms k₁).length) :
    (terms k₂).getD i 0 = (terms k₁).getD i 0 := by
  induction k₂, h using Nat.le_induction with
  | base => rfl
  | succ k hle ih =>
    have hlt : i < (terms k).length := by
      have := terms_length k₁; have := terms_length k; omega
    have hstep : (terms (k + 1)).getD i 0 = (terms k).getD i 0 := by
      simp only [terms, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
    rw [hstep, ih]

private lemma a_two_mul (i : ℕ) (hi : 1 ≤ i) :
    a (2 * i) = choose (terms (i - 1)) i := by
  unfold a
  have hle : i ≤ 2 * i := by omega
  have hlt : 2 * i - 1 < (terms i).length := by rw [terms_length]; omega
  rw [terms_getD_le hle hlt]
  have hi' : i = (i - 1) + 1 := by omega
  conv_lhs => rw [hi']
  simp only [terms]
  have hlen : (terms (i - 1)).length = 2 * (i - 1) + 1 := terms_length (i - 1)
  have hidx : 2 * ((i - 1) + 1) - 1 = (terms (i - 1)).length := by omega
  rw [hidx, List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _)]
  simp [← hi']

private lemma advanceLo_spec (fuel mask lo : ℕ) (hlo : ∀ j, 1 ≤ j → j < lo → mask.testBit j = true) :
    ∀ j, 1 ≤ j → j < advanceLo fuel mask lo → mask.testBit j = true := by
  induction fuel generalizing lo with
  | zero => exact hlo
  | succ fuel ih =>
    unfold advanceLo
    split_ifs with hbit
    · refine ih (lo + 1) (fun j hj1 hjlt => ?_)
      by_cases hjeq : j = lo
      · subst hjeq; exact hbit
      · exact hlo j hj1 (by omega)
    · exact hlo

private lemma checkGap_spec (gap mask ak lo : ℕ) (h : checkGap gap mask ak lo = true) :
    ∀ j, lo ≤ j → j < lo + gap → mask.testBit j = true ∨ mask.testBit (j + ak) = true := by
  induction gap generalizing lo with
  | zero => intro j h1 h2; omega
  | succ gap ih =>
    unfold checkGap at h
    simp only [Bool.and_eq_true, Bool.or_eq_true] at h
    intro j h1 h2
    by_cases hjeq : j = lo
    · subst hjeq; exact h.1
    · exact ih (lo + 1) h.2 j (by omega) (by omega)

private lemma testBit_lor_shiftLeft (mask a b x : ℕ) :
    (mask ||| (1 <<< a) ||| (1 <<< b)).testBit x =
      (mask.testBit x || decide (x = a) || decide (x = b)) := by
  simp only [Nat.testBit_or, Nat.testBit_shiftLeft]
  have h1 : ∀ y : ℕ, (y ≥ a ∧ (1 : ℕ).testBit (y - a)) ↔ y = a := by
    intro y; constructor
    · rintro ⟨hge, hb⟩
      have h0 : y - a = 0 := by
        by_contra hne
        have : (1 : ℕ).testBit (y - a) = false := by
          rcases Nat.exists_eq_succ_of_ne_zero hne with ⟨t, ht⟩
          rw [ht]; simp [Nat.testBit_succ]
        rw [this] at hb; exact Bool.noConfusion hb
      omega
    · rintro rfl; simp
  have h2 : ∀ y : ℕ, (y ≥ b ∧ (1 : ℕ).testBit (y - b)) ↔ y = b := by
    intro y; constructor
    · rintro ⟨hge, hb⟩
      have h0 : y - b = 0 := by
        by_contra hne
        have : (1 : ℕ).testBit (y - b) = false := by
          rcases Nat.exists_eq_succ_of_ne_zero hne with ⟨t, ht⟩
          rw [ht]; simp [Nat.testBit_succ]
        rw [this] at hb; exact Bool.noConfusion hb
      omega
    · rintro rfl; simp
  have ha : (decide (a ≤ x) && (1 : ℕ).testBit (x - a)) = decide (x = a) := by
    apply Bool.eq_iff_iff.2
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact h1 x
  have hb : (decide (b ≤ x) && (1 : ℕ).testBit (x - b)) = decide (x = b) := by
    apply Bool.eq_iff_iff.2
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact h2 x
  rw [ha, hb]

private lemma qPop_spec {front back : List ℕ} {x : ℕ} {front' back' : List ℕ}
    (h : qPop front back = some (x, front', back')) :
    front ++ back.reverse = x :: (front' ++ back'.reverse) := by
  unfold qPop at h
  cases front with
  | nil =>
    simp only [List.nil_append] at h ⊢
    cases hrev : back.reverse with
    | nil => rw [hrev] at h; cases h
    | cons y ys =>
      rw [hrev] at h; cases h
      simp
  | cons y ys =>
    cases h; simp

private lemma choose_eq_of_cert {L : List ℕ} {n m ak : ℕ}
    (hak : L.getD (n - 1) 0 = ak)
    (hm : 0 < m) (hak0 : 0 < ak)
    (hmL : m ∉ L) (hmaL : m + ak ∉ L)
    (hmin : ∀ j, 1 ≤ j → j < m → j ∈ L ∨ j + ak ∈ L) :
    OMA.S_oeis_a372030.choose L n = m := by
  unfold OMA.S_oeis_a372030.choose
  have hmem : m ∈ {x : ℕ | 0 < x ∧ x ∉ L ∧ 0 < op x (L.getD (n - 1) 0) ∧
      op x (L.getD (n - 1) 0) ∉ L ∧ op x (L.getD (n - 1) 0) ≠ x} := by
    rw [hak]; unfold op
    exact ⟨hm, hmL, by omega, hmaL, by omega⟩
  refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨m, hmem⟩ fun j hj => ?_)
  rw [hak] at hj; unfold op at hj
  by_contra hlt
  have hjlt : j < m := Nat.lt_of_not_ge hlt
  rcases hmin j hj.1 hjlt with h1 | h2
  · exact hj.2.1 h1
  · exact hj.2.2.2.1 h2

private lemma verifyLoop_sound :
    ∀ (ms : List ℕ) (k mask lo : ℕ) (front back : List ℕ) (acc : ℤ),
      verifyLoop ms k mask lo front back acc = true →
      (∀ x, mask.testBit x = true ↔ x ∈ terms k) →
      (∀ j, 1 ≤ j → j < lo → mask.testBit j = true) →
      (front ++ back.reverse = (terms k).drop k) →
      (acc = ∑ i ∈ Icc 1 k, |61 * (a (2 * i) : ℤ) - 98 * (i : ℤ)|) →
      ∀ n, k < n → n ≤ k + ms.length → 249 ≤ n →
        100 * (∑ i ∈ Icc 1 n, |61 * (a (2 * i) : ℤ) - 98 * (i : ℤ)|) ≤
          61 * ((↑(49 * n / 61 : ℕ) : ℤ) ^ 2) := by
  intro ms
  induction ms with
  | nil =>
    intro k _ _ _ _ _ _ _ _ _ _ n hkn hle _
    simp at hle; omega
  | cons m ms ih =>
    intro k mask lo front back acc hloop hmask hlo hq hacc n hkn hle h249
    unfold verifyLoop at hloop
    cases hpop : qPop front back with
    | none => rw [hpop] at hloop; cases hloop
    | some val =>
      rcases val with ⟨ak, front', back'⟩
      rw [hpop] at hloop
      dsimp only at hloop
      split_ifs at hloop with hok
      · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hok
        rcases hok with ⟨⟨⟨⟨⟨⟨hm0, hak0⟩, hlo'm⟩, hmbit⟩, hmabit⟩, hgap⟩, hbound⟩
        have hq' := qPop_spec hpop
        rw [hq] at hq'
        have hklt : k < (terms k).length := by rw [terms_length]; omega
        have hak_eq : (terms k).getD k 0 = ak := by
          have hdrop : (terms k).drop k = (terms k)[k] :: (terms k).drop (k + 1) :=
            List.drop_eq_getElem_cons hklt
          rw [hdrop] at hq'
          have hhead : (terms k)[k] = ak := List.cons.inj hq' |>.1
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hklt]
          simpa using hhead
        have hdrop_tail : front' ++ back'.reverse = (terms k).drop (k + 1) := by
          have hdrop : (terms k).drop k = (terms k)[k] :: (terms k).drop (k + 1) :=
            List.drop_eq_getElem_cons hklt
          rw [hdrop] at hq'
          exact (List.cons.inj hq').2.symm
        have hlo'_spec := advanceLo_spec 20 mask lo hlo
        have hgap_spec := checkGap_spec (m - advanceLo 20 mask lo) mask ak (advanceLo 20 mask lo) hgap
        have hm_not : m ∉ terms k := fun hmem => by
          have := (hmask m).2 hmem; rw [hmbit] at this; exact Bool.noConfusion this
        have hma_not : m + ak ∉ terms k := fun hmem => by
          have := (hmask (m + ak)).2 hmem; rw [hmabit] at this; exact Bool.noConfusion this
        have hmin : ∀ j, 1 ≤ j → j < m → j ∈ terms k ∨ j + ak ∈ terms k := by
          intro j hj1 hjm
          by_cases hjl : j < advanceLo 20 mask lo
          · exact Or.inl ((hmask j).1 (hlo'_spec j hj1 hjl))
          · have hlt' : j < advanceLo 20 mask lo + (m - advanceLo 20 mask lo) := by omega
            rcases hgap_spec j (by omega) hlt' with h1 | h2
            · exact Or.inl ((hmask j).1 h1)
            · exact Or.inr ((hmask (j + ak)).1 h2)
        have hchoose : choose (terms k) (k + 1) = m :=
          choose_eq_of_cert (by simpa using hak_eq) hm0 hak0 hm_not hma_not hmin
        have ha_next : a (2 * (k + 1)) = m := by
          rw [a_two_mul (k + 1) (by omega)]
          simpa using hchoose
        have hacc' : acc + |61 * (m : ℤ) - 98 * ((k + 1 : ℕ) : ℤ)| =
            ∑ i ∈ Icc 1 (k + 1), |61 * (a (2 * i) : ℤ) - 98 * (i : ℤ)| := by
          have hIcc : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
            ext x; simp only [mem_Icc, mem_insert]; omega
          rw [hIcc, sum_insert (by simp), hacc, ha_next, add_comm]
        by_cases hneq : n = k + 1
        · subst hneq
          rcases hbound with hlt | hle_b
          · omega
          · rw [← hacc']; exact hle_b
        · have hmask' : ∀ x, (mask ||| (1 <<< m) ||| (1 <<< (m + ak))).testBit x = true ↔ x ∈ terms (k + 1) := by
            intro x
            rw [testBit_lor_shiftLeft]
            simp only [terms, hchoose, hak_eq, op, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
              Bool.or_eq_true, decide_eq_true_eq]
            rw [hmask x]; tauto
          have hlo'' : ∀ j, 1 ≤ j → j < advanceLo 20 mask lo →
              (mask ||| (1 <<< m) ||| (1 <<< (m + ak))).testBit j = true := by
            intro j hj1 hjlt
            rw [testBit_lor_shiftLeft, hlo'_spec j hj1 hjlt]; simp
          have hq'' : front' ++ ((m + ak) :: m :: back').reverse = (terms (k + 1)).drop (k + 1) := by
            simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]
            rw [← List.append_assoc, hdrop_tail]
            have hterms_step : terms (k + 1) = terms k ++ [m, m + ak] := by
              simp only [terms, hchoose, hak_eq, op]
            rw [hterms_step, List.drop_append_of_le_length (by rw [terms_length]; omega)]
          exact ih (k + 1) (mask ||| (1 <<< m) ||| (1 <<< (m + ak))) (advanceLo 20 mask lo)
            front' ((m + ak) :: m :: back') (acc + |61 * (m : ℤ) - 98 * ((k + 1 : ℕ) : ℤ)|)
            hloop hmask' hlo'' hq'' hacc' n (by omega) (by simp at hle; omega) h249

private theorem main_proof : OMA.R_oeis_a372030_R2_H2_R1.H2 := by
  intro n h249 h1150
  have hmask0 : ∀ x, (2 : ℕ).testBit x = true ↔ x ∈ terms 0 := by
    intro x
    simp only [terms, List.mem_singleton]
    constructor
    · intro h
      have hlt : x < 2 := by
        by_contra hge
        have : (2 : ℕ).testBit x = false := Nat.testBit_lt_two_pow (by
          have : 2 < 2 ^ x := by
            have : 2 ^ 2 ≤ 2 ^ x := Nat.pow_le_pow_right (by norm_num) (by omega)
            omega
          exact this)
        rw [this] at h; exact Bool.noConfusion h
      interval_cases x <;> simp_all
    · rintro rfl; decide
  have hlo0 : ∀ j, 1 ≤ j → j < 2 → (2 : ℕ).testBit j = true := by
    intro j h1 h2
    have hj : j = 1 := by omega
    rw [hj]
    decide
  exact verifyLoop_sound cert 0 2 2 [1] [] 0 verify_cert hmask0 hlo0 rfl (by simp)
    n (by omega) (by rw [cert_length]; omega) h249

end Proof_oeis_a372030_R2_H2_R1_H2

theorem OMA.solution : OMA.R_oeis_a372030_R2_H2_R1.H2 := Proof_oeis_a372030_R2_H2_R1_H2.main_proof
