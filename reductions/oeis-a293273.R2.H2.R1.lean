import OMAReductions.R_oeis_a293273_R2

/-!
# Odd indices through 401 in A293273

The merged reduction checked indices at most 100. We verify 137 additional odd
indices by checking a common Recamán prefix against the registered recursion.
The table gives witness indices, not the least such indices. Fourteen odd
indices in this window are left unresolved by these witnesses.
-/

-- Credit: @kimihiro64

namespace OMA.R_oeis_a293273_R2_H2_R1

open OMA.S_oeis_a293273

private theorem drop_rev (m n : ℕ) (h : n ≤ m) :
    (recamanRev m).drop (m - n) = recamanRev n := by
  induction m with
  | zero =>
    obtain rfl : n = 0 := by omega
    rfl
  | succ m ih =>
    by_cases he : n = m + 1
    · subst n
      simp
    · have hm : n ≤ m := by omega
      rw [show m + 1 - n = (m - n) + 1 by omega, recamanRev]
      split <;> simpa only [List.drop_succ_cons] using ih hm

private def seqTable : List ℕ := [
  1521, 3039, 1522, 3038, 1523, 3037, 1524, 3036, 1525, 3035, 1526, 3034, 1527, 3033, 1528, 3032,
  1529, 3031, 1530, 3030, 1531, 3029, 1532, 3028, 1533, 3027, 1534, 3026, 1535, 3025, 1536, 3024,
  1537, 3023, 1538, 3022, 1539, 3021, 1540, 3020, 1541, 3019, 1542, 3018, 1543, 3017, 1544, 3016,
  1545, 3015, 1546, 3014, 1547, 3013, 1548, 3012, 1549, 3011, 1550, 3010, 1551, 3009, 1552, 3008,
  1553, 3007, 1554, 3006, 1555, 3005, 1556, 3004, 1557, 3003, 1558, 3002, 1559, 3001, 1560, 3000,
  1561, 2999, 1562, 2998, 1563, 2997, 1564, 2996, 1565, 2995, 1566, 2994, 4421, 2995, 4420, 2996,
  4419, 2997, 4418, 2998, 4417, 2999, 4416, 3000, 4415, 3001, 4414, 3002, 1591, 181, 1590, 182,
  1589, 183, 1588, 184, 1587, 185, 1586, 186, 1585, 187, 1584, 188, 1583, 189, 1582, 190,
  1581, 191, 1580, 192, 1579, 193, 1578, 194, 1577, 195, 1576, 196, 1575, 197, 1574, 198,
  1573, 199, 1572, 200, 1571, 201, 1570, 202, 1569, 203, 1568, 204, 1567, 2929, 4290, 5650,
  4291, 5649, 4292, 5648, 4293, 5647, 4294, 5646, 4295, 5645, 4296, 2948, 1601, 255, 1600, 2944,
  1601, 2943, 1602, 2942, 1603, 2941, 1604, 2940, 1605, 2939, 1606, 2938, 1607, 2937, 1608, 2936,
  1609, 2935, 1610, 2934, 1611, 2933, 1612, 2932, 4251, 2933, 4250, 2934, 4249, 2935, 4248, 2936,
  4247, 2937, 4246, 2938, 4245, 5551, 4246, 2942, 1639, 2941, 1640, 2940, 1641, 2939, 4236, 2940,
  4235, 2941, 4234, 2942, 4233, 2943, 4232, 2944, 4231, 2945, 4230, 2946, 4229, 2947, 4228, 2948,
  4227, 2949, 4226, 2950, 4225, 2951, 4224, 2952, 4223, 2953, 4222, 2954, 4221, 2955, 4220, 2956,
  4219, 2957, 4218, 2958, 4217, 2959, 4216, 2960, 4215, 2961, 4214, 2962, 4213, 2963, 4212, 2964,
  4211, 2965, 4210, 2966, 4209, 2967, 4208, 2968, 4207, 2969, 4206, 2970, 4205, 2971, 4204, 2972,
  4203, 2973, 1744, 516, 1743, 517, 1742, 518, 1741, 519, 1740, 520, 1739, 521, 1738, 522,
  1737, 523, 1736, 524, 1735, 525, 1734, 526, 1733, 527, 1732, 528, 1731, 529, 1730, 530,
  1729, 531, 1728, 532, 1727, 533, 1726, 534, 1725, 535, 1724, 536, 1723, 537, 1722, 538,
  1721, 539, 1720, 540, 1719, 541, 1718, 542, 1717, 543, 1716, 544, 1715, 545, 1714, 546,
  1713, 547, 1712, 548, 1711, 549, 1710, 550, 1709, 551, 1708, 552, 1707, 553, 1706, 554,
  1705, 555, 1704, 556, 1703, 557, 1702, 558, 1701, 559, 1700, 560, 1699, 561, 1698, 562,
  1697, 563, 1696, 564, 1695, 565, 1694, 566, 1693, 567, 1692, 568, 1691, 569, 1690, 570,
  1689, 571, 1688, 572, 1687, 573, 1686, 574, 1685, 575, 1684, 576, 1683, 577, 1682, 578,
  1681, 579, 1680, 580, 1679, 581, 1678, 582, 1677, 583, 1676, 584, 1675, 585, 1674, 586,
  1673, 587, 1672, 588, 1671, 589, 1670, 590, 1669, 591, 1668, 592, 1667, 593, 1666, 594,
  1665, 595, 1664, 596, 1663, 597, 1662, 598, 1661, 599, 1660, 600, 1659, 601, 1658, 602,
  1657, 603, 1656, 604, 1655, 605, 1654, 606, 1653, 607, 1652, 608, 1651, 609, 1650, 610,
  1649, 611, 1648, 612, 1647, 613, 1646, 614, 1645, 615, 1644, 2672, 3699, 2673, 3698, 2674,
  3697, 2675, 3696, 2676, 3695, 2677, 3694, 2678, 3693, 2679, 3692, 2680, 3691, 2681, 3690, 2682,
  3689, 2683, 3688, 2684, 3687, 2685, 3686, 2686, 3685, 2687, 3684, 2688, 3683, 2689, 3682, 2690,
  3681, 2691, 3680, 2692, 3679, 2693, 1708, 724, 1707, 725, 1706, 726, 1705, 727, 1704, 728,
  1703, 729, 1702, 730, 1701, 731, 1700, 732, 1699, 733, 1698, 734, 1697, 735, 1696, 736,
  1695, 737, 1694, 738, 1693, 739, 1692, 740, 1691, 741, 1690, 742, 1689, 743, 1688, 744,
  1687, 745, 1686, 746, 1685, 747, 1684, 748, 1683, 749, 1682, 750, 1681, 751, 1680, 752,
  1679, 753, 1678, 754, 1677, 755, 1676, 756, 1675, 757, 1674, 758, 1673, 759, 1672, 760,
  1671, 761, 1670, 762, 1669, 763, 1668, 764, 1667, 765, 1666, 766, 1665, 767, 1664, 768,
  1663, 769, 1662, 770, 1661, 771, 1660, 772, 1659, 773, 1658, 774, 1657, 775, 1656, 776,
  1655, 777, 1654, 778, 1653, 779, 1652, 780, 1651, 2521, 3390, 2522, 3389, 2523, 3388, 2524,
  3387, 2525, 3386, 2526, 3385, 2527, 3384, 2528, 3383, 2529, 3382, 2530, 3381, 2531, 3380, 2532,
  3379, 2533, 1688, 844, 1687, 845, 1686, 846, 1685, 847, 1684, 848, 1683, 849, 1682, 850,
  1681, 851, 1680, 852, 1679, 853, 1678, 854, 1677, 855, 1676, 856, 1675, 857, 1674, 858,
  1673, 859, 1672, 860, 1671, 861, 1670, 862, 1669, 863, 1668, 864, 1667, 865, 1666, 866,
  1665, 867, 1664, 868, 1663, 869, 1662, 870, 1661, 871, 1660, 872, 1659, 873, 1658, 874,
  1657, 875, 1656, 876, 1655, 877, 1654, 878, 1653, 2427, 1654, 882, 111, 881, 112, 880,
  1647, 881, 1646, 2410, 1647, 2409, 1648, 2408, 1649, 2407, 1650, 894, 139, 893, 140, 892,
  141, 891, 142, 890, 143, 889, 144, 888, 145, 887, 146, 886, 147, 885, 148, 884,
  149, 883, 1616, 884, 1615, 885, 1614, 886, 1613, 2339, 1614, 2338, 1615, 2337, 1616, 2336,
  1617, 2335, 1618, 2334, 1619, 2333, 1620, 2332, 1621, 2331, 1622, 2330, 1623, 2329, 1624, 2328,
  1625, 2327, 1626, 2326, 1627, 2325, 1628, 2324, 1629, 2323, 1630, 2322, 1631, 2321, 1632, 2320,
  1633, 2319, 1634, 2318, 1635, 2317, 1636, 2316, 1637, 2315, 1638, 962, 287, 961, 288, 960,
  289, 959, 290, 958, 291, 957, 292, 956, 293, 955, 294, 954, 295, 953, 296, 952,
  297, 951, 298, 950, 299, 949, 300, 948, 301, 947, 302, 946, 303, 945, 304, 944,
  305, 943, 306, 942, 307, 941, 308, 940, 309, 939, 310, 938, 311, 937, 312, 936,
  313, 935, 314, 934, 315, 933, 316, 932, 317, 931, 318, 930, 319, 929, 320, 928,
  321, 927, 322, 926, 323, 925, 324, 924, 325, 923, 326, 922, 327, 921, 328, 920,
  329, 919, 330, 918, 331, 917, 332, 916, 333, 915, 334, 914, 335, 913, 336, 912,
  337, 911, 338, 910, 339, 909, 340, 908, 341, 907, 342, 906, 343, 905, 344, 904,
  345, 903, 346, 902, 347, 901, 348, 900, 349, 899, 350, 898, 351, 897, 352, 896,
  353, 895, 354, 894, 355, 893, 356, 892, 357, 891, 358, 890, 359, 889, 360, 888,
  1415, 1941, 1416, 1940, 1417, 1939, 1418, 1938, 1419, 1937, 1420, 1936, 1421, 1935, 1422, 1934,
  1423, 913, 404, 912, 405, 911, 406, 910, 407, 909, 408, 908, 409, 907, 410, 906,
  411, 905, 412, 904, 413, 903, 414, 902, 415, 901, 416, 900, 417, 899, 418, 898,
  419, 897, 420, 896, 421, 895, 422, 894, 423, 893, 424, 892, 425, 891, 1356, 1820,
  1357, 1819, 1358, 1818, 1359, 1817, 1360, 1816, 1361, 1815, 1362, 910, 459, 909, 460, 908,
  461, 907, 462, 906, 463, 905, 464, 904, 465, 903, 466, 902, 467, 901, 468, 900,
  469, 899, 470, 898, 471, 897, 472, 896, 473, 895, 474, 894, 1313, 895, 1312, 896,
  1311, 897, 1310, 898, 1309, 899, 1308, 900, 1307, 901, 496, 92, 495, 93, 494, 94,
  493, 95, 492, 96, 491, 97, 490, 98, 489, 99, 488, 100, 487, 101, 486, 102,
  485, 103, 484, 104, 483, 105, 482, 106, 481, 107, 480, 108, 479, 109, 478, 110,
  477, 843, 478, 842, 479, 841, 480, 840, 481, 839, 482, 838, 483, 837, 484, 836,
  1187, 837, 1186, 838, 1185, 839, 1184, 840, 1183, 841, 1182, 842, 503, 165, 502, 166,
  501, 167, 500, 168, 499, 169, 498, 170, 497, 171, 496, 172, 495, 173, 494, 174,
  493, 175, 492, 176, 491, 177, 490, 178, 489, 179, 488, 180, 487, 793, 1098, 794,
  1097, 795, 1096, 796, 1095, 797, 1094, 798, 1093, 799, 1092, 800, 1091, 801, 1090, 802,
  515, 229, 514, 230, 513, 231, 512, 232, 511, 233, 510, 234, 509, 235, 508, 236,
  507, 237, 506, 238, 505, 239, 504, 240, 503, 241, 502, 242, 501, 243, 500, 244,
  499, 245, 498, 246, 497, 247, 496, 248, 495, 249, 494, 250, 493, 251, 492, 252,
  491, 253, 490, 254, 489, 723, 490, 722, 491, 721, 492, 720, 493, 719, 494, 270,
  47, 269, 48, 268, 49, 267, 50, 266, 51, 265, 52, 264, 53, 263, 54, 262,
  55, 261, 56, 260, 57, 259, 58, 258, 59, 257, 60, 256, 451, 257, 450, 642,
  833, 643, 454, 266, 453, 267, 452, 636, 453, 635, 454, 634, 455, 633, 456, 632,
  457, 631, 458, 286, 115, 285, 116, 284, 117, 283, 118, 282, 119, 281, 120, 280,
  121, 279, 122, 278, 123, 277, 124, 276, 125, 275, 126, 274, 127, 273, 128, 272,
  129, 271, 130, 270, 131, 269, 132, 268, 403, 269, 136, 4, 135, 5, 134, 262,
  135, 261, 136, 260, 137, 259, 138, 258, 377, 495, 378, 494, 379, 265, 152, 40,
  151, 261, 370, 262, 369, 263, 368, 264, 367, 265, 164, 64, 163, 65, 162, 66,
  161, 67, 160, 68, 159, 69, 158, 70, 157, 71, 156, 72, 155, 73, 154, 74,
  153, 75, 152, 228, 153, 227, 154, 226, 155, 225, 156, 224, 157, 91, 26, 90,
  27, 89, 28, 88, 29, 87, 30, 86, 31, 85, 32, 84, 33, 83, 34, 82,
  35, 81, 36, 80, 37, 79, 38, 78, 39, 77, 114, 78, 113, 79, 46, 14,
  45, 15, 44, 16, 43, 17, 42, 18, 41, 63, 42, 62, 43, 25, 8, 24,
  9, 23, 10, 22, 11, 21, 12, 20, 13, 7, 2, 6, 3, 1, 0
]

private def witnesses : List ℕ := [
  113, 211, 209, 127, 125, 43, 101, 224, 246, 199, 201, 203, 109, 107, 7, 7,
  137, 219, 133, 223, 700, 456, 292, 300, 756, 780, 521, 804, 349, 343, 365, 839,
  526, 516, 821, 815, 863, 855, 847, 0, 0, 0, 217, 215, 0, 0, 197, 280,
  193, 119, 121, 123, 109, 107, 105, 103, 101, 187, 185, 135, 133, 139, 0, 0,
  0, 0, 0, 272, 268, 264, 260, 256, 252, 248, 115, 228, 232, 308, 384, 352,
  233, 227, 364, 655, 346, 424, 428, 432, 436, 440, 444, 448, 172, 1336, 1340, 1344,
  0, 0, 0, 0, 1408, 1404, 1305, 227, 417, 531, 524, 515, 548, 552, 556, 560,
  282, 276, 270, 264, 258, 252, 117, 363, 361, 359, 357, 355, 353, 812, 349, 347,
  345, 343, 341, 339, 840, 588, 288, 600, 191, 183, 343, 484, 229, 276, 266, 256,
  117, 232, 382, 360, 169, 163, 157
]

private def valueAt (n : ℕ) : ℕ := (seqTable.drop (1518 - n)).headD 0

private def pick (i : ℕ) : ℕ := witnesses[i]?.getD 0

private def nextTerm (i : ℕ) (l : List ℕ) : List ℕ :=
  let p := l.headD 0
  if i ≤ p ∧ p - i ∉ l then (p - i) :: l else (p + i) :: l

private def run (start : ℕ) : ℕ → List ℕ → List ℕ
  | 0, l => l
  | k + 1, l => nextTerm (start + k + 1) (run start k l)

private theorem run_eq (n k : ℕ) : run n k (recamanRev n) = recamanRev (n + k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [run, ih, ← Nat.add_assoc]
    rfl

private def atTime (n : ℕ) : List ℕ := seqTable.drop (1518 - n)

private theorem combine (n k : ℕ) (h : recamanRev n = atTime n)
    (hc : run n k (atTime n) = atTime (n + k)) : recamanRev (n + k) = atTime (n + k) := by
  rwa [← h, run_eq] at hc

set_option maxRecDepth 16000 in
private theorem bit0 : recamanRev 0 = atTime 0 := by decide


set_option maxRecDepth 16000 in
set_option maxHeartbeats 1500000 in
private theorem bit48 : recamanRev 48 = atTime 48 :=
  combine 0 48 bit0 (by decide)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1500000 in
private theorem bit96 : recamanRev 96 = atTime 96 :=
  combine 48 48 bit48 (by decide)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1500000 in
private theorem bit144 : recamanRev 144 = atTime 144 :=
  combine 96 48 bit96 (by decide)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1500000 in
private theorem bit192 : recamanRev 192 = atTime 192 :=
  combine 144 48 bit144 (by decide)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1500000 in
private theorem bit240 : recamanRev 240 = atTime 240 :=
  combine 192 48 bit192 (by decide)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1500000 in
private theorem bit288 : recamanRev 288 = atTime 288 :=
  combine 240 48 bit240 (by decide)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1500000 in
private theorem bit336 : recamanRev 336 = atTime 336 :=
  combine 288 48 bit288 (by decide)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1500000 in
private theorem bit384 : recamanRev 384 = atTime 384 :=
  combine 336 48 bit336 (by decide)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1500000 in
private theorem bit432 : recamanRev 432 = atTime 432 :=
  combine 384 48 bit384 (by decide)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1500000 in
private theorem bit480 : recamanRev 480 = atTime 480 :=
  combine 432 48 bit432 (by decide)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1500000 in
private theorem bit528 : recamanRev 528 = atTime 528 :=
  combine 480 48 bit480 (by decide)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1500000 in
private theorem bit576 : recamanRev 576 = atTime 576 :=
  combine 528 48 bit528 (by decide)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1500000 in
private theorem bit624 : recamanRev 624 = atTime 624 :=
  combine 576 48 bit576 (by decide)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1500000 in
private theorem bit672 : recamanRev 672 = atTime 672 :=
  combine 624 48 bit624 (by decide)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1500000 in
private theorem bit720 : recamanRev 720 = atTime 720 :=
  combine 672 48 bit672 (by decide)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1500000 in
private theorem bit768 : recamanRev 768 = atTime 768 :=
  combine 720 48 bit720 (by decide)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1500000 in
private theorem bit816 : recamanRev 816 = atTime 816 :=
  combine 768 48 bit768 (by decide)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1500000 in
private theorem bit864 : recamanRev 864 = atTime 864 :=
  combine 816 48 bit816 (by decide)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1500000 in
private theorem bit912 : recamanRev 912 = atTime 912 :=
  combine 864 48 bit864 (by decide)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1500000 in
private theorem bit960 : recamanRev 960 = atTime 960 :=
  combine 912 48 bit912 (by decide)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1500000 in
private theorem bit1008 : recamanRev 1008 = atTime 1008 :=
  combine 960 48 bit960 (by decide)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1500000 in
private theorem bit1056 : recamanRev 1056 = atTime 1056 :=
  combine 1008 48 bit1008 (by decide)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1500000 in
private theorem bit1104 : recamanRev 1104 = atTime 1104 :=
  combine 1056 48 bit1056 (by decide)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1500000 in
private theorem bit1152 : recamanRev 1152 = atTime 1152 :=
  combine 1104 48 bit1104 (by decide)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1500000 in
private theorem bit1200 : recamanRev 1200 = atTime 1200 :=
  combine 1152 48 bit1152 (by decide)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1500000 in
private theorem bit1248 : recamanRev 1248 = atTime 1248 :=
  combine 1200 48 bit1200 (by decide)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1500000 in
private theorem bit1296 : recamanRev 1296 = atTime 1296 :=
  combine 1248 48 bit1248 (by decide)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1500000 in
private theorem bit1344 : recamanRev 1344 = atTime 1344 :=
  combine 1296 48 bit1296 (by decide)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1500000 in
private theorem bit1392 : recamanRev 1392 = atTime 1392 :=
  combine 1344 48 bit1344 (by decide)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1500000 in
private theorem bit1440 : recamanRev 1440 = atTime 1440 :=
  combine 1392 48 bit1392 (by decide)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1500000 in
private theorem bit1488 : recamanRev 1488 = atTime 1488 :=
  combine 1440 48 bit1440 (by decide)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1500000 in
private theorem bit1518 : recamanRev 1518 = atTime 1518 :=
  combine 1488 30 bit1488 (by decide)

private theorem exact_prefix : recamanRev 1518 = seqTable := by
  simpa only [atTime, Nat.sub_self, List.drop_zero] using bit1518

private theorem valueAt_eq (n : ℕ) (h : n ≤ 1518) : valueAt n = recaman n := by
  unfold valueAt recaman
  rw [← exact_prefix, drop_rev 1518 n h]

private def holes : List ℕ := [179, 181, 183, 189, 191, 225, 227, 229, 231, 233, 293, 295, 297, 299]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem witness_ok (i : Fin 151) :
    let n := 101 + 2 * i.val
    let k := pick i.val
    n ∈ holes ∨ (1 ≤ k ∧ k ≤ 1518 ∧ k ≠ n ∧ valueAt n ∣ valueAt k) := by
  have h : ∀ i : Fin 151, let n := 101 + 2 * i.val; let k := pick i.val
      n ∈ holes ∨ (1 ≤ k ∧ k ≤ 1518 ∧ k ≠ n ∧ valueAt n ∣ valueAt k) := by decide
  exact h i

/-- All but the listed fourteen odd indices in the window have a witness. -/
theorem checked_odd (n : ℕ) (h₁ : 100 < n) (h₂ : n ≤ 401) (ho : Odd n)
    (hh : n ∉ holes) : ∃ k : ℕ, 1 ≤ k ∧ k ≠ n ∧ recaman n ∣ recaman k := by
  have hm := Nat.odd_iff.mp ho
  let i : Fin 151 := ⟨(n - 101) / 2, by omega⟩
  have hn : 101 + 2 * i.val = n := by dsimp [i]; omega
  have hw := witness_ok i
  change (101 + 2 * i.val) ∈ holes ∨
    (1 ≤ pick i.val ∧ pick i.val ≤ 1518 ∧ pick i.val ≠ (101 + 2 * i.val) ∧
      valueAt (101 + 2 * i.val) ∣ valueAt (pick i.val)) at hw
  rw [hn] at hw
  obtain ⟨hk, hcap, hne, hd⟩ := hw.resolve_left hh
  rw [valueAt_eq n (by omega), valueAt_eq _ hcap] at hd
  exact ⟨pick i.val, hk, hne, hd⟩

/-- The fourteen remaining odd indices at most 401. -/
def H1 : Prop := ∀ n ∈ ([179, 181, 183, 189, 191, 225, 227, 229, 231, 233, 293, 295, 297, 299] : List ℕ),
    ∃ k : ℕ, 1 ≤ k ∧ k ≠ n ∧ recaman n ∣ recaman k

/-- The remaining odd indices beyond the finite window. -/
def H2 : Prop := ∀ n : ℕ, 401 < n → Odd n →
    ∃ k : ℕ, 1 ≤ k ∧ k ≠ n ∧ recaman n ∣ recaman k

theorem main : H1 → H2 → OMA.R_oeis_a293273_R2.H2 := by
  intro hholes htail n hn ho
  by_cases hb : n ≤ 401
  · by_cases hh : n ∈ holes
    · exact hholes n hh
    · exact checked_odd n hn hb ho hh
  · exact htail n (by omega) ho

end OMA.R_oeis_a293273_R2_H2_R1
