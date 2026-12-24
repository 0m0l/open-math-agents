import OMAReductions.R_oeis_a384132_R1_H2_R1

/-!
# The remaining prime case of A384132

Explicit finite witnesses cover every prime from 122 through 4096.
The two residual hypotheses concern primes above 4096 in the two
nonzero residue classes modulo three.

A target coprime to three has exactly one or three summands divisible
by three. A nonnegative affine identity can only rescale a fixed
vector. Its positive prime targets are at most the target slope.

Credit to @Haruzame0 for the parent reduction.
-/

namespace A384132Cubes
open OMA.S_oeis_a384132

private theorem extractWitness (W : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (k : ℕ)
    (hk : k ∈ W.map Prod.fst) :
    let valid (t : ℕ × ℕ × ℕ × ℕ × ℕ) : Prop :=
      let (n,x,y,z,w) := t
      0 < x ∧ x < y ∧ y < z ∧ z < w ∧ x^3+y^3+z^3+w^3=n^3
    W.all (fun t => @decide (valid t) (by unfold valid; infer_instance)) = true →
      IsSumOfFourDistinctCubes k := by
  intro valid hvalid
  obtain ⟨⟨n,x,y,z,w⟩,hm,he⟩ := List.mem_map.mp hk
  change n = k at he
  subst n
  have ht := List.all_eq_true.mp hvalid (k,x,y,z,w) hm
  exact ⟨x,y,z,w,of_decide_eq_true ht⟩

private theorem noSmallDivisor {p : ℕ} (hlarge : 121 < p) (hprime : p.Prime) :
    let small : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61]
    small.any (fun q => p%q == 0) = true → False := by
  intro small h
  obtain ⟨q,hq,hdiv⟩ := List.any_eq_true.mp h
  have hdiv' : q ∣ p := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hdiv)
  have hb : 2 ≤ q ∧ q ≤ 61 := by
    change q ∈ ([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61] : List ℕ) at hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    omega
  rcases (Nat.dvd_prime hprime).mp hdiv' with hq | hq <;> omega

set_option maxRecDepth 3000 in
set_option maxHeartbeats 600000 in
private theorem primeBlock0 : ∀ r : Fin 256,
    let p : ℕ := 0 + r.val
    121 < p → p.Prime → IsSumOfFourDistinctCubes p := by
  let W : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
    (127, 27, 37, 63, 120),
    (131, 6, 20, 35, 130),
    (137, 39, 53, 77, 124),
    (139, 14, 40, 75, 130),
    (149, 29, 42, 46, 146),
    (151, 12, 25, 49, 149),
    (157, 6, 21, 40, 156),
    (163, 12, 64, 70, 155),
    (167, 5, 42, 45, 165),
    (173, 19, 41, 105, 158),
    (179, 16, 42, 59, 176),
    (181, 45, 54, 84, 172),
    (191, 29, 75, 79, 182),
    (193, 44, 49, 82, 186),
    (197, 11, 69, 77, 190),
    (199, 7, 74, 118, 180),
    (211, 4, 6, 51, 210),
    (223, 7, 67, 104, 213),
    (227, 14, 78, 83, 220),
    (229, 21, 26, 76, 226),
    (233, 14, 73, 74, 228),
    (239, 7, 32, 78, 236),
    (241, 10, 38, 49, 240),
    (251, 41, 47, 91, 246)
  ]
  let small : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61]
  have keys : ∀ r : Fin 256, 121 < 0+r.val →
      (0+r.val ∈ W.map Prod.fst) ∨ small.any (fun q => (0+r.val)%q == 0) = true := by
    decide +kernel
  intro r p hlarge hprime
  rcases keys r hlarge with hk | hcomp
  · apply extractWitness W p hk
    decide +kernel
  · exact (noSmallDivisor hlarge hprime hcomp).elim

set_option maxRecDepth 3000 in
set_option maxHeartbeats 600000 in
private theorem primeBlock1 : ∀ r : Fin 256,
    let p : ℕ := 256 + r.val
    121 < p → p.Prime → IsSumOfFourDistinctCubes p := by
  let W : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
    (257, 50, 76, 105, 248),
    (263, 56, 72, 102, 255),
    (269, 21, 40, 122, 260),
    (271, 12, 91, 111, 261),
    (277, 16, 21, 60, 276),
    (281, 2, 18, 105, 276),
    (283, 27, 60, 112, 276),
    (293, 45, 107, 133, 278),
    (307, 7, 19, 65, 306),
    (311, 68, 111, 144, 294),
    (313, 73, 88, 98, 306),
    (317, 54, 91, 137, 305),
    (331, 14, 16, 99, 328),
    (337, 53, 63, 85, 334),
    (347, 35, 114, 118, 338),
    (349, 38, 69, 121, 343),
    (353, 29, 87, 154, 341),
    (359, 44, 108, 127, 350),
    (367, 24, 71, 94, 364),
    (373, 56, 64, 93, 370),
    (379, 16, 118, 120, 371),
    (383, 31, 66, 182, 368),
    (389, 33, 65, 84, 387),
    (397, 21, 74, 208, 376),
    (401, 71, 79, 126, 395),
    (409, 10, 41, 169, 399),
    (419, 20, 35, 78, 418),
    (421, 10, 21, 193, 407),
    (431, 39, 48, 168, 422),
    (433, 124, 146, 154, 417),
    (439, 34, 63, 66, 438),
    (443, 11, 42, 80, 442),
    (449, 36, 132, 134, 441),
    (457, 65, 84, 100, 454),
    (461, 56, 73, 89, 459),
    (463, 49, 51, 132, 459),
    (467, 42, 129, 143, 459),
    (479, 21, 75, 191, 468),
    (487, 16, 42, 151, 482),
    (491, 20, 95, 169, 483),
    (499, 13, 88, 93, 497),
    (503, 30, 82, 119, 500),
    (509, 66, 77, 93, 507)
  ]
  let small : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61]
  have keys : ∀ r : Fin 256, 121 < 256+r.val →
      (256+r.val ∈ W.map Prod.fst) ∨ small.any (fun q => (256+r.val)%q == 0) = true := by
    decide +kernel
  intro r p hlarge hprime
  rcases keys r hlarge with hk | hcomp
  · apply extractWitness W p hk
    decide +kernel
  · exact (noSmallDivisor hlarge hprime hcomp).elim

set_option maxRecDepth 3000 in
set_option maxHeartbeats 600000 in
private theorem primeBlock2 : ∀ r : Fin 256,
    let p : ℕ := 512 + r.val
    121 < p → p.Prime → IsSumOfFourDistinctCubes p := by
  let W : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
    (521, 81, 104, 185, 511),
    (523, 10, 91, 170, 516),
    (541, 37, 46, 117, 539),
    (547, 52, 155, 196, 534),
    (557, 41, 70, 113, 555),
    (563, 3, 20, 98, 562),
    (569, 72, 108, 182, 561),
    (571, 3, 162, 175, 561),
    (577, 53, 55, 154, 573),
    (587, 26, 147, 191, 577),
    (593, 89, 90, 156, 588),
    (599, 77, 93, 96, 597),
    (601, 1, 52, 98, 600),
    (607, 29, 55, 234, 595),
    (613, 35, 127, 208, 603),
    (617, 129, 168, 176, 606),
    (619, 72, 91, 166, 614),
    (631, 16, 71, 94, 630),
    (641, 11, 144, 189, 633),
    (643, 6, 113, 181, 637),
    (647, 90, 170, 286, 623),
    (653, 76, 77, 176, 648),
    (659, 11, 62, 102, 658),
    (661, 52, 61, 98, 660),
    (673, 9, 74, 154, 670),
    (677, 13, 84, 152, 674),
    (683, 35, 66, 135, 681),
    (691, 24, 115, 140, 688),
    (701, 158, 165, 266, 682),
    (709, 88, 123, 231, 699),
    (719, 149, 210, 227, 703),
    (727, 15, 119, 145, 724),
    (733, 10, 91, 135, 731),
    (739, 28, 51, 114, 738),
    (743, 49, 123, 260, 731),
    (751, 1, 73, 144, 749),
    (757, 13, 88, 224, 750),
    (761, 32, 45, 217, 755)
  ]
  let small : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61]
  have keys : ∀ r : Fin 256, 121 < 512+r.val →
      (512+r.val ∈ W.map Prod.fst) ∨ small.any (fun q => (512+r.val)%q == 0) = true := by
    decide +kernel
  intro r p hlarge hprime
  rcases keys r hlarge with hk | hcomp
  · apply extractWitness W p hk
    decide +kernel
  · exact (noSmallDivisor hlarge hprime hcomp).elim

set_option maxRecDepth 3000 in
set_option maxHeartbeats 600000 in
private theorem primeBlock3 : ∀ r : Fin 256,
    let p : ℕ := 768 + r.val
    121 < p → p.Prime → IsSumOfFourDistinctCubes p := by
  let W : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
    (769, 3, 85, 105, 768),
    (773, 19, 132, 203, 767),
    (787, 67, 126, 318, 768),
    (797, 101, 130, 201, 791),
    (809, 23, 54, 197, 805),
    (811, 124, 195, 343, 785),
    (821, 28, 204, 338, 797),
    (823, 14, 138, 151, 820),
    (827, 155, 168, 214, 818),
    (829, 115, 137, 217, 822),
    (839, 23, 26, 300, 826),
    (853, 18, 157, 209, 847),
    (857, 34, 60, 185, 854),
    (859, 35, 190, 234, 850),
    (863, 39, 54, 270, 854),
    (877, 78, 132, 261, 868),
    (881, 95, 159, 208, 875),
    (883, 10, 78, 123, 882),
    (887, 49, 93, 236, 881),
    (907, 21, 196, 315, 891),
    (911, 18, 38, 270, 903),
    (919, 45, 91, 268, 911),
    (929, 16, 89, 230, 924),
    (937, 59, 99, 244, 931),
    (941, 110, 133, 212, 936),
    (947, 56, 186, 259, 938),
    (953, 53, 91, 233, 948),
    (967, 72, 100, 287, 958),
    (971, 136, 231, 407, 941),
    (977, 38, 133, 149, 975),
    (983, 62, 175, 296, 972),
    (991, 130, 239, 280, 978),
    (997, 129, 145, 155, 994),
    (1009, 28, 57, 276, 1002),
    (1013, 29, 34, 248, 1008),
    (1019, 35, 130, 192, 1016),
    (1021, 157, 177, 231, 1014)
  ]
  let small : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61]
  have keys : ∀ r : Fin 256, 121 < 768+r.val →
      (768+r.val ∈ W.map Prod.fst) ∨ small.any (fun q => (768+r.val)%q == 0) = true := by
    decide +kernel
  intro r p hlarge hprime
  rcases keys r hlarge with hk | hcomp
  · apply extractWitness W p hk
    decide +kernel
  · exact (noSmallDivisor hlarge hprime hcomp).elim

set_option maxRecDepth 3000 in
set_option maxHeartbeats 600000 in
private theorem primeBlock4 : ∀ r : Fin 256,
    let p : ℕ := 1024 + r.val
    121 < p → p.Prime → IsSumOfFourDistinctCubes p := by
  let W : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
    (1031, 54, 78, 303, 1022),
    (1033, 57, 135, 385, 1014),
    (1039, 8, 139, 217, 1035),
    (1049, 153, 161, 370, 1031),
    (1051, 99, 184, 364, 1034),
    (1061, 32, 173, 316, 1050),
    (1063, 52, 179, 243, 1057),
    (1069, 104, 117, 196, 1066),
    (1087, 127, 288, 322, 1070),
    (1091, 26, 33, 277, 1085),
    (1093, 72, 112, 285, 1086),
    (1097, 104, 129, 196, 1094),
    (1103, 89, 193, 317, 1092),
    (1109, 54, 236, 252, 1101),
    (1117, 70, 184, 269, 1110),
    (1123, 28, 117, 181, 1121),
    (1129, 198, 222, 249, 1120),
    (1151, 47, 189, 275, 1144),
    (1153, 49, 148, 290, 1146),
    (1163, 78, 155, 252, 1158),
    (1171, 147, 177, 271, 1164),
    (1181, 49, 173, 270, 1175),
    (1187, 76, 99, 224, 1184),
    (1193, 131, 175, 239, 1188),
    (1201, 18, 91, 199, 1199),
    (1213, 184, 189, 208, 1208),
    (1217, 92, 132, 217, 1214),
    (1223, 251, 338, 391, 1197),
    (1229, 14, 32, 165, 1228),
    (1231, 91, 202, 209, 1227),
    (1237, 96, 156, 301, 1230),
    (1249, 40, 76, 161, 1248),
    (1259, 28, 152, 339, 1250),
    (1277, 69, 122, 140, 1276),
    (1279, 31, 39, 308, 1273)
  ]
  let small : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61]
  have keys : ∀ r : Fin 256, 121 < 1024+r.val →
      (1024+r.val ∈ W.map Prod.fst) ∨ small.any (fun q => (1024+r.val)%q == 0) = true := by
    decide +kernel
  intro r p hlarge hprime
  rcases keys r hlarge with hk | hcomp
  · apply extractWitness W p hk
    decide +kernel
  · exact (noSmallDivisor hlarge hprime hcomp).elim

set_option maxRecDepth 3000 in
set_option maxHeartbeats 600000 in
private theorem primeBlock5 : ∀ r : Fin 256,
    let p : ℕ := 1280 + r.val
    121 < p → p.Prime → IsSumOfFourDistinctCubes p := by
  let W : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
    (1283, 64, 170, 339, 1274),
    (1289, 65, 132, 134, 1288),
    (1291, 49, 83, 268, 1287),
    (1297, 87, 163, 172, 1295),
    (1301, 32, 133, 234, 1298),
    (1303, 81, 247, 292, 1295),
    (1307, 35, 292, 314, 1296),
    (1319, 35, 156, 257, 1315),
    (1321, 28, 105, 292, 1316),
    (1327, 150, 193, 219, 1323),
    (1361, 91, 189, 209, 1358),
    (1367, 138, 162, 351, 1358),
    (1373, 53, 162, 430, 1358),
    (1381, 30, 301, 309, 1371),
    (1399, 5, 222, 289, 1393),
    (1409, 149, 234, 315, 1401),
    (1423, 7, 71, 330, 1417),
    (1427, 38, 154, 299, 1422),
    (1429, 60, 259, 351, 1419),
    (1433, 47, 201, 217, 1430),
    (1439, 251, 268, 371, 1425),
    (1447, 185, 318, 331, 1435),
    (1451, 119, 243, 249, 1446),
    (1453, 152, 310, 406, 1437),
    (1459, 112, 114, 307, 1454),
    (1471, 151, 316, 420, 1454),
    (1481, 100, 137, 308, 1476),
    (1483, 75, 238, 356, 1474),
    (1487, 84, 143, 146, 1486),
    (1489, 94, 118, 161, 1488),
    (1493, 191, 273, 389, 1480),
    (1499, 68, 99, 176, 1498),
    (1511, 327, 350, 426, 1488),
    (1523, 119, 139, 212, 1521),
    (1531, 3, 150, 154, 1530)
  ]
  let small : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61]
  have keys : ∀ r : Fin 256, 121 < 1280+r.val →
      (1280+r.val ∈ W.map Prod.fst) ∨ small.any (fun q => (1280+r.val)%q == 0) = true := by
    decide +kernel
  intro r p hlarge hprime
  rcases keys r hlarge with hk | hcomp
  · apply extractWitness W p hk
    decide +kernel
  · exact (noSmallDivisor hlarge hprime hcomp).elim

set_option maxRecDepth 3000 in
set_option maxHeartbeats 600000 in
private theorem primeBlock6 : ∀ r : Fin 256,
    let p : ℕ := 1536 + r.val
    121 < p → p.Prime → IsSumOfFourDistinctCubes p := by
  let W : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
    (1543, 223, 303, 433, 1526),
    (1549, 53, 112, 178, 1548),
    (1553, 14, 203, 399, 1543),
    (1559, 89, 287, 450, 1543),
    (1567, 37, 231, 339, 1560),
    (1571, 27, 166, 260, 1568),
    (1579, 34, 92, 490, 1563),
    (1583, 18, 240, 287, 1578),
    (1597, 4, 10, 197, 1596),
    (1601, 98, 233, 342, 1594),
    (1607, 72, 102, 392, 1599),
    (1609, 128, 217, 222, 1606),
    (1613, 238, 315, 455, 1595),
    (1619, 87, 107, 240, 1617),
    (1621, 185, 231, 373, 1612),
    (1627, 91, 158, 370, 1620),
    (1637, 21, 146, 170, 1636),
    (1657, 124, 204, 313, 1652),
    (1663, 63, 196, 436, 1652),
    (1667, 20, 246, 372, 1659),
    (1669, 12, 133, 340, 1664),
    (1693, 21, 41, 295, 1690),
    (1697, 14, 132, 185, 1696),
    (1699, 145, 221, 336, 1693),
    (1709, 114, 294, 350, 1701),
    (1721, 38, 229, 345, 1715),
    (1723, 48, 67, 204, 1722),
    (1733, 78, 269, 350, 1726),
    (1741, 253, 262, 308, 1734),
    (1747, 111, 196, 211, 1745),
    (1753, 133, 405, 471, 1734),
    (1759, 37, 113, 378, 1753),
    (1777, 30, 222, 481, 1764),
    (1783, 49, 185, 429, 1774),
    (1787, 28, 104, 422, 1779),
    (1789, 79, 139, 252, 1787)
  ]
  let small : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61]
  have keys : ∀ r : Fin 256, 121 < 1536+r.val →
      (1536+r.val ∈ W.map Prod.fst) ∨ small.any (fun q => (1536+r.val)%q == 0) = true := by
    decide +kernel
  intro r p hlarge hprime
  rcases keys r hlarge with hk | hcomp
  · apply extractWitness W p hk
    decide +kernel
  · exact (noSmallDivisor hlarge hprime hcomp).elim

set_option maxRecDepth 3000 in
set_option maxHeartbeats 600000 in
private theorem primeBlock7 : ∀ r : Fin 256,
    let p : ℕ := 1792 + r.val
    121 < p → p.Prime → IsSumOfFourDistinctCubes p := by
  let W : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
    (1801, 112, 256, 390, 1793),
    (1811, 158, 299, 336, 1804),
    (1823, 119, 325, 555, 1802),
    (1831, 13, 183, 324, 1827),
    (1847, 238, 327, 470, 1832),
    (1861, 13, 28, 218, 1860),
    (1867, 51, 350, 370, 1858),
    (1871, 65, 128, 265, 1869),
    (1873, 165, 273, 411, 1864),
    (1877, 73, 254, 407, 1869),
    (1879, 100, 279, 538, 1862),
    (1889, 35, 37, 440, 1881),
    (1901, 77, 158, 186, 1900),
    (1907, 26, 112, 315, 1904),
    (1913, 15, 131, 270, 1911),
    (1931, 91, 170, 437, 1923),
    (1933, 58, 310, 390, 1925),
    (1949, 107, 185, 336, 1945),
    (1951, 118, 164, 175, 1950),
    (1973, 75, 77, 221, 1972),
    (1979, 14, 187, 306, 1976),
    (1987, 220, 223, 597, 1967),
    (1993, 166, 348, 364, 1985),
    (1997, 182, 365, 424, 1986),
    (1999, 7, 354, 398, 1990),
    (2003, 299, 443, 613, 1974),
    (2011, 8, 343, 607, 1989),
    (2017, 140, 352, 481, 2004),
    (2027, 150, 163, 308, 2024),
    (2029, 214, 244, 420, 2021),
    (2039, 38, 44, 231, 2038)
  ]
  let small : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61]
  have keys : ∀ r : Fin 256, 121 < 1792+r.val →
      (1792+r.val ∈ W.map Prod.fst) ∨ small.any (fun q => (1792+r.val)%q == 0) = true := by
    decide +kernel
  intro r p hlarge hprime
  rcases keys r hlarge with hk | hcomp
  · apply extractWitness W p hk
    decide +kernel
  · exact (noSmallDivisor hlarge hprime hcomp).elim

set_option maxRecDepth 3000 in
set_option maxHeartbeats 600000 in
private theorem primeBlock8 : ∀ r : Fin 256,
    let p : ℕ := 2048 + r.val
    121 < p → p.Prime → IsSumOfFourDistinctCubes p := by
  let W : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
    (2053, 22, 98, 333, 2050),
    (2063, 108, 279, 344, 2058),
    (2069, 147, 195, 471, 2060),
    (2081, 186, 233, 460, 2072),
    (2083, 157, 189, 305, 2080),
    (2087, 93, 114, 467, 2079),
    (2089, 69, 109, 335, 2086),
    (2099, 33, 56, 297, 2097),
    (2111, 135, 266, 416, 2104),
    (2113, 47, 247, 402, 2107),
    (2129, 191, 305, 418, 2121),
    (2131, 40, 99, 406, 2126),
    (2137, 121, 145, 399, 2132),
    (2141, 210, 276, 453, 2132),
    (2143, 238, 298, 383, 2136),
    (2153, 128, 329, 390, 2146),
    (2161, 49, 196, 273, 2159),
    (2179, 14, 91, 238, 2178),
    (2203, 219, 336, 376, 2196),
    (2207, 65, 82, 305, 2205),
    (2213, 64, 86, 488, 2205),
    (2221, 135, 187, 274, 2219),
    (2237, 108, 221, 534, 2226),
    (2239, 111, 151, 440, 2233),
    (2243, 94, 353, 357, 2237),
    (2251, 60, 126, 235, 2250),
    (2267, 21, 179, 467, 2260),
    (2269, 1, 3, 249, 2268),
    (2273, 41, 79, 425, 2268),
    (2281, 105, 156, 220, 2280),
    (2287, 182, 229, 517, 2277),
    (2293, 46, 55, 315, 2291),
    (2297, 100, 273, 494, 2288)
  ]
  let small : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61]
  have keys : ∀ r : Fin 256, 121 < 2048+r.val →
      (2048+r.val ∈ W.map Prod.fst) ∨ small.any (fun q => (2048+r.val)%q == 0) = true := by
    decide +kernel
  intro r p hlarge hprime
  rcases keys r hlarge with hk | hcomp
  · apply extractWitness W p hk
    decide +kernel
  · exact (noSmallDivisor hlarge hprime hcomp).elim

set_option maxRecDepth 3000 in
set_option maxHeartbeats 600000 in
private theorem primeBlock9 : ∀ r : Fin 256,
    let p : ℕ := 2304 + r.val
    121 < p → p.Prime → IsSumOfFourDistinctCubes p := by
  let W : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
    (2309, 92, 118, 357, 2306),
    (2311, 293, 364, 597, 2293),
    (2333, 156, 218, 626, 2317),
    (2339, 28, 291, 419, 2333),
    (2341, 270, 273, 633, 2323),
    (2347, 259, 300, 414, 2340),
    (2351, 23, 194, 210, 2350),
    (2357, 3, 125, 245, 2356),
    (2371, 243, 323, 469, 2362),
    (2377, 2, 490, 513, 2362),
    (2381, 297, 533, 578, 2359),
    (2383, 201, 286, 413, 2377),
    (2389, 1, 216, 289, 2387),
    (2393, 150, 232, 329, 2390),
    (2399, 47, 319, 377, 2394),
    (2411, 10, 38, 518, 2403),
    (2417, 182, 233, 652, 2400),
    (2423, 186, 398, 414, 2415),
    (2437, 17, 169, 235, 2436),
    (2441, 42, 137, 321, 2439),
    (2447, 275, 311, 504, 2437),
    (2459, 116, 160, 518, 2451),
    (2467, 118, 202, 203, 2466),
    (2473, 105, 399, 610, 2457),
    (2477, 155, 181, 357, 2474),
    (2503, 7, 118, 506, 2496),
    (2521, 30, 271, 455, 2515),
    (2531, 8, 56, 267, 2530),
    (2539, 43, 287, 481, 2532),
    (2543, 113, 162, 321, 2541),
    (2549, 65, 261, 343, 2546),
    (2551, 55, 364, 366, 2546),
    (2557, 64, 267, 271, 2555)
  ]
  let small : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61]
  have keys : ∀ r : Fin 256, 121 < 2304+r.val →
      (2304+r.val ∈ W.map Prod.fst) ∨ small.any (fun q => (2304+r.val)%q == 0) = true := by
    decide +kernel
  intro r p hlarge hprime
  rcases keys r hlarge with hk | hcomp
  · apply extractWitness W p hk
    decide +kernel
  · exact (noSmallDivisor hlarge hprime hcomp).elim

set_option maxRecDepth 3000 in
set_option maxHeartbeats 600000 in
private theorem primeBlock10 : ∀ r : Fin 256,
    let p : ℕ := 2560 + r.val
    121 < p → p.Prime → IsSumOfFourDistinctCubes p := by
  let W : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
    (2579, 3, 104, 266, 2578),
    (2591, 170, 210, 591, 2580),
    (2593, 61, 234, 301, 2591),
    (2609, 20, 89, 466, 2604),
    (2617, 294, 334, 466, 2609),
    (2621, 392, 469, 798, 2588),
    (2633, 78, 466, 593, 2618),
    (2647, 207, 244, 662, 2632),
    (2657, 37, 329, 450, 2651),
    (2659, 269, 292, 343, 2655),
    (2663, 161, 174, 321, 2661),
    (2671, 212, 249, 469, 2665),
    (2677, 304, 445, 461, 2667),
    (2683, 4, 59, 532, 2676),
    (2687, 247, 287, 297, 2684),
    (2689, 120, 175, 331, 2687),
    (2693, 7, 144, 503, 2687),
    (2699, 72, 222, 611, 2688),
    (2707, 202, 305, 679, 2691),
    (2711, 87, 448, 620, 2696),
    (2713, 24, 39, 445, 2709),
    (2719, 145, 223, 546, 2711),
    (2729, 241, 294, 302, 2726),
    (2731, 102, 426, 427, 2724),
    (2741, 193, 428, 455, 2733),
    (2749, 159, 392, 415, 2743),
    (2753, 141, 144, 341, 2751),
    (2767, 166, 252, 519, 2760),
    (2777, 265, 269, 315, 2774),
    (2789, 382, 549, 581, 2771),
    (2791, 3, 364, 517, 2783),
    (2797, 35, 55, 547, 2790),
    (2801, 287, 506, 559, 2787),
    (2803, 160, 329, 379, 2799)
  ]
  let small : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61]
  have keys : ∀ r : Fin 256, 121 < 2560+r.val →
      (2560+r.val ∈ W.map Prod.fst) ∨ small.any (fun q => (2560+r.val)%q == 0) = true := by
    decide +kernel
  intro r p hlarge hprime
  rcases keys r hlarge with hk | hcomp
  · apply extractWitness W p hk
    decide +kernel
  · exact (noSmallDivisor hlarge hprime hcomp).elim

set_option maxRecDepth 3000 in
set_option maxHeartbeats 600000 in
private theorem primeBlock11 : ∀ r : Fin 256,
    let p : ℕ := 2816 + r.val
    121 < p → p.Prime → IsSumOfFourDistinctCubes p := by
  let W : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
    (2819, 122, 352, 419, 2814),
    (2833, 117, 268, 301, 2831),
    (2837, 276, 554, 578, 2821),
    (2843, 274, 374, 494, 2835),
    (2851, 79, 298, 413, 2847),
    (2857, 67, 135, 279, 2856),
    (2861, 119, 338, 705, 2845),
    (2879, 16, 131, 581, 2871),
    (2887, 96, 196, 255, 2886),
    (2897, 413, 426, 535, 2885),
    (2903, 95, 122, 780, 2884),
    (2909, 2, 291, 425, 2905),
    (2917, 63, 118, 911, 2887),
    (2927, 191, 393, 516, 2919),
    (2939, 155, 222, 224, 2938),
    (2953, 24, 126, 289, 2952),
    (2957, 90, 182, 269, 2956),
    (2963, 43, 329, 351, 2960),
    (2969, 64, 203, 531, 2963),
    (2971, 54, 135, 469, 2967),
    (2999, 146, 450, 455, 2992),
    (3001, 94, 180, 273, 3000),
    (3011, 44, 72, 299, 3010),
    (3019, 208, 357, 547, 3011),
    (3023, 360, 455, 472, 3014),
    (3037, 103, 225, 413, 3034),
    (3041, 178, 398, 737, 3024),
    (3049, 95, 325, 424, 3045),
    (3061, 127, 293, 553, 3054),
    (3067, 44, 499, 742, 3048)
  ]
  let small : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61]
  have keys : ∀ r : Fin 256, 121 < 2816+r.val →
      (2816+r.val ∈ W.map Prod.fst) ∨ small.any (fun q => (2816+r.val)%q == 0) = true := by
    decide +kernel
  intro r p hlarge hprime
  rcases keys r hlarge with hk | hcomp
  · apply extractWitness W p hk
    decide +kernel
  · exact (noSmallDivisor hlarge hprime hcomp).elim

set_option maxRecDepth 3000 in
set_option maxHeartbeats 600000 in
private theorem primeBlock12 : ∀ r : Fin 256,
    let p : ℕ := 3072 + r.val
    121 < p → p.Prime → IsSumOfFourDistinctCubes p := by
  let W : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
    (3079, 3, 188, 547, 3073),
    (3083, 14, 419, 742, 3066),
    (3089, 23, 25, 441, 3086),
    (3109, 85, 94, 302, 3108),
    (3119, 42, 375, 644, 3108),
    (3121, 15, 68, 559, 3115),
    (3137, 133, 386, 489, 3131),
    (3163, 399, 495, 778, 3141),
    (3167, 390, 399, 528, 3158),
    (3169, 333, 377, 448, 3163),
    (3181, 139, 204, 663, 3171),
    (3187, 27, 204, 280, 3186),
    (3191, 21, 341, 373, 3188),
    (3203, 87, 263, 581, 3196),
    (3209, 161, 222, 640, 3200),
    (3217, 51, 385, 605, 3208),
    (3221, 106, 143, 567, 3215),
    (3229, 36, 462, 493, 3222),
    (3251, 318, 467, 532, 3242),
    (3253, 200, 301, 537, 3247),
    (3257, 43, 296, 335, 3255),
    (3259, 159, 333, 442, 3255),
    (3271, 127, 382, 413, 3267),
    (3299, 30, 59, 546, 3294),
    (3301, 57, 402, 403, 3297),
    (3307, 147, 208, 656, 3298),
    (3313, 232, 553, 564, 3302),
    (3319, 259, 348, 417, 3315),
    (3323, 171, 336, 605, 3315)
  ]
  let small : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61]
  have keys : ∀ r : Fin 256, 121 < 3072+r.val →
      (3072+r.val ∈ W.map Prod.fst) ∨ small.any (fun q => (3072+r.val)%q == 0) = true := by
    decide +kernel
  intro r p hlarge hprime
  rcases keys r hlarge with hk | hcomp
  · apply extractWitness W p hk
    decide +kernel
  · exact (noSmallDivisor hlarge hprime hcomp).elim

set_option maxRecDepth 3000 in
set_option maxHeartbeats 600000 in
private theorem primeBlock13 : ∀ r : Fin 256,
    let p : ℕ := 3328 + r.val
    121 < p → p.Prime → IsSumOfFourDistinctCubes p := by
  let W : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
    (3329, 123, 279, 350, 3327),
    (3331, 35, 363, 373, 3328),
    (3343, 435, 724, 777, 3315),
    (3347, 35, 288, 351, 3345),
    (3359, 350, 383, 412, 3354),
    (3361, 152, 184, 289, 3360),
    (3371, 68, 310, 651, 3362),
    (3373, 378, 416, 565, 3364),
    (3389, 91, 287, 707, 3378),
    (3391, 82, 364, 794, 3375),
    (3407, 327, 742, 788, 3380),
    (3413, 93, 170, 308, 3412),
    (3433, 181, 537, 539, 3424),
    (3449, 322, 353, 624, 3440),
    (3457, 84, 145, 470, 3454),
    (3461, 268, 741, 755, 3437),
    (3463, 87, 163, 406, 3461),
    (3467, 207, 343, 389, 3464),
    (3469, 170, 469, 600, 3460),
    (3491, 84, 208, 683, 3482),
    (3499, 298, 299, 679, 3489),
    (3511, 27, 295, 364, 3509),
    (3517, 325, 432, 602, 3508),
    (3527, 35, 633, 843, 3504),
    (3529, 78, 304, 809, 3514),
    (3533, 258, 373, 644, 3524),
    (3539, 323, 453, 595, 3530),
    (3541, 178, 469, 536, 3534),
    (3547, 26, 76, 483, 3544),
    (3557, 90, 274, 917, 3536),
    (3559, 111, 283, 708, 3549),
    (3571, 111, 511, 736, 3557),
    (3581, 152, 494, 525, 3574),
    (3583, 127, 430, 609, 3575)
  ]
  let small : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61]
  have keys : ∀ r : Fin 256, 121 < 3328+r.val →
      (3328+r.val ∈ W.map Prod.fst) ∨ small.any (fun q => (3328+r.val)%q == 0) = true := by
    decide +kernel
  intro r p hlarge hprime
  rcases keys r hlarge with hk | hcomp
  · apply extractWitness W p hk
    decide +kernel
  · exact (noSmallDivisor hlarge hprime hcomp).elim

set_option maxRecDepth 3000 in
set_option maxHeartbeats 600000 in
private theorem primeBlock14 : ∀ r : Fin 256,
    let p : ℕ := 3584 + r.val
    121 < p → p.Prime → IsSumOfFourDistinctCubes p := by
  let W : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
    (3593, 14, 429, 727, 3581),
    (3607, 63, 402, 592, 3600),
    (3613, 64, 221, 304, 3612),
    (3617, 182, 356, 640, 3609),
    (3623, 290, 295, 672, 3614),
    (3631, 55, 154, 731, 3621),
    (3637, 205, 238, 260, 3636),
    (3643, 18, 230, 475, 3640),
    (3659, 77, 289, 600, 3653),
    (3671, 306, 446, 946, 3647),
    (3673, 494, 553, 822, 3652),
    (3677, 39, 203, 579, 3672),
    (3691, 32, 214, 483, 3688),
    (3697, 133, 159, 540, 3693),
    (3701, 117, 354, 542, 3696),
    (3709, 193, 462, 607, 3701),
    (3719, 159, 182, 582, 3714),
    (3727, 7, 62, 346, 3726),
    (3733, 176, 277, 462, 3730),
    (3739, 35, 444, 547, 3733),
    (3761, 215, 245, 261, 3760),
    (3767, 15, 574, 578, 3758),
    (3769, 164, 196, 313, 3768),
    (3779, 227, 343, 545, 3774),
    (3793, 17, 42, 637, 3787),
    (3797, 177, 371, 488, 3793),
    (3803, 78, 141, 437, 3801),
    (3821, 333, 377, 556, 3815),
    (3823, 4, 265, 539, 3819),
    (3833, 1, 408, 581, 3827)
  ]
  let small : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61]
  have keys : ∀ r : Fin 256, 121 < 3584+r.val →
      (3584+r.val ∈ W.map Prod.fst) ∨ small.any (fun q => (3584+r.val)%q == 0) = true := by
    decide +kernel
  intro r p hlarge hprime
  rcases keys r hlarge with hk | hcomp
  · apply extractWitness W p hk
    decide +kernel
  · exact (noSmallDivisor hlarge hprime hcomp).elim

set_option maxRecDepth 3000 in
set_option maxHeartbeats 600000 in
private theorem primeBlock15 : ∀ r : Fin 256,
    let p : ℕ := 3840 + r.val
    121 < p → p.Prime → IsSumOfFourDistinctCubes p := by
  let W : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
    (3847, 21, 40, 891, 3831),
    (3851, 444, 596, 715, 3836),
    (3853, 84, 361, 507, 3849),
    (3863, 3, 56, 447, 3861),
    (3877, 182, 325, 456, 3874),
    (3881, 137, 663, 922, 3857),
    (3889, 162, 208, 497, 3886),
    (3907, 309, 343, 407, 3904),
    (3911, 134, 311, 847, 3897),
    (3917, 149, 266, 288, 3916),
    (3919, 352, 465, 509, 3913),
    (3923, 258, 579, 588, 3914),
    (3929, 210, 233, 290, 3928),
    (3931, 154, 435, 526, 3926),
    (3943, 271, 385, 666, 3935),
    (3947, 52, 99, 518, 3944),
    (3967, 84, 127, 451, 3965),
    (3989, 139, 245, 797, 3978),
    (4001, 28, 170, 617, 3996),
    (4003, 123, 234, 322, 4002),
    (4007, 119, 477, 507, 4002),
    (4013, 147, 397, 869, 3998),
    (4019, 320, 400, 662, 4011),
    (4021, 117, 358, 1050, 3996),
    (4027, 72, 358, 731, 4018),
    (4049, 154, 276, 497, 4046),
    (4051, 27, 652, 889, 4031),
    (4057, 336, 361, 398, 4054),
    (4073, 168, 468, 662, 4065),
    (4079, 139, 227, 617, 4074),
    (4091, 146, 556, 651, 4082),
    (4093, 40, 125, 364, 4092)
  ]
  let small : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61]
  have keys : ∀ r : Fin 256, 121 < 3840+r.val →
      (3840+r.val ∈ W.map Prod.fst) ∨ small.any (fun q => (3840+r.val)%q == 0) = true := by
    decide +kernel
  intro r p hlarge hprime
  rcases keys r hlarge with hk | hcomp
  · apply extractWitness W p hk
    decide +kernel
  · exact (noSmallDivisor hlarge hprime hcomp).elim

theorem finitePrimePrefix : ∀ p : Fin 4097, 121 < p.val → p.val.Prime → IsSumOfFourDistinctCubes p.val := by
  intro p hlarge hprime
  have hb : p.val/256 < 16 := by
    have hp := p.isLt
    by_contra! hge
    have he : p.val = 4096 := by omega
    exact noSmallDivisor (by decide : 121 < (4096:ℕ)) (he ▸ hprime) (by decide)
  have he : p.val = 256*(p.val/256)+p.val%256 := by omega
  let r : Fin 256 := ⟨p.val%256, Nat.mod_lt _ (by decide)⟩
  have run (block : ℕ) (h : p.val = 256*block+p.val%256)
      (hc : ∀ t : Fin 256, 121 < 256*block+t.val → (256*block+t.val).Prime →
        IsSumOfFourDistinctCubes (256*block+t.val)) : IsSumOfFourDistinctCubes p.val := by
    have hh := hc r (h ▸ hlarge) (h ▸ hprime)
    exact h.symm ▸ hh
  generalize p.val/256 = block at hb he
  interval_cases block
  · exact run 0 he primeBlock0
  · exact run 1 he primeBlock1
  · exact run 2 he primeBlock2
  · exact run 3 he primeBlock3
  · exact run 4 he primeBlock4
  · exact run 5 he primeBlock5
  · exact run 6 he primeBlock6
  · exact run 7 he primeBlock7
  · exact run 8 he primeBlock8
  · exact run 9 he primeBlock9
  · exact run 10 he primeBlock10
  · exact run 11 he primeBlock11
  · exact run 12 he primeBlock12
  · exact run 13 he primeBlock13
  · exact run 14 he primeBlock14
  · exact run 15 he primeBlock15

end A384132Cubes

namespace A384132Cubes

private theorem cubeModNine (a : ℕ) : a^3 ≡ (a%3)^3 [MOD 9] := by
  have hdiv : 3 ∣ 9 := by decide
  have he : a%3 = (a%9)%3 := (Nat.mod_mod_of_dvd a hdiv).symm
  change a^3%9 = (a%3)^3%9
  conv_lhs => rw [Nat.pow_mod]
  rw [he]
  have hlt : a%9 < 9 := Nat.mod_lt _ (by decide)
  generalize a%9 = b at *
  interval_cases b <;> decide

private theorem countTable : ∀ a b c d t : Fin 3, t.val ≠ 0 →
    (a.val^3+b.val^3+c.val^3+d.val^3)%9 = t.val^3%9 →
    let n := (if a.val = 0 then 1 else 0)+(if b.val = 0 then 1 else 0)+
      (if c.val = 0 then 1 else 0)+(if d.val = 0 then 1 else 0)
    n = 1 ∨ n = 3 := by decide +kernel

theorem residueProfile {x y z w k : ℕ} (hk : k%3 ≠ 0) (he : x^3+y^3+z^3+w^3=k^3) :
    let n := (if x%3 = 0 then 1 else 0)+(if y%3 = 0 then 1 else 0)+
      (if z%3 = 0 then 1 else 0)+(if w%3 = 0 then 1 else 0)
    n = 1 ∨ n = 3 := by
  have hmod := (((cubeModNine x).add (cubeModNine y)).add (cubeModNine z)).add (cubeModNine w)
  rw [he] at hmod
  have heq := hmod.symm.trans (cubeModNine k)
  exact countTable ⟨x%3,Nat.mod_lt _ (by decide)⟩ ⟨y%3,Nat.mod_lt _ (by decide)⟩
    ⟨z%3,Nat.mod_lt _ (by decide)⟩ ⟨w%3,Nat.mod_lt _ (by decide)⟩
    ⟨k%3,Nat.mod_lt _ (by decide)⟩ hk heq

end A384132Cubes

namespace A384132Cubes
open Finset

theorem affineRescaling {ι : Type*} [Fintype ι] (a b : ι → ℝ) (c d : ℝ) (hc : 0 < c)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (h : ∀ t : ℕ, ∑ i, (a i*(t:ℝ)+b i)^3 = (c*(t:ℝ)+d)^3) :
    ∀ i, c*b i = d*a i := by
  let A := ∑ i, a i^3
  let B := ∑ i, a i^2*b i
  let C := ∑ i, a i*b i^2
  let D := ∑ i, b i^3
  have coefficients (t : ℕ) :
      (t:ℝ)^3*A + (3*(t:ℝ)^2)*B + (3*(t:ℝ))*C + D =
        (t:ℝ)^3*c^3 + (3*(t:ℝ)^2)*(c^2*d) + (3*(t:ℝ))*(c*d^2) + d^3 := by
    calc
      _ = ∑ i, ((t:ℝ)^3*a i^3 + (3*(t:ℝ)^2)*(a i^2*b i) + (3*(t:ℝ))*(a i*b i^2) + b i^3) := by
        simp only [A,B,C,D,mul_sum,sum_add_distrib]
      _ = ∑ i, (a i*(t:ℝ)+b i)^3 := by
        apply sum_congr rfl
        intro i _
        ring
      _ = (c*(t:ℝ)+d)^3 := h t
      _ = _ := by ring
  have h0 := coefficients 0
  have h1 := coefficients 1
  have h2 := coefficients 2
  have h3 := coefficients 3
  norm_num at h0 h1 h2 h3
  have hA : A = c^3 := by linarith only [h0,h1,h2,h3]
  have hB : B = c^2*d := by linarith only [h0,h1,h2,h3]
  have hC : C = c*d^2 := by linarith only [h0,h1,h2,h3]
  have hD : D = d^3 := by linarith only [h0]
  have hsquares : (∑ i, a i*(c*b i-d*a i)^2) = 0 := by
    calc
      _ = ∑ i, (c^2*(a i*b i^2) - (2*c*d)*(a i^2*b i) + d^2*a i^3) := by
        apply sum_congr rfl
        intro i _
        ring
      _ = c^2*C - (2*c*d)*B + d^2*A := by
        simp only [A,B,C,sum_add_distrib,sum_sub_distrib,mul_sum]
      _ = _ := by rw [hA,hB,hC]; ring
  have hnonzero (i : ι) (hi : a i ≠ 0) : c*b i = d*a i := by
    have hz := (sum_eq_zero_iff_of_nonneg (fun j (_ : j ∈ (univ : Finset ι)) =>
      mul_nonneg (ha j) (sq_nonneg (c*b j-d*a j)))).mp hsquares i (mem_univ i)
    have hp := (mul_eq_zero.mp hz).resolve_left hi
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hp)
  let q := d/c
  have heq (i : ι) (hi : a i ≠ 0) : b i = q*a i := by
    have hqi := hnonzero i hi
    change b i = d/c*a i
    rw [div_mul_eq_mul_div]
    apply (eq_div_iff hc.ne').2
    linarith only [hqi]
  have hqsum : (∑ i, (q*a i)^3) = d^3 := by
    simp_rw [mul_pow]
    rw [← mul_sum]
    change q^3*A = d^3
    rw [hA]
    dsimp [q]
    field_simp
  have hdiff : (∑ i, (b i^3 - (q*a i)^3)) = 0 := by
    rw [sum_sub_distrib, hqsum]
    exact sub_eq_zero.mpr hD
  have hdnonneg (i : ι) : 0 ≤ b i^3 - (q*a i)^3 := by
    by_cases hz : a i = 0
    · simpa [hz] using pow_nonneg (hb i) 3
    · simp [heq i hz]
  intro i
  by_cases hz : a i = 0
  · have hh := (sum_eq_zero_iff_of_nonneg (fun j _ => hdnonneg j)).mp hdiff i (mem_univ i)
    have hbz : b i^3 = 0 := by simpa [hz] using hh
    simp [hz, eq_zero_of_pow_eq_zero hbz]
  · exact hnonzero i hz

end A384132Cubes

namespace A384132Cubes
open Finset

theorem affinePrimeBound (a b : Fin 4 → ℕ) {c d : ℕ} (hc : 0 < c)
    (h : ∀ t : ℕ, ∑ i, (a i*t+b i)^3 = (c*t+d)^3) (t : ℕ)
    (hp : (c*t+d).Prime) (hpos : ∀ i, 0 < a i*t+b i) : c*t+d ≤ c := by
  let p := c*t+d
  let x (i : Fin 4) := a i*t+b i
  have hreal (v : ℕ) : ∑ i, ((a i:ℝ)*(v:ℝ)+(b i:ℝ))^3 = ((c:ℝ)*(v:ℝ)+(d:ℝ))^3 := by
    exact_mod_cast h v
  have hlinear : c*b 0 = d*a 0 := by
    exact_mod_cast affineRescaling (fun i => (a i:ℝ)) (fun i => (b i:ℝ)) (c:ℝ) (d:ℝ)
      (by exact_mod_cast hc) (fun _ => by positivity) (fun _ => by positivity) hreal 0
  have hmul : c*x 0 = p*a 0 := by
    calc
      c*x 0 = c*a 0*t + c*b 0 := by dsimp [x]; ring
      _ = p*a 0 := by rw [hlinear]; dsimp [p]; ring
  have hxlt : x 0 < p := by
    have hs : x 0^3+x 1^3 ≤ p^3 := by
      calc
        _ = ∑ i ∈ ({0,1}:Finset (Fin 4)), x i^3 := by simp
        _ ≤ ∑ i, x i^3 := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
        _ = _ := h t
    by_contra! hle
    have hpow : p^3 ≤ x 0^3 := Nat.pow_le_pow_left hle 3
    have hx1 : 0 < x 1^3 := pow_pos (hpos 1) _
    omega
  by_contra! hcp
  have hpdvd : p ∣ c*x 0 := ⟨a 0,hmul⟩
  exact (hp.dvd_mul.mp hpdvd).elim
    (Nat.not_dvd_of_pos_of_lt hc hcp) (Nat.not_dvd_of_pos_of_lt (hpos 0) hxlt)

end A384132Cubes

namespace OMA.R_oeis_a384132_R1_H2_R1_H1_R1
open OMA.S_oeis_a384132

/-- The remaining primes congruent to one modulo three. -/
def H1 : Prop :=
  ∀ p : ℕ, 4096 < p → p.Prime → p%3 = 1 → IsSumOfFourDistinctCubes p

/-- The remaining primes congruent to two modulo three. -/
def H2 : Prop :=
  ∀ p : ℕ, 4096 < p → p.Prime → p%3 = 2 → IsSumOfFourDistinctCubes p

theorem main : H1 → H2 → OMA.R_oeis_a384132_R1_H2_R1.H1 := by
  intro h₁ h₂ p hlarge hp
  by_cases hb : 4096 < p
  · have hnonzero : p%3 ≠ 0 := by
      intro hz
      have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero hz
      rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega
    have hs : p%3 = 1 ∨ p%3 = 2 := by omega
    exact hs.elim (h₁ p hb hp) (h₂ p hb hp)
  · exact A384132Cubes.finitePrimePrefix ⟨p,by omega⟩ hlarge hp

end OMA.R_oeis_a384132_R1_H2_R1_H1_R1
