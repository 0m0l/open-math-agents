import OMAReductions.R_OeisA247824_conjecture_1_R1_H1_R1

/-!
# Proof of Step H1 of `OeisA247824.conjecture_1.R1.H1.R1`

For each `1 <= n <= 300`, we certify the prime values `p_n` and `p_m`
via a `277`-smooth prime wheel scan up to `74528` (split into 8 kernel
blocks) and verify `(m + n) | (p_m + p_n)` for explicit `m > 0`.
-/

namespace OMA.ProofOeisA247824R1H1R1H1

private def wheel277 : ℕ := 0x91e4ae8ce14903e8cd93b38ce759a5325611594f4e9b5eb93ef1140b93f096d336d0880f5d108c422ddd60f5e533d6

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem wheel277_small : wheel277 ∣ Nat.factorial 277 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem wheel277_power : Nat.factorial 277 ∣ wheel277 ^ 277 := by decide +kernel

private theorem wheel277_dvd_iff {p : ℕ} (hp : p.Prime) : p ∣ wheel277 ↔ p ≤ 277 :=
  ⟨fun h => hp.dvd_factorial.mp (h.trans wheel277_small),
    fun h => hp.dvd_of_dvd_pow ((Nat.dvd_factorial hp.pos h).trans wheel277_power)⟩

private lemma gcd_test {x cut product : ℕ} (hx : cut < x) (h2 : 1 < x)
    (cap : x < (cut + 1) ^ 2)
    (wheel_spec : ∀ p : ℕ, p.Prime → (p ∣ product ↔ p ≤ cut)) :
    Nat.gcd x product = 1 ↔ x.Prime := by
  constructor
  · intro hg
    by_contra hn
    have hp := Nat.minFac_prime (show x ≠ 1 by omega)
    have hs := Nat.minFac_sq_le_self (show 0 < x by omega) hn
    have bound : x.minFac ≤ cut := by nlinarith
    have hd := Nat.dvd_gcd (Nat.minFac_dvd x) ((wheel_spec _ hp).mpr bound)
    rw [hg] at hd
    have := Nat.le_of_dvd (by decide : 0 < 1) hd
    have := hp.two_le
    omega
  · intro hp
    exact Nat.coprime_iff_gcd_eq_one.mp
      (hp.coprime_iff_not_dvd.mpr (fun hd => (not_le_of_gt hx) ((wheel_spec _ hp).mp hd)))

private def smallWheel17 : ℕ := 0x1437eeecd8000

private def primeTest (cut product x : ℕ) : Bool :=
  if x ≤ cut then decide x.Prime else decide (Nat.gcd x product = 1)

private def prime75k (x : ℕ) : Bool :=
  if x ≤ 277 then primeTest 17 smallWheel17 x else decide (x < 75000 ∧ Nat.gcd x wheel277 = 1)

private lemma prime75k_eq {x : ℕ} (h : x < 75000) : prime75k x = true ↔ x.Prime := by
  have hf : smallWheel17 = Nat.factorial 17 := by decide +kernel
  unfold prime75k
  split_ifs with hs
  · unfold primeTest
    split_ifs with hsm
    · simp
    · simp only [decide_eq_true_eq, hf]
      exact gcd_test (by omega) (by omega) (by omega) (fun _ hp => hp.dvd_factorial)
  · simp only [decide_eq_true_eq, h, true_and]
    exact gcd_test (by omega) (by omega) (by omega) (fun _ hp => wheel277_dvd_iff hp)

private def scanTargets : ℕ → ℕ → ℕ → List (ℕ × ℕ) → Option ℕ
  | 0, _, idx, [] => some idx
  | 0, _, _, _ :: _ => none
  | fuel + 1, x, idx, rest =>
    if prime75k x then
      match rest with
      | (ti, tp) :: tl =>
        if decide (ti = idx) then
          if decide (tp = x) then scanTargets fuel (x + 1) (idx + 1) tl
          else none
        else
          scanTargets fuel (x + 1) (idx + 1) rest
      | [] => scanTargets fuel (x + 1) (idx + 1) []
    else
      scanTargets fuel (x + 1) idx rest

private lemma scanTargets_sound :
    ∀ fuel x idx rest endIdx, x + fuel ≤ 75000 → Nat.count Nat.Prime x = idx →
      scanTargets fuel x idx rest = some endIdx →
      Nat.count Nat.Prime (x + fuel) = endIdx ∧
      ∀ pair ∈ rest, Nat.nth Nat.Prime pair.1 = pair.2
  | 0, x, idx, [], endIdx, _, hcnt, hscan => by
    simp only [scanTargets, Option.some.injEq] at hscan
    subst hscan
    exact ⟨by simpa using hcnt, fun _ h => by simp at h⟩
  | 0, _, _, _ :: _, _, _, _, hscan => by
    simp [scanTargets] at hscan
  | fuel + 1, x, idx, rest, endIdx, hcap, hcnt, hscan => by
    unfold scanTargets at hscan
    have hxlt : x < 75000 := by omega
    by_cases hpb : prime75k x = true
    · rw [if_pos hpb] at hscan
      have hxp : x.Prime := (prime75k_eq hxlt).mp hpb
      have hcnt_next : Nat.count Nat.Prime (x + 1) = idx + 1 := by
        rw [Nat.count_succ, hcnt, if_pos hxp]
      cases rest with
      | nil =>
        have ih := scanTargets_sound fuel (x + 1) (idx + 1) [] endIdx (by omega) hcnt_next hscan
        exact ⟨by rw [show x + (fuel + 1) = x + 1 + fuel by omega]; exact ih.1, ih.2⟩
      | cons hd tl =>
        rcases hd with ⟨ti, tp⟩
        dsimp only at hscan
        by_cases hti : decide (ti = idx) = true
        · rw [if_pos hti] at hscan
          rw [decide_eq_true_eq] at hti
          by_cases htp : decide (tp = x) = true
          · rw [if_pos htp] at hscan
            rw [decide_eq_true_eq] at htp
            have ih := scanTargets_sound fuel (x + 1) (idx + 1) tl endIdx (by omega) hcnt_next hscan
            refine ⟨by rw [show x + (fuel + 1) = x + 1 + fuel by omega]; exact ih.1, ?_⟩
            intro pair hmem
            rcases List.mem_cons.mp hmem with rfl | htl
            · dsimp only
              rw [hti, htp, ← hcnt]
              exact Nat.nth_count hxp
            · exact ih.2 pair htl
          · rw [if_neg htp] at hscan
            simp at hscan
        · rw [if_neg hti] at hscan
          have ih := scanTargets_sound fuel (x + 1) (idx + 1) ((ti, tp) :: tl) endIdx (by omega) hcnt_next hscan
          exact ⟨by rw [show x + (fuel + 1) = x + 1 + fuel by omega]; exact ih.1, ih.2⟩
    · rw [if_neg hpb] at hscan
      have hxnp : ¬ x.Prime := fun hp => hpb ((prime75k_eq hxlt).mpr hp)
      have hcnt_eq : Nat.count Nat.Prime (x + 1) = idx := by
        rw [Nat.count_succ, hcnt, if_neg hxnp, add_zero]
      have ih := scanTargets_sound fuel (x + 1) idx rest endIdx (by omega) hcnt_eq hscan
      exact ⟨by rw [show x + (fuel + 1) = x + 1 + fuel by omega]; exact ih.1, ih.2⟩

private def targets0 : List (ℕ × ℕ) := [(0,2), (1,3), (2,5), (3,7), (4,11), (5,13), (6,17), (7,19), (8,23), (9,29), (10,31), (11,37), (12,41), (13,43), (14,47), (15,53), (16,59), (17,61), (18,67), (19,71), (20,73), (21,79), (22,83), (23,89), (24,97), (25,101), (26,103), (27,107), (28,109), (29,113), (30,127), (31,131), (32,137), (33,139), (34,149), (35,151), (36,157), (37,163), (38,167), (39,173), (40,179), (41,181), (42,191), (43,193), (44,197), (45,199), (46,211), (47,223), (48,227), (49,229), (50,233), (51,239), (52,241), (53,251), (54,257), (55,263), (56,269), (57,271), (58,277), (59,281), (60,283), (61,293), (62,307), (63,311), (64,313), (65,317), (66,331), (67,337), (68,347), (69,349), (70,353), (71,359), (72,367), (73,373), (74,379), (75,383), (76,389), (77,397), (78,401), (79,409), (80,419), (81,421), (82,431), (83,433), (84,439), (85,443), (86,449), (87,457), (88,461), (89,463), (90,467), (91,479), (92,487), (93,491), (94,499), (95,503), (96,509), (97,521), (98,523), (99,541), (100,547), (101,557), (102,563), (103,569), (104,571), (105,577), (106,587), (107,593), (108,599), (109,601), (110,607), (111,613), (112,617), (113,619), (114,631), (115,641), (116,643), (117,647), (118,653), (119,659), (120,661), (121,673), (122,677), (123,683), (124,691), (125,701), (126,709), (127,719), (128,727), (129,733), (130,739), (131,743), (132,751), (133,757), (134,761), (135,769), (136,773), (137,787), (138,797), (139,809), (140,811), (141,821), (142,823), (143,827), (144,829), (145,839), (146,853), (147,857), (148,859), (149,863), (150,877), (151,881), (152,883), (153,887), (154,907), (155,911), (156,919), (157,929), (158,937), (159,941), (160,947), (161,953), (162,967), (163,971), (164,977), (165,983), (166,991), (167,997), (168,1009), (169,1013), (170,1019), (171,1021), (172,1031), (173,1033), (174,1039), (175,1049), (176,1051), (177,1061), (178,1063), (179,1069), (180,1087), (181,1091), (182,1093), (183,1097), (184,1103), (185,1109), (186,1117), (187,1123), (188,1129), (189,1151), (190,1153), (191,1163), (192,1171), (193,1181), (194,1187), (195,1193), (196,1201), (197,1213), (198,1217), (199,1223), (200,1229), (201,1231), (202,1237), (203,1249), (204,1259), (205,1277), (206,1279), (207,1283), (208,1289), (209,1291), (210,1297), (211,1301), (212,1303), (213,1307), (214,1319), (215,1321), (216,1327), (217,1361), (218,1367), (219,1373), (220,1381), (221,1399), (222,1409), (223,1423), (224,1427), (225,1429), (226,1433), (227,1439), (228,1447), (229,1451), (230,1453), (231,1459), (232,1471), (233,1481), (234,1483), (235,1487), (236,1489), (237,1493), (238,1499), (239,1511), (240,1523), (241,1531), (242,1543), (243,1549), (244,1553), (245,1559), (246,1567), (247,1571), (248,1579), (249,1583), (250,1597), (251,1601), (252,1607), (253,1609), (254,1613), (255,1619), (256,1621), (257,1627), (258,1637), (259,1657), (260,1663), (261,1667), (262,1669), (263,1693), (264,1697), (265,1699), (266,1709), (267,1721), (268,1723), (269,1733), (270,1741), (271,1747), (272,1753), (273,1759), (274,1777), (275,1783), (276,1787), (277,1789), (278,1801), (279,1811), (280,1823), (281,1831), (282,1847), (283,1861), (284,1867), (285,1871), (286,1873), (287,1877), (288,1879), (289,1889), (290,1901), (291,1907), (292,1913), (293,1931), (294,1933), (295,1949), (296,1951), (297,1973), (298,1979), (299,1987), (533,3851), (539,3907), (541,3917), (544,3929), (549,3989), (550,4001), (552,4007), (554,4019), (556,4027), (557,4049), (558,4051), (559,4057), (565,4111), (566,4127), (570,4153), (572,4159), (573,4177), (574,4201), (575,4211), (576,4217), (579,4231), (580,4241), (581,4243), (582,4253), (586,4273), (587,4283), (591,4337), (592,4339), (594,4357), (596,4373)]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private def block0Checked : PLift (scanTargets 9316 0 0 targets0 = some 1152) := ⟨by decide +kernel⟩

private def targets1 : List (ℕ × ℕ) := [(1290,10589), (1315,10831), (1316,10837), (1319,10859), (1327,10937), (1328,10939), (1329,10949), (1332,10979), (1381,11467), (1384,11489), (1391,11551), (1392,11579), (1395,11597)]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private def block1Checked : PLift (scanTargets 9316 9316 1152 targets1 = some 2129) := ⟨by decide +kernel⟩

private def targets2 : List (ℕ × ℕ) := [(2991,27361), (2996,27427), (3008,27541)]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private def block2Checked : PLift (scanTargets 9316 18632 2129 targets2 = some 3050) := ⟨by decide +kernel⟩

private def targets3 : List (ℕ × ℕ) := [(3209,29573), (3214,29629), (3219,29671)]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private def block3Checked : PLift (scanTargets 9316 27948 3050 targets3 = some 3946) := ⟨by decide +kernel⟩

private def targets4 : List (ℕ × ℕ) := []
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private def block4Checked : PLift (scanTargets 9316 37264 3946 targets4 = some 4813) := ⟨by decide +kernel⟩

private def targets5 : List (ℕ × ℕ) := []
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private def block5Checked : PLift (scanTargets 9316 46580 4813 targets5 = some 5672) := ⟨by decide +kernel⟩

private def targets6 : List (ℕ × ℕ) := []
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private def block6Checked : PLift (scanTargets 9316 55896 5672 targets6 = some 6516) := ⟨by decide +kernel⟩

private def targets7 : List (ℕ × ℕ) := [(6865,69143), (6880,69313), (6909,69691), (7287,73847), (7300,73999), (7311,74131), (7350,74527)]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private def block7Checked : PLift (scanTargets 9316 65212 6516 targets7 = some 7351) := ⟨by decide +kernel⟩

private inductive PTree where
  | leaf : PTree
  | node : PTree → ℕ → ℕ → PTree → PTree

private def treeToList : PTree → List (ℕ × ℕ)
  | .leaf => []
  | .node l k v r => treeToList l ++ [(k, v)] ++ treeToList r

private def lookupP : PTree → ℕ → Option ℕ
  | .leaf, _ => none
  | .node l k v r, q =>
    if q < k then lookupP l q
    else if k < q then lookupP r q
    else some v

private lemma lookupP_mem : ∀ (t : PTree) (q v : ℕ), lookupP t q = some v → (q, v) ∈ treeToList t
  | .leaf, _, _, h => by simp [lookupP] at h
  | .node l k val r, q, v, h => by
    unfold lookupP at h
    split_ifs at h with hlt hgt
    · have ih := lookupP_mem l q v h
      simp [treeToList, ih]
    · have ih := lookupP_mem r q v h
      simp [treeToList, ih]
    · simp only [Option.some.injEq] at h
      have hqk : q = k := by omega
      subst hqk; subst h
      simp [treeToList]

private def pTree : PTree := (.node (.node (.node (.node (.node (.node (.node (.node (.node .leaf 0 2 .leaf) 1 3 .leaf) 2 5 (.node (.node .leaf 3 7 .leaf) 4 11 .leaf)) 5 13 (.node (.node (.node .leaf 6 17 .leaf) 7 19 .leaf) 8 23 (.node (.node .leaf 9 29 .leaf) 10 31 .leaf))) 11 37 (.node (.node (.node (.node .leaf 12 41 .leaf) 13 43 .leaf) 14 47 (.node (.node .leaf 15 53 .leaf) 16 59 .leaf)) 17 61 (.node (.node (.node .leaf 18 67 .leaf) 19 71 .leaf) 20 73 (.node .leaf 21 79 .leaf)))) 22 83 (.node (.node (.node (.node (.node .leaf 23 89 .leaf) 24 97 .leaf) 25 101 (.node (.node .leaf 26 103 .leaf) 27 107 .leaf)) 28 109 (.node (.node (.node .leaf 29 113 .leaf) 30 127 .leaf) 31 131 (.node .leaf 32 137 .leaf))) 33 139 (.node (.node (.node (.node .leaf 34 149 .leaf) 35 151 .leaf) 36 157 (.node (.node .leaf 37 163 .leaf) 38 167 .leaf)) 39 173 (.node (.node (.node .leaf 40 179 .leaf) 41 181 .leaf) 42 191 (.node .leaf 43 193 .leaf))))) 44 197 (.node (.node (.node (.node (.node (.node .leaf 45 199 .leaf) 46 211 .leaf) 47 223 (.node (.node .leaf 48 227 .leaf) 49 229 .leaf)) 50 233 (.node (.node (.node .leaf 51 239 .leaf) 52 241 .leaf) 53 251 (.node (.node .leaf 54 257 .leaf) 55 263 .leaf))) 56 269 (.node (.node (.node (.node .leaf 57 271 .leaf) 58 277 .leaf) 59 281 (.node (.node .leaf 60 283 .leaf) 61 293 .leaf)) 62 307 (.node (.node (.node .leaf 63 311 .leaf) 64 313 .leaf) 65 317 (.node .leaf 66 331 .leaf)))) 67 337 (.node (.node (.node (.node (.node .leaf 68 347 .leaf) 69 349 .leaf) 70 353 (.node (.node .leaf 71 359 .leaf) 72 367 .leaf)) 73 373 (.node (.node (.node .leaf 74 379 .leaf) 75 383 .leaf) 76 389 (.node .leaf 77 397 .leaf))) 78 401 (.node (.node (.node (.node .leaf 79 409 .leaf) 80 419 .leaf) 81 421 (.node (.node .leaf 82 431 .leaf) 83 433 .leaf)) 84 439 (.node (.node (.node .leaf 85 443 .leaf) 86 449 .leaf) 87 457 (.node .leaf 88 461 .leaf)))))) 89 463 (.node (.node (.node (.node (.node (.node (.node .leaf 90 467 .leaf) 91 479 .leaf) 92 487 (.node (.node .leaf 93 491 .leaf) 94 499 .leaf)) 95 503 (.node (.node (.node .leaf 96 509 .leaf) 97 521 .leaf) 98 523 (.node (.node .leaf 99 541 .leaf) 100 547 .leaf))) 101 557 (.node (.node (.node (.node .leaf 102 563 .leaf) 103 569 .leaf) 104 571 (.node (.node .leaf 105 577 .leaf) 106 587 .leaf)) 107 593 (.node (.node (.node .leaf 108 599 .leaf) 109 601 .leaf) 110 607 (.node .leaf 111 613 .leaf)))) 112 617 (.node (.node (.node (.node (.node .leaf 113 619 .leaf) 114 631 .leaf) 115 641 (.node (.node .leaf 116 643 .leaf) 117 647 .leaf)) 118 653 (.node (.node (.node .leaf 119 659 .leaf) 120 661 .leaf) 121 673 (.node .leaf 122 677 .leaf))) 123 683 (.node (.node (.node (.node .leaf 124 691 .leaf) 125 701 .leaf) 126 709 (.node (.node .leaf 127 719 .leaf) 128 727 .leaf)) 129 733 (.node (.node (.node .leaf 130 739 .leaf) 131 743 .leaf) 132 751 (.node .leaf 133 757 .leaf))))) 134 761 (.node (.node (.node (.node (.node (.node .leaf 135 769 .leaf) 136 773 .leaf) 137 787 (.node (.node .leaf 138 797 .leaf) 139 809 .leaf)) 140 811 (.node (.node (.node .leaf 141 821 .leaf) 142 823 .leaf) 143 827 (.node .leaf 144 829 .leaf))) 145 839 (.node (.node (.node (.node .leaf 146 853 .leaf) 147 857 .leaf) 148 859 (.node (.node .leaf 149 863 .leaf) 150 877 .leaf)) 151 881 (.node (.node (.node .leaf 152 883 .leaf) 153 887 .leaf) 154 907 (.node .leaf 155 911 .leaf)))) 156 919 (.node (.node (.node (.node (.node .leaf 157 929 .leaf) 158 937 .leaf) 159 941 (.node (.node .leaf 160 947 .leaf) 161 953 .leaf)) 162 967 (.node (.node (.node .leaf 163 971 .leaf) 164 977 .leaf) 165 983 (.node .leaf 166 991 .leaf))) 167 997 (.node (.node (.node (.node .leaf 168 1009 .leaf) 169 1013 .leaf) 170 1019 (.node (.node .leaf 171 1021 .leaf) 172 1031 .leaf)) 173 1033 (.node (.node (.node .leaf 174 1039 .leaf) 175 1049 .leaf) 176 1051 (.node .leaf 177 1061 .leaf))))))) 178 1063 (.node (.node (.node (.node (.node (.node (.node (.node .leaf 179 1069 .leaf) 180 1087 .leaf) 181 1091 (.node (.node .leaf 182 1093 .leaf) 183 1097 .leaf)) 184 1103 (.node (.node (.node .leaf 185 1109 .leaf) 186 1117 .leaf) 187 1123 (.node (.node .leaf 188 1129 .leaf) 189 1151 .leaf))) 190 1153 (.node (.node (.node (.node .leaf 191 1163 .leaf) 192 1171 .leaf) 193 1181 (.node (.node .leaf 194 1187 .leaf) 195 1193 .leaf)) 196 1201 (.node (.node (.node .leaf 197 1213 .leaf) 198 1217 .leaf) 199 1223 (.node .leaf 200 1229 .leaf)))) 201 1231 (.node (.node (.node (.node (.node .leaf 202 1237 .leaf) 203 1249 .leaf) 204 1259 (.node (.node .leaf 205 1277 .leaf) 206 1279 .leaf)) 207 1283 (.node (.node (.node .leaf 208 1289 .leaf) 209 1291 .leaf) 210 1297 (.node .leaf 211 1301 .leaf))) 212 1303 (.node (.node (.node (.node .leaf 213 1307 .leaf) 214 1319 .leaf) 215 1321 (.node (.node .leaf 216 1327 .leaf) 217 1361 .leaf)) 218 1367 (.node (.node (.node .leaf 219 1373 .leaf) 220 1381 .leaf) 221 1399 (.node .leaf 222 1409 .leaf))))) 223 1423 (.node (.node (.node (.node (.node (.node .leaf 224 1427 .leaf) 225 1429 .leaf) 226 1433 (.node (.node .leaf 227 1439 .leaf) 228 1447 .leaf)) 229 1451 (.node (.node (.node .leaf 230 1453 .leaf) 231 1459 .leaf) 232 1471 (.node .leaf 233 1481 .leaf))) 234 1483 (.node (.node (.node (.node .leaf 235 1487 .leaf) 236 1489 .leaf) 237 1493 (.node (.node .leaf 238 1499 .leaf) 239 1511 .leaf)) 240 1523 (.node (.node (.node .leaf 241 1531 .leaf) 242 1543 .leaf) 243 1549 (.node .leaf 244 1553 .leaf)))) 245 1559 (.node (.node (.node (.node (.node .leaf 246 1567 .leaf) 247 1571 .leaf) 248 1579 (.node (.node .leaf 249 1583 .leaf) 250 1597 .leaf)) 251 1601 (.node (.node (.node .leaf 252 1607 .leaf) 253 1609 .leaf) 254 1613 (.node .leaf 255 1619 .leaf))) 256 1621 (.node (.node (.node (.node .leaf 257 1627 .leaf) 258 1637 .leaf) 259 1657 (.node (.node .leaf 260 1663 .leaf) 261 1667 .leaf)) 262 1669 (.node (.node (.node .leaf 263 1693 .leaf) 264 1697 .leaf) 265 1699 (.node .leaf 266 1709 .leaf)))))) 267 1721 (.node (.node (.node (.node (.node (.node (.node .leaf 268 1723 .leaf) 269 1733 .leaf) 270 1741 (.node (.node .leaf 271 1747 .leaf) 272 1753 .leaf)) 273 1759 (.node (.node (.node .leaf 274 1777 .leaf) 275 1783 .leaf) 276 1787 (.node (.node .leaf 277 1789 .leaf) 278 1801 .leaf))) 279 1811 (.node (.node (.node (.node .leaf 280 1823 .leaf) 281 1831 .leaf) 282 1847 (.node (.node .leaf 283 1861 .leaf) 284 1867 .leaf)) 285 1871 (.node (.node (.node .leaf 286 1873 .leaf) 287 1877 .leaf) 288 1879 (.node .leaf 289 1889 .leaf)))) 290 1901 (.node (.node (.node (.node (.node .leaf 291 1907 .leaf) 292 1913 .leaf) 293 1931 (.node (.node .leaf 294 1933 .leaf) 295 1949 .leaf)) 296 1951 (.node (.node (.node .leaf 297 1973 .leaf) 298 1979 .leaf) 299 1987 (.node .leaf 533 3851 .leaf))) 539 3907 (.node (.node (.node (.node .leaf 541 3917 .leaf) 544 3929 .leaf) 549 3989 (.node (.node .leaf 550 4001 .leaf) 552 4007 .leaf)) 554 4019 (.node (.node (.node .leaf 556 4027 .leaf) 557 4049 .leaf) 558 4051 (.node .leaf 559 4057 .leaf))))) 565 4111 (.node (.node (.node (.node (.node (.node .leaf 566 4127 .leaf) 570 4153 .leaf) 572 4159 (.node (.node .leaf 573 4177 .leaf) 574 4201 .leaf)) 575 4211 (.node (.node (.node .leaf 576 4217 .leaf) 579 4231 .leaf) 580 4241 (.node .leaf 581 4243 .leaf))) 582 4253 (.node (.node (.node (.node .leaf 586 4273 .leaf) 587 4283 .leaf) 591 4337 (.node (.node .leaf 592 4339 .leaf) 594 4357 .leaf)) 596 4373 (.node (.node (.node .leaf 1290 10589 .leaf) 1315 10831 .leaf) 1316 10837 (.node .leaf 1319 10859 .leaf)))) 1327 10937 (.node (.node (.node (.node (.node .leaf 1328 10939 .leaf) 1329 10949 .leaf) 1332 10979 (.node (.node .leaf 1381 11467 .leaf) 1384 11489 .leaf)) 1391 11551 (.node (.node (.node .leaf 1392 11579 .leaf) 1395 11597 .leaf) 2991 27361 (.node .leaf 2996 27427 .leaf))) 3008 27541 (.node (.node (.node (.node .leaf 3209 29573 .leaf) 3214 29629 .leaf) 3219 29671 (.node (.node .leaf 6865 69143 .leaf) 6880 69313 .leaf)) 6909 69691 (.node (.node (.node .leaf 7287 73847 .leaf) 7300 73999 .leaf) 7311 74131 (.node .leaf 7350 74527 .leaf))))))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma pTree_list_eq : treeToList pTree = targets0 ++ targets1 ++ targets2 ++ targets3 ++ targets4 ++ targets5 ++ targets6 ++ targets7 := by decide +kernel

private lemma allTargets_sound : ∀ pair ∈ treeToList pTree, Nat.nth Nat.Prime pair.1 = pair.2 := by
  have c0 : Nat.count Nat.Prime 0 = 0 := by decide
  have s0 := scanTargets_sound 9316 0 0 targets0 1152 (by omega) c0 block0Checked.down
  have c1 : Nat.count Nat.Prime 9316 = 1152 := by simpa using s0.1
  have s1 := scanTargets_sound 9316 9316 1152 targets1 2129 (by omega) c1 block1Checked.down
  have c2 : Nat.count Nat.Prime 18632 = 2129 := by simpa using s1.1
  have s2 := scanTargets_sound 9316 18632 2129 targets2 3050 (by omega) c2 block2Checked.down
  have c3 : Nat.count Nat.Prime 27948 = 3050 := by simpa using s2.1
  have s3 := scanTargets_sound 9316 27948 3050 targets3 3946 (by omega) c3 block3Checked.down
  have c4 : Nat.count Nat.Prime 37264 = 3946 := by simpa using s3.1
  have s4 := scanTargets_sound 9316 37264 3946 targets4 4813 (by omega) c4 block4Checked.down
  have c5 : Nat.count Nat.Prime 46580 = 4813 := by simpa using s4.1
  have s5 := scanTargets_sound 9316 46580 4813 targets5 5672 (by omega) c5 block5Checked.down
  have c6 : Nat.count Nat.Prime 55896 = 5672 := by simpa using s5.1
  have s6 := scanTargets_sound 9316 55896 5672 targets6 6516 (by omega) c6 block6Checked.down
  have c7 : Nat.count Nat.Prime 65212 = 6516 := by simpa using s6.1
  have s7 := scanTargets_sound 9316 65212 6516 targets7 7351 (by omega) c7 block7Checked.down
  have c8 : Nat.count Nat.Prime 74528 = 7351 := by simpa using s7.1
  intro pair hmem
  rw [pTree_list_eq] at hmem
  simp only [List.mem_append] at hmem
  rcases hmem with ((((((h0 | h1) | h2) | h3) | h4) | h5) | h6) | h7
  · exact s0.2 pair h0
  · exact s1.2 pair h1
  · exact s2.2 pair h2
  · exact s3.2 pair h3
  · exact s4.2 pair h4
  · exact s5.2 pair h5
  · exact s6.2 pair h6
  · exact s7.2 pair h7

private lemma lookupP_sound {q v : ℕ} (h : lookupP pTree q = some v) : Nat.nth Nat.Prime q = v :=
  allTargets_sound (q, v) (lookupP_mem pTree q v h)

private def witnesses : List (ℕ × ℕ) := [(1,1), (2,5), (3,5), (4,5), (5,2), (6,2), (7,38), (8,16), (9,40), (10,12), (11,13), (12,1), (13,11), (14,1), (15,11), (16,4), (17,35), (18,38), (19,35), (20,35), (21,38), (22,35), (23,35), (24,36), (25,31), (26,31), (27,33), (28,33), (29,36), (30,36), (31,25), (32,25), (33,2), (34,25), (35,4), (36,3), (37,4), (38,6), (39,6), (40,8), (41,222), (42,8), (43,95), (44,223), (45,99), (46,98), (47,95), (48,88), (49,222), (50,94), (51,93), (52,94), (53,95), (54,92), (55,226), (56,88), (57,83), (58,92), (59,225), (60,92), (61,93), (62,88), (63,223), (64,80), (65,91), (66,84), (67,75), (68,74), (69,71), (70,223), (71,69), (72,226), (73,71), (74,1), (75,67), (76,1), (77,67), (78,2), (79,226), (80,64), (81,5), (82,223), (83,57), (84,4), (85,5), (86,4), (87,5), (88,6), (89,57), (90,4), (91,65), (92,54), (93,9), (94,8), (95,11), (96,12), (97,11), (98,22), (99,15), (100,574), (101,1291), (102,221), (103,221), (104,221), (105,587), (106,6866), (107,221), (108,221), (109,221), (110,582), (111,6881), (112,580), (113,581), (114,238), (115,581), (116,221), (117,575), (118,576), (119,1320), (120,1317), (121,238), (122,1316), (123,1329), (124,1330), (125,1330), (126,221), (127,218), (128,2992), (129,575), (130,1329), (131,577), (132,1328), (133,1328), (134,1333), (135,2997), (136,6910), (137,3009), (138,206), (139,207), (140,210), (141,208), (142,210), (143,208), (144,207), (145,206), (146,207), (147,205), (148,210), (149,208), (150,207), (151,205), (152,210), (153,208), (154,207), (155,199), (156,198), (157,199), (158,197), (159,194), (160,197), (161,197), (162,197), (163,190), (164,193), (165,193), (166,193), (167,190), (168,190), (169,581), (170,191), (171,191), (172,190), (173,191), (174,190), (175,190), (176,191), (177,190), (178,191), (179,190), (180,190), (181,182), (182,181), (183,593), (184,191), (185,191), (186,191), (187,595), (188,592), (189,597), (190,163), (191,170), (192,163), (193,3), (194,4), (195,4), (196,4), (197,5), (198,7), (199,6), (200,6), (201,6), (202,5), (203,5), (204,7), (205,8), (206,14), (207,13), (208,11), (209,11), (210,9), (211,9), (212,8), (213,7), (214,6), (215,8), (216,7), (217,7), (218,21), (219,21), (220,21), (221,23), (222,30), (223,42), (224,60), (225,46), (226,45), (227,42), (228,42), (229,45), (230,42), (231,30), (232,30), (233,45), (234,46), (235,45), (236,42), (237,30), (238,29), (239,29), (240,42), (241,46), (242,60), (243,567), (244,574), (245,61), (246,61), (247,1385), (248,61), (249,587), (250,61), (251,1382), (252,1392), (253,587), (254,582), (255,61), (256,61), (257,60), (258,60), (259,61), (260,3210), (261,587), (262,588), (263,583), (264,3210), (265,567), (266,1396), (267,3215), (268,3220), (269,1396), (270,7288), (271,571), (272,1396), (273,567), (274,574), (275,573), (276,566), (277,1396), (278,1393), (279,7301), (280,566), (281,551), (282,558), (283,555), (284,540), (285,557), (286,7301), (287,553), (288,550), (289,551), (290,7312), (291,553), (292,560), (293,559), (294,540), (295,7351), (296,542), (297,557), (298,534), (299,545), (300,534)]

private def checkWitnesses : ℕ → List (ℕ × ℕ) → Bool
  | k, [] => decide (300 < k)
  | k, (n, m) :: tl =>
    match lookupP pTree (n - 1), lookupP pTree (m - 1) with
    | some pn, some pm =>
      decide (n = k ∧ 0 < m ∧ (pm + pn) % (m + n) = 0) && checkWitnesses (k + 1) tl
    | _, _ => false

private lemma checkWitnesses_sound :
    ∀ k ws, checkWitnesses k ws = true →
      ∀ n, k ≤ n → n ≤ 300 →
        ({ m : ℕ | 0 < m ∧ (m + n) ∣ (Nat.nth Nat.Prime (m - 1) + Nat.nth Nat.Prime (n - 1)) }).Nonempty
  | k, [], h, n, hkn, hn300 => by
    simp only [checkWitnesses, decide_eq_true_eq] at h
    omega
  | k, (wn, wm) :: tl, h, n, hkn, hn300 => by
    unfold checkWitnesses at h
    cases hln : lookupP pTree (wn - 1) with
    | none => simp [hln] at h
    | some pn =>
      cases hlm : lookupP pTree (wm - 1) with
      | none => simp [hln, hlm] at h
      | some pm =>
        simp only [hln, hlm, Bool.and_eq_true, decide_eq_true_eq] at h
        rcases h with ⟨⟨rfl, hwm, hmod⟩, htl⟩
        by_cases hnk : n = wn
        · subst hnk
          refine ⟨wm, hwm, ?_⟩
          rw [lookupP_sound hlm, lookupP_sound hln]
          exact Nat.dvd_of_mod_eq_zero hmod
        · exact checkWitnesses_sound (wn + 1) tl htl n (by omega) hn300

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private def witnessesChecked : PLift (checkWitnesses 1 witnesses = true) := ⟨by decide +kernel⟩

theorem prove_h1 : OMA.R_OeisA247824_conjecture_1_R1_H1_R1.H1 := by
  intro n hn1 hn300
  exact checkWitnesses_sound 1 witnesses witnessesChecked.down n hn1 hn300

end OMA.ProofOeisA247824R1H1R1H1

theorem OMA.solution : OMA.R_OeisA247824_conjecture_1_R1_H1_R1.H1 :=
  OMA.ProofOeisA247824R1H1R1H1.prove_h1
