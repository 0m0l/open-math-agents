import OMAReductions.R_oeis_a337649_R1

-- Step oeis-a337649.R1.H2: hypothesis H2 of reduction oeis-a337649.R1
-- Credit: @Lemonum1
-- H2 := (({2, 5, 11, 13, 17, 23, 29, 31, 37, 41, 43, 47, 53, 61, 67, 71, 79, 97, 101, 103, 107, 109, 113, 139, 167, 173, 179, 181, 191, 197, 199, 211, 233, 367} : Finset ℕ) : Set ℕ) ⊆ {p : ℕ | p.Prime ∧ FirstIsThreeP p}

namespace OMA.P_oeis_a337649_R1_H2

open OMA.S_oeis_a337649

/-- The prime-factor clause in a form the kernel can evaluate. -/
theorem sub_iff {m x : ℕ} (hm : m ≠ 0) (hx : x ≠ 0) :
    m.primeFactors ⊆ x.primeFactors ↔ m ∣ x ^ m := by
  constructor
  · intro h
    rw [← Nat.factorization_le_iff_dvd hm (pow_ne_zero _ hx), Nat.factorization_pow]
    intro p
    simp only [Finsupp.smul_apply, smul_eq_mul]
    by_cases hp : p ∈ m.primeFactors
    · have hpx := h hp
      rw [← Nat.support_factorization] at hpx
      have h1 : 0 < x.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hpx)
      calc m.factorization p ≤ m := (Nat.factorization_lt p hm).le
        _ ≤ m * x.factorization p := Nat.le_mul_of_pos_right m h1
    · rw [← Nat.support_factorization] at hp
      rw [Finsupp.notMem_support_iff.mp hp]
      exact Nat.zero_le _
  · intro h p hp
    have hp' := Nat.mem_primeFactors.mp hp
    exact Nat.mem_primeFactors.mpr ⟨hp'.1, hp'.1.dvd_of_dvd_pow (hp'.2.1.trans h), hx⟩

/-- The greedy term is the least valid candidate. -/
theorem next_eq {L : List ℕ} {v : ℕ}
    (hv : 0 < v ∧ v ∉ L ∧ 1 < Nat.gcd v (L.getLastD 0) ∧ Nat.Coprime v (L.getD (L.length - 2) 0) ∧
      ¬ v.primeFactors ⊆ (L.getLastD 0).primeFactors)
    (hmin : ∀ m < v, ¬ (0 < m ∧ m ∉ L ∧ 1 < Nat.gcd m (L.getLastD 0) ∧
      Nat.Coprime m (L.getD (L.length - 2) 0) ∧ ¬ m.primeFactors ⊆ (L.getLastD 0).primeFactors)) :
    next L = v := by
  unfold next
  apply le_antisymm (Nat.sInf_le hv)
  apply le_csInf ⟨v, hv⟩
  intro m hm
  by_contra h
  exact hmin m (by omega) hm

/-- A candidate test: positive, unused (bit of `B`), shares a factor with `x`, coprime to `y`,
and has a prime factor that `x` lacks. -/
def good (B x y m : ℕ) : Bool :=
  (decide (0 < m) && !(B.testBit m)) && ((decide (1 < Nat.gcd m x) && decide (Nat.gcd m y = 1)) &&
    !(decide (x ^ m % m = 0)))

theorem good_iff {B x y m : ℕ} {L : List ℕ} (hB : ∀ m, B.testBit m = true ↔ m ∈ L) (hx0 : x ≠ 0) :
    good B x y m = true ↔
      (0 < m ∧ m ∉ L ∧ 1 < Nat.gcd m x ∧ Nat.Coprime m y ∧ ¬ m.primeFactors ⊆ x.primeFactors) := by
  unfold good
  by_cases hm : m = 0
  · subst hm
    simp
  · rw [sub_iff hm hx0, Nat.dvd_iff_mod_eq_zero, ← hB m]
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not,
      Nat.coprime_iff_gcd_eq_one, Bool.not_eq_true]
    tauto

/-- Every `m < v` fails the candidate test. -/
def allBad (B x y : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 => !(good B x y n) && allBad B x y n

theorem allBad_spec {B x y : ℕ} : ∀ {v : ℕ}, allBad B x y v = true → ∀ m < v, good B x y m = false
  | 0, _, m, hm => absurd hm (Nat.not_lt_zero _)
  | v + 1, h, m, hm => by
    simp only [allBad, Bool.and_eq_true, Bool.not_eq_true'] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | heq
    · exact allBad_spec h.2 m hlt
    · rw [heq]
      exact h.1

/-- Each listed term is the greedy choice after the terms before it. -/
def chk : ℕ → ℕ → ℕ → List ℕ → Bool
  | _, _, _, [] => true
  | B, x, y, v :: rest => (good B x y v && allBad B x y v) && chk (B ||| 2 ^ v) v x rest

theorem bit_insert {B v : ℕ} {L : List ℕ} (hB : ∀ m, B.testBit m = true ↔ m ∈ L) :
    ∀ m, (B ||| 2 ^ v).testBit m = true ↔ m ∈ L ++ [v] := by
  intro m
  rw [Nat.testBit_or, Bool.or_eq_true, hB m, Nat.testBit_two_pow]
  simp [eq_comm]

theorem chk_sound : ∀ (rest : List ℕ) (k : ℕ) (init : List ℕ) (x y B : ℕ),
    pre k = init ++ [y, x] → (∀ m, B.testBit m = true ↔ m ∈ init ++ [y, x]) → x ≠ 0 →
    chk B x y rest = true → ∀ j ≤ rest.length, pre (k + j) = init ++ [y, x] ++ rest.take j
  | [], k, init, x, y, B, hp, _, _, _, j, hj => by
    simp only [List.length_nil, Nat.le_zero] at hj
    subst hj
    simpa using hp
  | v :: rest, k, init, x, y, B, hp, hB, hx, hc, j, hj => by
    simp only [chk, Bool.and_eq_true] at hc
    obtain ⟨⟨hg, ha⟩, hc⟩ := hc
    have hlast : (init ++ [y, x]).getLastD 0 = x := by simp
    have hsec : (init ++ [y, x]).getD ((init ++ [y, x]).length - 2) 0 = y := by simp
    have hnext : next (pre k) = v := by
      rw [hp]
      apply next_eq
      · rw [hlast, hsec]
        exact (good_iff hB hx).mp hg
      · intro m hm
        rw [hlast, hsec, ← good_iff hB hx]
        simp [allBad_spec ha m hm]
    have hv : v ≠ 0 := by
      have := ((good_iff hB hx).mp hg).1
      omega
    have hp' : pre (k + 1) = (init ++ [y]) ++ [x, v] := by
      show pre k ++ [next (pre k)] = _
      rw [hnext, hp]
      simp
    have hB' : ∀ m, (B ||| 2 ^ v).testBit m = true ↔ m ∈ (init ++ [y]) ++ [x, v] := by
      intro m
      rw [bit_insert hB m]
      simp
    rcases j with _ | j
    · simpa using hp
    · have := chk_sound rest (k + 1) (init ++ [y]) v x (B ||| 2 ^ v) hp' hB' hv hc j
        (by simp only [List.length_cons] at hj; omega)
      rw [show k + (j + 1) = k + 1 + j by omega, this]
      simp

/-- A336957(3), ..., A336957(760). -/
def restL : List ℕ :=
  [6, 15, 35, 14, 12, 33, 55, 10, 18, 21, 77, 22, 20, 45, 39, 26, 28, 63, 51, 34, 38, 57, 69, 46, 40,
  65, 91, 42, 30, 85, 119, 56, 24, 75, 95, 76, 36, 87, 145, 50, 44, 99, 93, 62, 52, 117, 105, 70, 58,
  261, 111, 74, 68, 153, 123, 82, 80, 115, 161, 84, 60, 155, 217, 98, 48, 129, 215, 100, 54, 141,
  235, 110, 66, 147, 133, 152, 72, 135, 175, 112, 78, 143, 187, 102, 86, 301, 189, 90, 88, 209, 171,
  96, 92, 253, 165, 108, 94, 329, 203, 116, 104, 195, 159, 106, 118, 177, 183, 122, 124, 279, 201,
  134, 130, 185, 259, 126, 114, 247, 221, 136, 120, 205, 287, 154, 132, 207, 299, 182, 140, 225, 213,
  142, 146, 219, 231, 176, 148, 333, 237, 158, 160, 245, 273, 138, 164, 451, 275, 150, 156, 377, 319,
  198, 166, 415, 255, 144, 172, 473, 297, 162, 170, 265, 371, 168, 174, 493, 323, 190, 178, 267, 249,
  332, 184, 345, 285, 266, 188, 423, 291, 194, 196, 315, 295, 236, 186, 303, 505, 200, 192, 309, 515,
  220, 202, 707, 357, 180, 206, 721, 385, 230, 204, 321, 535, 250, 208, 351, 327, 218, 212, 477, 339,
  226, 214, 749, 399, 216, 232, 551, 437, 276, 210, 305, 671, 242, 222, 369, 533, 260, 224, 413, 531,
  228, 238, 391, 575, 240, 234, 403, 341, 264, 244, 427, 441, 246, 248, 527, 425, 270, 252, 469, 335,
  290, 254, 381, 363, 286, 262, 393, 375, 280, 268, 603, 387, 344, 272, 459, 405, 310, 274, 411, 417,
  278, 284, 355, 325, 312, 258, 731, 595, 294, 282, 517, 407, 296, 288, 429, 455, 320, 292, 511, 483,
  300, 298, 1043, 497, 426, 302, 755, 365, 438, 304, 475, 395, 316, 306, 435, 445, 356, 308, 495,
  447, 596, 314, 471, 453, 604, 322, 525, 465, 496, 326, 489, 501, 334, 328, 615, 485, 388, 318, 507,
  481, 370, 324, 513, 589, 434, 330, 519, 1211, 350, 338, 559, 645, 336, 346, 865, 545, 436, 342,
  537, 895, 340, 348, 543, 905, 380, 352, 539, 553, 474, 354, 649, 583, 424, 358, 1253, 567, 360,
  362, 1267, 581, 498, 366, 793, 611, 376, 368, 621, 549, 488, 364, 585, 555, 518, 374, 561, 573,
  382, 386, 579, 591, 394, 392, 609, 597, 398, 400, 565, 791, 378, 372, 713, 667, 406, 384, 627, 605,
  410, 402, 633, 1055, 430, 396, 639, 923, 416, 404, 909, 651, 448, 412, 927, 657, 584, 418, 665,
  623, 534, 390, 635, 889, 462, 408, 629, 703, 456, 414, 805, 637, 442, 422, 1477, 679, 582, 428,
  1177, 693, 420, 446, 2453, 715, 450, 444, 851, 943, 492, 440, 655, 917, 476, 432, 669, 1115, 460,
  452, 1017, 663, 494, 454, 681, 675, 470, 458, 687, 699, 466, 464, 725, 685, 548, 468, 689, 901,
  510, 472, 767, 741, 480, 478, 1673, 735, 486, 482, 1205, 695, 556, 484, 737, 871, 520, 490, 763,
  981, 516, 500, 745, 1341, 504, 502, 1255, 705, 522, 506, 781, 1065, 530, 508, 1143, 711, 632, 514,
  771, 717, 956, 524, 1179, 723, 964, 526, 789, 747, 664, 532, 777, 753, 1004, 536, 1005, 759, 572,
  538, 807, 765, 544, 542, 813, 783, 580, 550, 803, 949, 546, 528, 869, 1027, 598, 540, 775, 899,
  638, 552, 795, 785, 628, 554, 831, 801, 712, 560, 815, 1467, 558, 562, 1405, 825, 564, 566, 1415,
  835, 668, 568, 1207, 697, 574, 570, 817, 989, 644, 576, 837, 1085, 590, 578, 799, 893, 608, 586,
  879, 819, 602, 592, 925, 845, 624, 588, 833, 935, 594, 606, 1313, 1001, 616, 600, 843, 1967, 658,
  610, 855, 779, 656, 612, 849, 1981, 686, 614, 921, 861, 700, 620, 1023, 847, 728, 618, 867, 1003,
  826, 622, 933, 873, 776, 626, 939, 885, 640, 634, 951, 891, 682, 646, 931, 875, 650, 636, 903, 959,
  1096, 642, 897, 1079, 830, 630, 957, 913, 1162, 648, 915, 955, 764, 652, 1141, 945, 654, 662, 1655,
  965, 772, 666, 963, 1391, 676, 660, 969, 1007, 742, 670, 975, 987, 752, 674, 1011, 993, 1324, 680,
  985, 1379, 672, 678, 1243, 979, 890, 684, 999, 1073, 754, 688, 1075, 995, 796, 692, 1557, 1029,
  770, 694, 1041, 1035, 710, 698, 1047, 1053, 806, 704, 1045, 1015, 696, 702, 1105, 1025, 738, 706,
  1765, 1095, 708, 716, 1969, 1067, 970, 690, 1059, 2471, 784, 718, 1077, 1071, 748, 722, 1083, 1089,
  814, 724, 1629, 1101, 734, 730, 1125, 1107, 902, 736, 1081]

/-- The first 760 terms of A336957. -/
def seqL : List ℕ := 1 :: 2 :: restL

set_option maxHeartbeats 100000000 in
theorem chk_ok : chk 6 2 1 restL = true := by decide +kernel

theorem bits0 : ∀ m, (6 : ℕ).testBit m = true ↔ m ∈ ([] : List ℕ) ++ [1, 2] := by
  intro m
  rcases Nat.lt_or_ge m 3 with h | h
  · interval_cases m <;> decide
  · have h6 : (6 : ℕ) < 2 ^ m :=
      lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)
    rw [Nat.testBit_eq_false_of_lt h6]
    simp only [List.nil_append, List.mem_cons, List.mem_nil_iff, or_false, Bool.false_eq_true,
      false_iff]
    omega

theorem pre_eq (j : ℕ) (hj : j ≤ restL.length) : pre j = seqL.take (j + 2) := by
  have := chk_sound restL 0 [] 2 1 6 rfl bits0 (by decide) chk_ok j hj
  rw [Nat.zero_add] at this
  rw [this]
  simp [seqL]

theorem a_eq (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ restL.length) : a i = seqL.getD (i - 1) 0 := by
  unfold a
  rw [if_neg (by omega), pre_eq i hi']
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take]
  rw [if_pos (by omega)]

/-- For each listed prime `p`, the index of `3 * p`. -/
def pairs : List (ℕ × ℕ) :=
  [(2, 3), (5, 4), (11, 8), (13, 17), (17, 21), (23, 25), (29, 40), (31, 45), (37, 53), (41, 57),
  (43, 68), (47, 72), (53, 105), (61, 109), (67, 113), (71, 133), (79, 141), (97, 181), (101, 188),
  (103, 192), (107, 204), (109, 209), (113, 213), (139, 273), (167, 325), (173, 340), (179, 352),
  (181, 356), (191, 389), (197, 393), (199, 397), (211, 412), (233, 477), (367, 753)]

def fstOK (p i : ℕ) : Bool :=
  (decide (3 ≤ i) && decide (i ≤ 758)) && (decide (seqL.getD (i - 1) 0 = 3 * p) &&
    (List.range i).all (fun j => decide (j < 3) || !(decide (seqL.getD (j - 1) 0 % p = 0))))

theorem pairs_ok : pairs.all (fun q => fstOK q.1 q.2) = true := by decide +kernel

theorem restL_length : restL.length = 758 := by decide +kernel

theorem first_of_fstOK {p i : ℕ} (h : fstOK p i = true) : FirstIsThreeP p := by
  simp only [fstOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
  obtain ⟨⟨h3, hK⟩, hv, hall⟩ := h
  refine ⟨i, h3, ?_, ?_⟩
  · rw [a_eq i (by omega) (by rw [restL_length]; omega)]
    exact hv
  · intro j hj hji
    rw [a_eq j (by omega) (by rw [restL_length]; omega)]
    rcases hall j hji with h | h
    · omega
    · exact fun hd => h (Nat.mod_eq_zero_of_dvd hd)

theorem first_all : ∀ q ∈ pairs, FirstIsThreeP q.1 := by
  intro q hq
  exact first_of_fstOK (List.all_eq_true.mp pairs_ok q hq)

theorem first_map : ∀ p ∈ pairs.map Prod.fst, FirstIsThreeP p := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact first_all q hq

end OMA.P_oeis_a337649_R1_H2

open OMA.S_oeis_a337649 OMA.P_oeis_a337649_R1_H2 in
theorem OMA.solution : OMA.R_oeis_a337649_R1.H2 := by
  intro p hp
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hp
  have hm : p ∈ pairs.map Prod.fst := by
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  refine ⟨?_, first_map p hm⟩
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
