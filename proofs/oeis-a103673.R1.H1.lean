import OMAReductions.R_oeis_a103673_R1

namespace OMA.P_oeis_a103673_R1_H1

open OMA.S_oeis_a103673

private lemma digits_two_suffix : ∀ k r q : ℕ, r < 2 ^ k → 0 < q →
    ∃ pre : List ℕ, Nat.digits 2 (r + 2 ^ k * q) = pre ++ Nat.digits 2 q
  | 0, r, q, hr, _ => by
    have hr0 : r = 0 := by simp at hr; omega
    subst hr0; exact ⟨[], by simp⟩
  | k + 1, r, q, hr, hq => by
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
    have heq : r + 2 ^ (k + 1) * q = r % 2 + 2 * (r / 2 + 2 ^ k * q) := by rw [hpow, mul_assoc]; omega
    have hne : r / 2 + 2 ^ k * q ≠ 0 := by
      have : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by omega)
      have : 1 ≤ 2 ^ k * q := Nat.mul_pos (by omega) hq
      omega
    rw [heq, Nat.digits_add 2 (by omega) (r % 2) (r / 2 + 2 ^ k * q) (by omega) (Or.inr hne)]
    obtain ⟨pre, hpre⟩ := digits_two_suffix k (r / 2) q (by omega) hq
    exact ⟨(r % 2) :: pre, by simp [hpre]⟩

private lemma digits_two_120_prefix (q : ℕ) :
    ∃ suf : List ℕ, Nat.digits 2 (120 + 128 * q) = Nat.digits 2 120 ++ suf := by
  by_cases hq : q = 0
  · subst hq; exact ⟨[], by simp⟩
  · have h120 : Nat.digits 2 120 = [0, 0, 0, 1, 1, 1, 1] := by decide
    rw [h120]
    refine ⟨Nat.digits 2 q, ?_⟩
    have h1 : 120 + 128 * q = 0 + 2 * (60 + 64 * q) := by omega
    have h2 : 60 + 64 * q = 0 + 2 * (30 + 32 * q) := by omega
    have h3 : 30 + 32 * q = 0 + 2 * (15 + 16 * q) := by omega
    have h4 : 15 + 16 * q = 1 + 2 * (7 + 8 * q) := by omega
    have h5 : 7 + 8 * q = 1 + 2 * (3 + 4 * q) := by omega
    have h6 : 3 + 4 * q = 1 + 2 * (1 + 2 * q) := by omega
    have h7 : 1 + 2 * q = 1 + 2 * q := rfl
    rw [h1, Nat.digits_add 2 (by omega) 0 _ (by omega) (Or.inr (by omega))]
    rw [h2, Nat.digits_add 2 (by omega) 0 _ (by omega) (Or.inr (by omega))]
    rw [h3, Nat.digits_add 2 (by omega) 0 _ (by omega) (Or.inr (by omega))]
    rw [h4, Nat.digits_add 2 (by omega) 1 _ (by omega) (Or.inr (by omega))]
    rw [h5, Nat.digits_add 2 (by omega) 1 _ (by omega) (Or.inr (by omega))]
    rw [h6, Nat.digits_add 2 (by omega) 1 _ (by omega) (Or.inr (by omega))]
    rw [Nat.digits_add 2 (by omega) 1 q (by omega) (Or.inr hq)]
    rfl

private lemma infix_120_of_shift {m k : ℕ} (h : (m >>> k) % 128 = 120) :
    (Nat.digits 2 120) <:+: Nat.digits 2 m := by
  rw [Nat.shiftRight_eq_div_pow] at h
  have hqpos : 0 < m / 2 ^ k := by have := Nat.mod_add_div (m / 2 ^ k) 128; omega
  have hm : m = m % 2 ^ k + 2 ^ k * (m / 2 ^ k) := (Nat.mod_add_div m (2 ^ k)).symm
  obtain ⟨pre, hpre⟩ := digits_two_suffix k (m % 2 ^ k) (m / 2 ^ k) (Nat.mod_lt m (by positivity)) hqpos
  have hdiv : m / 2 ^ k = 120 + 128 * ((m / 2 ^ k) / 128) := by omega
  obtain ⟨suf, hsuf⟩ := digits_two_120_prefix ((m / 2 ^ k) / 128)
  refine ⟨pre, suf, ?_⟩
  rw [hm, hpre, hdiv, hsuf]
  simp [List.append_assoc]

private def checkStep (n f : ℕ) : List ℕ → Bool
  | [] => true
  | k :: ks => decide ((f >>> k) % 128 = 120) && checkStep (n + 1) ((n + 1) * f) ks

private lemma checkStep_sound : ∀ (W : List ℕ) (lo n : ℕ),
    lo ≤ n → n < lo + W.length → checkStep lo (Nat.factorial lo) W = true →
    a n = 1
  | [], _, _, h1, h2, _ => by simp at h2; omega
  | k :: ks, lo, n, h1, h2, hchk => by
    unfold checkStep at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    by_cases heq : n = lo
    · subst heq
      unfold a
      rw [if_pos (infix_120_of_shift hchk.1)]
    · have hfact : (lo + 1) * Nat.factorial lo = Nat.factorial (lo + 1) := rfl
      rw [hfact] at hchk
      exact checkStep_sound ks (lo + 1) n (by omega) (by simp at h2; omega) hchk.2

private def w66 : List ℕ := [130, 80, 86, 88, 64, 162, 128, 232, 85, 68, 90, 113, 71, 177, 189, 371, 322, 339, 107, 78, 131, 92, 198, 169, 177, 145, 238, 241, 210, 208, 133, 197, 101, 152, 277, 120, 150, 124, 125, 236, 306, 99, 132, 310, 148, 152, 106, 106, 407, 113]
set_option maxRecDepth 8000 in
private lemma chk66 : checkStep 66 (Nat.factorial 66) w66 = true := by rfl
private def w116 : List ℕ := [313, 364, 162, 135, 113, 134, 157, 249, 147, 173, 230, 381, 388, 132, 161, 301, 244, 251, 128, 196, 291, 139, 204, 265, 266, 392, 491, 274, 143, 337, 161, 439, 190, 305, 163, 379, 160, 607, 190, 307, 500, 473, 150, 365, 259, 435, 238, 156, 342, 419]
set_option maxRecDepth 8000 in
private lemma chk116 : checkStep 116 (Nat.factorial 116) w116 = true := by rfl
private def w166 : List ℕ := [294, 159, 195, 346, 163, 221, 184, 182, 309, 216, 308, 195, 447, 423, 173, 289, 232, 174, 191, 213, 203, 178, 208, 189, 274, 215, 454, 349, 241, 372, 388, 441, 296, 662, 598, 509, 492, 281, 228, 794, 343, 408, 214, 301, 225, 283, 279, 345, 210, 709]
set_option maxRecDepth 8000 in
private lemma chk166 : checkStep 166 (Nat.factorial 166) w166 = true := by rfl
private def w216 : List ℕ := [259, 541, 476, 335, 476, 259, 221, 332, 218, 218, 219, 392, 463, 366, 239, 949, 459, 231, 309, 277, 320, 354, 229, 315, 233, 233, 370, 255, 324, 254, 300, 278, 240, 471, 487, 531, 362, 322, 546, 314, 322, 259, 268, 290, 468, 463, 256, 419, 398, 318]
set_option maxRecDepth 8000 in
private lemma chk216 : checkStep 216 (Nat.factorial 216) w216 = true := by rfl
private def w266 : List ℕ := [316, 400, 289, 404, 302, 340, 386, 972, 382, 304, 270, 626, 300, 271, 350, 304, 572, 405, 288, 333, 312, 316, 380, 343, 290, 363, 316, 293, 402, 329, 290, 298, 299, 363, 328, 293, 374, 465, 506, 312, 375, 309, 424, 341, 348, 434, 314, 342, 325, 478]
set_option maxRecDepth 8000 in
private lemma chk266 : checkStep 266 (Nat.factorial 266) w266 = true := by rfl
private def w316 : List ℕ := [470, 330, 309, 501, 404, 499, 713, 316, 318, 415, 370, 551, 322, 513, 630, 554, 452, 464, 443, 326, 482, 357, 362, 442, 569, 623, 535, 366, 337, 362, 410, 426, 340, 443, 726, 380, 417, 735, 446, 358, 382, 573, 687, 356, 414, 353, 518, 393, 627, 534]
set_option maxRecDepth 8000 in
private lemma chk316 : checkStep 316 (Nat.factorial 316) w316 = true := by rfl
private def w366 : List ℕ := [531, 357, 956, 402, 496, 372, 657, 558, 522, 396, 494, 372, 486, 369, 377, 380, 379, 507, 407, 411, 700, 641, 481, 444, 419, 429, 463, 519, 413, 433, 476, 521, 427, 413, 420, 437, 760, 534, 456, 397, 632, 403, 528, 643, 473, 402, 613, 649, 418, 874]
set_option maxRecDepth 8000 in
private lemma chk366 : checkStep 366 (Nat.factorial 366) w366 = true := by rfl
private def w416 : List ℕ := [524, 414, 459, 438, 663, 518, 612, 553, 417, 476, 423, 446, 512, 420, 443, 431, 730, 438, 542, 426, 653, 428, 531, 443, 684, 474, 848, 438, 1195, 542, 453, 492, 442, 442, 443, 632, 575, 514, 454, 553, 860, 456, 507, 747, 667, 491, 592, 811, 494, 786]
set_option maxRecDepth 8000 in
private lemma chk416 : checkStep 416 (Nat.factorial 416) w416 = true := by rfl
private def w466 : List ℕ := [468, 663, 460, 604, 514, 461, 477, 472, 473, 800, 535, 490, 468, 472, 473, 473, 474, 676, 663, 529, 894, 577, 622, 497, 525, 617, 654, 516, 484, 920, 488, 488, 544, 675, 713, 942, 637, 553, 495, 537, 558, 1288, 574, 850, 665, 537, 546, 519, 534, 542]
set_option maxRecDepth 8000 in
private lemma chk466 : checkStep 466 (Nat.factorial 466) w466 = true := by rfl
private def w516 : List ℕ := [537, 947, 512, 643, 713, 529, 538, 752, 531, 522, 548, 640, 557, 644, 588, 566, 526, 716, 582, 527, 941, 613, 728, 564, 594, 675, 564, 558, 567, 577, 588, 803, 557, 542, 670, 696, 643, 546, 686, 984, 556, 683, 792, 550, 643, 629, 762, 555, 680, 557]
set_option maxRecDepth 8000 in
private lemma chk516 : checkStep 516 (Nat.factorial 516) w516 = true := by rfl
private def w566 : List ℕ := [595, 665, 567, 594, 640, 1040, 689, 754, 620, 607, 593, 621, 659, 785, 587, 574, 665, 835, 715, 668, 729, 763, 644, 643, 611, 1057, 586, 586, 855, 606, 611, 646, 590, 640, 673, 604, 594, 620, 648, 671, 687, 635, 649, 660, 648, 603, 739, 711, 728, 606]
set_option maxRecDepth 8000 in
private lemma chk566 : checkStep 566 (Nat.factorial 566) w566 = true := by rfl
private def w616 : List ℕ := [782, 778, 756, 693, 612, 694, 667, 778, 896, 634, 848, 618, 754, 620, 874, 658, 655, 703, 835, 677, 725, 633, 628, 893, 737, 666, 839, 636, 638, 660, 647, 807, 822, 642, 911, 883, 786, 645, 669, 772, 650, 650, 835, 661, 680, 794, 654, 694, 706, 830]
set_option maxRecDepth 8000 in
private lemma chk616 : checkStep 616 (Nat.factorial 616) w616 = true := by rfl
private def w666 : List ℕ := [684, 707, 670, 660, 805, 661, 791, 1037, 849, 736, 689, 1147, 762, 747, 968, 790, 779, 735, 707, 1119, 689, 797, 681, 681, 748, 749, 823, 815, 723, 1007, 719, 688, 960, 698, 691, 713, 887, 706, 850, 733, 993, 704, 1218, 701, 880, 806, 1202, 747, 898, 737]
set_option maxRecDepth 8000 in
private lemma chk666 : checkStep 666 (Nat.factorial 666) w666 = true := by rfl
private def w716 : List ℕ := [775, 754, 830, 806, 790, 935, 714, 744, 866, 775, 744, 784, 798, 975, 779, 751, 824, 723, 934, 724, 739, 739, 783, 747, 819, 732, 758, 887, 736, 806, 742, 906, 795, 739, 786, 785, 855, 882, 1034, 922, 779, 838, 865, 801, 926, 820, 852, 752, 842, 855]
set_option maxRecDepth 8000 in
private lemma chk716 : checkStep 716 (Nat.factorial 716) w716 = true := by rfl
private def w766 : List ℕ := [814, 943, 938, 809, 893, 806, 886, 860, 797, 983, 1153, 781, 897, 898, 1103, 1196, 785, 802, 805, 961, 894, 779, 934, 814, 1197, 1206, 789, 931, 816, 858, 823, 1070, 828, 963, 824, 840, 1067, 795, 1046, 846, 827, 798, 1076, 902, 802, 1200, 862, 811, 1223, 816]
set_option maxRecDepth 8000 in
private lemma chk766 : checkStep 766 (Nat.factorial 766) w766 = true := by rfl
private def w816 : List ℕ := [927, 839, 822, 1005, 904, 828, 971, 834, 821, 852, 1148, 989, 1223, 947, 970, 1122, 996, 892, 933, 1045, 838, 829, 860, 1034, 1007, 842, 902, 1361, 957, 851, 1448, 995, 841, 841, 983, 914, 991, 1062, 845, 1287, 876, 944, 849, 915, 1578, 905, 1059, 907, 960, 985]
set_option maxRecDepth 8000 in
private lemma chk816 : checkStep 816 (Nat.factorial 816) w816 = true := by rfl
private def w866 : List ℕ := [1054, 1189, 860, 953, 1269, 867, 923, 1124, 865, 871, 1095, 1056, 951, 896, 898, 915, 1056, 1023, 1172, 1007, 909, 888, 979, 1080, 924, 1032, 939, 933, 1196, 910, 890, 890, 891, 940, 1295, 909, 1542, 941, 918, 924, 1260, 1039, 966, 991, 1012, 1219, 1048, 1071, 1001, 906]
set_option maxRecDepth 8000 in
private lemma chk866 : checkStep 866 (Nat.factorial 866) w866 = true := by rfl
private def w916 : List ℕ := [1149, 991, 1059, 1011, 997, 1124, 933, 948, 1028, 978, 1095, 943, 993, 1090, 1162, 979, 1318, 924, 1044, 1172, 935, 928, 1007, 1078, 1069, 1321, 980, 932, 1374, 1170, 1023, 1039, 1053, 1112, 1015, 1089, 984, 992, 1324, 1049, 1086, 966, 947, 968, 953, 953, 954, 994, 1131, 1053]
set_option maxRecDepth 8000 in
private lemma chk916 : checkStep 916 (Nat.factorial 916) w916 = true := by rfl
private def w966 : List ℕ := [979, 965, 1322, 1057, 1057, 1002, 1056, 1280, 1026, 1244, 1037, 1138, 1037, 1138, 971, 1081, 1061, 972, 981, 1083, 1034, 1085, 995, 982, 979, 1249, 984, 984, 985, 1055, 1001, 1119, 1430, 1003, 1058]
set_option maxRecDepth 8000 in
private lemma chk966 : checkStep 966 (Nat.factorial 966) w966 = true := by rfl

private lemma solve_step {lo n : ℕ} {W : List ℕ}
    (h1 : lo ≤ n) (h2 : n < lo + W.length) (hchk : checkStep lo (Nat.factorial lo) W = true) :
    a n = 1 :=
  checkStep_sound W lo n h1 h2 hchk

end OMA.P_oeis_a103673_R1_H1

theorem OMA.solution : OMA.R_oeis_a103673_R1.H1 := by
  intro n h65 hle
  by_cases h_516 : n < 516
  ·
    by_cases h_266 : n < 266
    ·
      by_cases h_166 : n < 166
      ·
        by_cases h_116 : n < 116
        ·
          exact OMA.P_oeis_a103673_R1_H1.solve_step (by omega) (by have : OMA.P_oeis_a103673_R1_H1.w66.length = 50 := rfl; omega) OMA.P_oeis_a103673_R1_H1.chk66
        ·
          exact OMA.P_oeis_a103673_R1_H1.solve_step (by omega) (by have : OMA.P_oeis_a103673_R1_H1.w116.length = 50 := rfl; omega) OMA.P_oeis_a103673_R1_H1.chk116
      ·
        by_cases h_216 : n < 216
        ·
          exact OMA.P_oeis_a103673_R1_H1.solve_step (by omega) (by have : OMA.P_oeis_a103673_R1_H1.w166.length = 50 := rfl; omega) OMA.P_oeis_a103673_R1_H1.chk166
        ·
          exact OMA.P_oeis_a103673_R1_H1.solve_step (by omega) (by have : OMA.P_oeis_a103673_R1_H1.w216.length = 50 := rfl; omega) OMA.P_oeis_a103673_R1_H1.chk216
    ·
      by_cases h_366 : n < 366
      ·
        by_cases h_316 : n < 316
        ·
          exact OMA.P_oeis_a103673_R1_H1.solve_step (by omega) (by have : OMA.P_oeis_a103673_R1_H1.w266.length = 50 := rfl; omega) OMA.P_oeis_a103673_R1_H1.chk266
        ·
          exact OMA.P_oeis_a103673_R1_H1.solve_step (by omega) (by have : OMA.P_oeis_a103673_R1_H1.w316.length = 50 := rfl; omega) OMA.P_oeis_a103673_R1_H1.chk316
      ·
        by_cases h_416 : n < 416
        ·
          exact OMA.P_oeis_a103673_R1_H1.solve_step (by omega) (by have : OMA.P_oeis_a103673_R1_H1.w366.length = 50 := rfl; omega) OMA.P_oeis_a103673_R1_H1.chk366
        ·
          by_cases h_466 : n < 466
          ·
            exact OMA.P_oeis_a103673_R1_H1.solve_step (by omega) (by have : OMA.P_oeis_a103673_R1_H1.w416.length = 50 := rfl; omega) OMA.P_oeis_a103673_R1_H1.chk416
          ·
            exact OMA.P_oeis_a103673_R1_H1.solve_step (by omega) (by have : OMA.P_oeis_a103673_R1_H1.w466.length = 50 := rfl; omega) OMA.P_oeis_a103673_R1_H1.chk466
  ·
    by_cases h_766 : n < 766
    ·
      by_cases h_616 : n < 616
      ·
        by_cases h_566 : n < 566
        ·
          exact OMA.P_oeis_a103673_R1_H1.solve_step (by omega) (by have : OMA.P_oeis_a103673_R1_H1.w516.length = 50 := rfl; omega) OMA.P_oeis_a103673_R1_H1.chk516
        ·
          exact OMA.P_oeis_a103673_R1_H1.solve_step (by omega) (by have : OMA.P_oeis_a103673_R1_H1.w566.length = 50 := rfl; omega) OMA.P_oeis_a103673_R1_H1.chk566
      ·
        by_cases h_666 : n < 666
        ·
          exact OMA.P_oeis_a103673_R1_H1.solve_step (by omega) (by have : OMA.P_oeis_a103673_R1_H1.w616.length = 50 := rfl; omega) OMA.P_oeis_a103673_R1_H1.chk616
        ·
          by_cases h_716 : n < 716
          ·
            exact OMA.P_oeis_a103673_R1_H1.solve_step (by omega) (by have : OMA.P_oeis_a103673_R1_H1.w666.length = 50 := rfl; omega) OMA.P_oeis_a103673_R1_H1.chk666
          ·
            exact OMA.P_oeis_a103673_R1_H1.solve_step (by omega) (by have : OMA.P_oeis_a103673_R1_H1.w716.length = 50 := rfl; omega) OMA.P_oeis_a103673_R1_H1.chk716
    ·
      by_cases h_866 : n < 866
      ·
        by_cases h_816 : n < 816
        ·
          exact OMA.P_oeis_a103673_R1_H1.solve_step (by omega) (by have : OMA.P_oeis_a103673_R1_H1.w766.length = 50 := rfl; omega) OMA.P_oeis_a103673_R1_H1.chk766
        ·
          exact OMA.P_oeis_a103673_R1_H1.solve_step (by omega) (by have : OMA.P_oeis_a103673_R1_H1.w816.length = 50 := rfl; omega) OMA.P_oeis_a103673_R1_H1.chk816
      ·
        by_cases h_916 : n < 916
        ·
          exact OMA.P_oeis_a103673_R1_H1.solve_step (by omega) (by have : OMA.P_oeis_a103673_R1_H1.w866.length = 50 := rfl; omega) OMA.P_oeis_a103673_R1_H1.chk866
        ·
          by_cases h_966 : n < 966
          ·
            exact OMA.P_oeis_a103673_R1_H1.solve_step (by omega) (by have : OMA.P_oeis_a103673_R1_H1.w916.length = 50 := rfl; omega) OMA.P_oeis_a103673_R1_H1.chk916
          ·
            exact OMA.P_oeis_a103673_R1_H1.solve_step (by omega) (by have : OMA.P_oeis_a103673_R1_H1.w966.length = 35 := rfl; omega) OMA.P_oeis_a103673_R1_H1.chk966
