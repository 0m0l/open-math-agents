import OMAReductions.R_oeis_a056888_R1
import Mathlib

-- Step oeis-a056888.R1.H3: hypothesis H3 of reduction oeis-a056888.R1
-- The digit sums of 9^k for k < 1200 are listed in a table T. Kernel checks in chunks of 50
-- compare T with a fuelled digit sum (1200 digits suffice since 9^k < 10^1200); one more check
-- counts T against the data, and short inductions connect the pieces to the statement.

namespace A056888Aux

/-- Sum of at most `f` base-10 digits of `m`, least significant first. -/
def dsf : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, m => if m = 0 then 0 else m % 10 + dsf f (m / 10)

lemma dsf_sound : ∀ f m : ℕ, m < 10 ^ f → dsf f m = (Nat.digits 10 m).sum := by
  intro f
  induction f with
  | zero =>
    intro m h
    have hm : m = 0 := by simpa using h
    subst hm
    simp [dsf]
  | succ f ih =>
    intro m h
    by_cases hm : m = 0
    · subst hm
      simp [dsf]
    · rw [Nat.digits_def' (by norm_num) (Nat.pos_of_ne_zero hm), List.sum_cons]
      simp only [dsf, hm, if_false]
      have hlt : m / 10 < 10 ^ f := by
        rw [Nat.div_lt_iff_lt_mul (by norm_num), ← pow_succ]
        exact h
      rw [ih (m / 10) hlt]

/-- Digit sums of `9 ^ k` for `k < 1200`. -/
def T : List ℕ := [
    1, 9, 9, 18, 18, 27, 18, 45, 27, 45, 45, 45, 54, 63, 72, 63, 63, 99, 81, 90,
    90, 90, 90, 108, 117, 144, 117, 108, 90, 126, 99, 153, 144, 117, 153, 144, 162, 171, 153, 153,
    153, 198, 162, 171, 198, 216, 171, 198, 198, 225, 153, 252, 216, 234, 207, 216, 270, 243, 234, 279,
    234, 306, 279, 234, 279, 297, 288, 297, 288, 306, 306, 306, 315, 351, 306, 333, 333, 360, 324, 333,
    297, 342, 378, 387, 360, 342, 342, 387, 378, 378, 360, 360, 414, 351, 405, 396, 360, 459, 387, 414,
    468, 423, 450, 477, 414, 450, 432, 468, 432, 423, 513, 468, 486, 468, 495, 531, 522, 540, 468, 531,
    477, 504, 531, 549, 522, 531, 540, 522, 540, 612, 540, 576, 567, 540, 576, 576, 585, 594, 603, 585,
    621, 630, 621, 612, 720, 621, 612, 675, 603, 612, 693, 621, 702, 693, 711, 648, 657, 684, 621, 720,
    639, 648, 693, 738, 684, 720, 720, 720, 693, 756, 738, 747, 765, 711, 756, 747, 747, 792, 774, 756,
    837, 801, 792, 747, 774, 765, 810, 864, 909, 846, 837, 855, 783, 837, 864, 891, 864, 810, 828, 864,
    846, 828, 891, 801, 909, 954, 873, 918, 927, 918, 954, 909, 918, 891, 891, 900, 909, 900, 918, 963,
    909, 936, 936, 963, 999, 945, 936, 927, 990, 864, 1008, 1044, 981, 1026, 1008, 1026, 1053, 1062, 954, 1089,
    1089, 1044, 1071, 972, 972, 1017, 1008, 1062, 990, 1080, 1035, 1017, 1062, 1080, 1098, 1044, 1062, 1116, 1161, 1071,
    1089, 1125, 1080, 1107, 1152, 1098, 1188, 1161, 1152, 1206, 1107, 1134, 1197, 1062, 1098, 1080, 1152, 1134, 1206, 1242,
    1125, 1233, 1269, 1269, 1296, 1260, 1296, 1233, 1233, 1179, 1260, 1332, 1251, 1233, 1269, 1161, 1233, 1251, 1233, 1224,
    1368, 1269, 1242, 1332, 1341, 1386, 1296, 1368, 1251, 1323, 1386, 1341, 1404, 1431, 1422, 1413, 1476, 1341, 1422, 1449,
    1377, 1332, 1341, 1332, 1350, 1404, 1431, 1413, 1440, 1467, 1431, 1431, 1458, 1368, 1332, 1422, 1368, 1476, 1368, 1485,
    1494, 1503, 1548, 1539, 1548, 1530, 1395, 1422, 1395, 1431, 1467, 1521, 1566, 1476, 1440, 1431, 1539, 1557, 1476, 1485,
    1575, 1593, 1629, 1629, 1629, 1494, 1584, 1665, 1584, 1665, 1521, 1548, 1539, 1656, 1701, 1629, 1647, 1647, 1629, 1584,
    1647, 1611, 1674, 1620, 1674, 1602, 1701, 1701, 1719, 1629, 1683, 1710, 1746, 1728, 1530, 1701, 1773, 1710, 1656, 1854,
    1764, 1782, 1710, 1719, 1674, 1818, 1656, 1791, 1674, 1791, 1737, 1890, 1773, 1890, 1764, 1818, 1845, 1791, 1800, 1836,
    1881, 1881, 1701, 1800, 1656, 1827, 1926, 1746, 1773, 1773, 1926, 1980, 1755, 1863, 1926, 1890, 1890, 1845, 1935, 1827,
    1782, 1908, 1854, 1872, 1809, 1890, 1944, 2070, 1908, 1980, 1989, 1989, 1962, 1908, 1917, 1962, 1926, 2016, 1980, 1944,
    1989, 2043, 1926, 1989, 1980, 2052, 1998, 2124, 2043, 1980, 1935, 1980, 2025, 2124, 2034, 2088, 2016, 2025, 2043, 2088,
    2079, 2151, 2043, 2016, 2115, 2043, 2043, 2178, 2133, 2115, 2124, 2196, 2133, 2124, 2223, 2115, 2142, 2259, 2349, 2241,
    2142, 2214, 2088, 2178, 2178, 2187, 2070, 2196, 2223, 2142, 2151, 2133, 2250, 2304, 2259, 2079, 2259, 2178, 2160, 2259,
    2250, 2340, 2331, 2232, 2196, 2277, 2313, 2241, 2304, 2124, 2277, 2286, 2349, 2340, 2268, 2223, 2376, 2178, 2349, 2457,
    2241, 2331, 2421, 2376, 2286, 2376, 2331, 2277, 2241, 2358, 2367, 2349, 2286, 2412, 2367, 2430, 2448, 2349, 2466, 2538,
    2340, 2475, 2358, 2412, 2493, 2538, 2574, 2511, 2448, 2394, 2403, 2457, 2538, 2304, 2376, 2430, 2412, 2466, 2547, 2322,
    2511, 2556, 2502, 2412, 2493, 2457, 2511, 2466, 2592, 2538, 2583, 2466, 2538, 2502, 2628, 2556, 2574, 2619, 2529, 2502,
    2682, 2556, 2592, 2610, 2439, 2592, 2709, 2628, 2682, 2700, 2682, 2547, 2637, 2664, 2655, 2610, 2664, 2754, 2664, 2682,
    2700, 2700, 2592, 2628, 2718, 2619, 2727, 2772, 2592, 2763, 2700, 2763, 2655, 2889, 2736, 2700, 2709, 2898, 2934, 2781,
    2754, 2718, 2691, 2727, 2853, 2763, 2853, 2862, 2772, 2952, 2862, 2889, 2880, 2862, 2763, 2835, 2745, 2781, 2817, 2934,
    2844, 2853, 2862, 2862, 2772, 2826, 2952, 2835, 2871, 2943, 2862, 2862, 2763, 2952, 2925, 2691, 2979, 3015, 2970, 2853,
    3105, 3033, 2808, 2997, 3069, 2907, 3042, 2961, 2970, 2691, 2835, 2907, 2970, 3024, 2970, 2970, 2925, 3015, 2979, 3060,
    3042, 3006, 3015, 3051, 3006, 2916, 3042, 2970, 3069, 2952, 2934, 2988, 3078, 3087, 3024, 3078, 3051, 3096, 3159, 3231,
    3168, 3087, 3105, 3141, 3060, 3186, 3015, 3042, 3222, 3249, 3150, 3150, 3123, 3033, 3231, 3105, 3141, 3123, 3105, 3267,
    3285, 3267, 3006, 3105, 3186, 3186, 3096, 3213, 3123, 3186, 3294, 3096, 3339, 3258, 3294, 3321, 3312, 3150, 3114, 3114,
    3330, 3294, 3258, 3213, 3375, 3528, 3402, 3312, 3402, 3204, 3222, 3285, 3357, 3276, 3375, 3321, 3276, 3321, 3357, 3357,
    3366, 3312, 3321, 3402, 3366, 3357, 3276, 3438, 3609, 3375, 3537, 3402, 3384, 3348, 3330, 3330, 3294, 3420, 3321, 3456,
    3330, 3465, 3438, 3528, 3456, 3294, 3375, 3645, 3438, 3465, 3528, 3609, 3330, 3528, 3510, 3591, 3501, 3357, 3456, 3420,
    3609, 3483, 3510, 3582, 3573, 3546, 3537, 3474, 3366, 3663, 3600, 3591, 3546, 3573, 3456, 3528, 3780, 3852, 3753, 3708,
    3573, 3375, 3591, 3546, 3537, 3627, 3546, 3699, 3735, 3627, 3636, 3600, 3609, 3555, 3564, 3708, 3636, 3627, 3753, 3672,
    3672, 3789, 3555, 3717, 3663, 3663, 3717, 3789, 3591, 3672, 3636, 3537, 3654, 3798, 3699, 3726, 3681, 3735, 3717, 3816,
    3771, 3807, 3807, 3816, 3681, 3735, 3852, 3924, 3735, 3780, 3780, 3843, 3708, 3816, 3816, 3888, 3816, 3879, 3861, 3942,
    3897, 3924, 3897, 3807, 3843, 3870, 3825, 3906, 3843, 3852, 4023, 3996, 4050, 3834, 3834, 4050, 3951, 4041, 3933, 3942,
    3879, 3951, 3861, 3951, 4005, 4167, 4068, 3996, 3834, 3888, 4014, 4005, 3897, 3762, 4158, 4113, 3807, 3960, 3888, 4122,
    4077, 4131, 4104, 3915, 4059, 3924, 3915, 4068, 4158, 4059, 4113, 3933, 4050, 4050, 4185, 4086, 4041, 3996, 4194, 4140,
    4086, 4014, 4068, 4005, 4149, 4014, 4212, 4284, 4239, 4293, 4032, 4005, 4104, 4185, 4158, 4185, 4212, 4104, 4041, 4239,
    4293, 4167, 4230, 4302, 4230, 4221, 4113, 4347, 4482, 4464, 4122, 4077, 4203, 4491, 4176, 4176, 4266, 4185, 4149, 4491,
    4338, 4365, 4383, 4428, 4284, 4257, 4365, 4158, 4293, 4356, 4464, 4356, 4365, 4455, 4428, 4419, 4302, 4185, 4284, 4338,
    4275, 4581, 4347, 4455, 4446, 4356, 4320, 4491, 4419, 4383, 4239, 4284, 4185, 4590, 4401, 4554, 4419, 4446, 4437, 4482,
    4419, 4428, 4473, 4491, 4500, 4401, 4545, 4581, 4329, 4464, 4383, 4599, 4554, 4662, 4437, 4455, 4437, 4482, 4482, 4428,
    4464, 4518, 4527, 4824, 4536, 4491, 4590, 4707, 4446, 4419, 4617, 4698, 4860, 4689, 4662, 4572, 4464, 4671, 4644, 4734,
    4797, 4608, 4410, 4635, 4581, 4671, 4680, 4752, 4788, 4626, 4608, 4743, 4743, 4680, 4707, 4788, 4725, 4761, 4662, 4752,
    4626, 4734, 4752, 4761, 4842, 4806, 4824, 4851, 4770, 4815, 4671, 4869, 4653, 4869, 4608, 4761, 4788, 4851, 4896, 4851,
    4734, 4779, 4851, 4851, 4914, 4815, 4806, 4905, 4752, 4968, 4914, 4806, 4761, 4842, 4842, 4887, 4968, 4869, 4896, 4752,
    4815, 4779, 4941, 5058, 4968, 4779, 5004, 4977, 5031, 4860, 5094, 4905, 4932, 4905, 5058, 4968, 4977, 4824, 4959, 5040,
    4905, 4923, 4914, 4941, 5049, 4743, 4995, 5040, 5022, 5040, 5067, 4950, 4977, 5166, 5022, 5112, 5022, 5040, 5013, 5274,
    5004, 5022, 5148, 5022, 5049, 5085, 5067, 5166, 5004, 5310, 5193, 5103, 5265, 4977, 5067, 5274, 5283, 5256, 5265, 4878]

/-- The table entry for `k` is the digit sum of `9 ^ k`. -/
def chk (k : ℕ) : Bool := decide (9 ^ k < 10 ^ 1200) && dsf 1200 (9 ^ k) == T.getD k 0

theorem c0 : (List.range' 0 50).all chk = true := by decide +kernel
theorem c1 : (List.range' 50 50).all chk = true := by decide +kernel
theorem c2 : (List.range' 100 50).all chk = true := by decide +kernel
theorem c3 : (List.range' 150 50).all chk = true := by decide +kernel
theorem c4 : (List.range' 200 50).all chk = true := by decide +kernel
theorem c5 : (List.range' 250 50).all chk = true := by decide +kernel
theorem c6 : (List.range' 300 50).all chk = true := by decide +kernel
theorem c7 : (List.range' 350 50).all chk = true := by decide +kernel
theorem c8 : (List.range' 400 50).all chk = true := by decide +kernel
theorem c9 : (List.range' 450 50).all chk = true := by decide +kernel
theorem c10 : (List.range' 500 50).all chk = true := by decide +kernel
theorem c11 : (List.range' 550 50).all chk = true := by decide +kernel
theorem c12 : (List.range' 600 50).all chk = true := by decide +kernel
theorem c13 : (List.range' 650 50).all chk = true := by decide +kernel
theorem c14 : (List.range' 700 50).all chk = true := by decide +kernel
theorem c15 : (List.range' 750 50).all chk = true := by decide +kernel
theorem c16 : (List.range' 800 50).all chk = true := by decide +kernel
theorem c17 : (List.range' 850 50).all chk = true := by decide +kernel
theorem c18 : (List.range' 900 50).all chk = true := by decide +kernel
theorem c19 : (List.range' 950 50).all chk = true := by decide +kernel
theorem c20 : (List.range' 1000 50).all chk = true := by decide +kernel
theorem c21 : (List.range' 1050 50).all chk = true := by decide +kernel
theorem c22 : (List.range' 1100 50).all chk = true := by decide +kernel
theorem c23 : (List.range' 1150 50).all chk = true := by decide +kernel

theorem all_chk (k : ℕ) (hk : k < 1200) : chk k = true := by
  rcases Nat.lt_or_ge k 50 with h0 | h0
  · exact List.all_eq_true.mp c0 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  rcases Nat.lt_or_ge k 100 with h1 | h1
  · exact List.all_eq_true.mp c1 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  rcases Nat.lt_or_ge k 150 with h2 | h2
  · exact List.all_eq_true.mp c2 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  rcases Nat.lt_or_ge k 200 with h3 | h3
  · exact List.all_eq_true.mp c3 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  rcases Nat.lt_or_ge k 250 with h4 | h4
  · exact List.all_eq_true.mp c4 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  rcases Nat.lt_or_ge k 300 with h5 | h5
  · exact List.all_eq_true.mp c5 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  rcases Nat.lt_or_ge k 350 with h6 | h6
  · exact List.all_eq_true.mp c6 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  rcases Nat.lt_or_ge k 400 with h7 | h7
  · exact List.all_eq_true.mp c7 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  rcases Nat.lt_or_ge k 450 with h8 | h8
  · exact List.all_eq_true.mp c8 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  rcases Nat.lt_or_ge k 500 with h9 | h9
  · exact List.all_eq_true.mp c9 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  rcases Nat.lt_or_ge k 550 with h10 | h10
  · exact List.all_eq_true.mp c10 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  rcases Nat.lt_or_ge k 600 with h11 | h11
  · exact List.all_eq_true.mp c11 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  rcases Nat.lt_or_ge k 650 with h12 | h12
  · exact List.all_eq_true.mp c12 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  rcases Nat.lt_or_ge k 700 with h13 | h13
  · exact List.all_eq_true.mp c13 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  rcases Nat.lt_or_ge k 750 with h14 | h14
  · exact List.all_eq_true.mp c14 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  rcases Nat.lt_or_ge k 800 with h15 | h15
  · exact List.all_eq_true.mp c15 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  rcases Nat.lt_or_ge k 850 with h16 | h16
  · exact List.all_eq_true.mp c16 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  rcases Nat.lt_or_ge k 900 with h17 | h17
  · exact List.all_eq_true.mp c17 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  rcases Nat.lt_or_ge k 950 with h18 | h18
  · exact List.all_eq_true.mp c18 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  rcases Nat.lt_or_ge k 1000 with h19 | h19
  · exact List.all_eq_true.mp c19 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  rcases Nat.lt_or_ge k 1050 with h20 | h20
  · exact List.all_eq_true.mp c20 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  rcases Nat.lt_or_ge k 1100 with h21 | h21
  · exact List.all_eq_true.mp c21 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  rcases Nat.lt_or_ge k 1150 with h22 | h22
  · exact List.all_eq_true.mp c22 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  exact List.all_eq_true.mp c23 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)

theorem entry (k : ℕ) (hk : k < 1200) : (Nat.digits 10 (9 ^ k)).sum = T.getD k 0 := by
  have h := all_chk k hk
  simp only [chk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rw [← dsf_sound 1200 (9 ^ k) h.1]
  exact h.2

theorem hmap : (List.range 1200).map (fun k => T.getD k 0) = T := by
  decide +kernel

theorem hcount : ∀ i < 99, T.count (9 * (i + 1)) = OMA.S_oeis_a056888.data.getD i 0 := by
  decide +kernel

theorem key (f : ℕ → ℕ) (c : ℕ) : ∀ n : ℕ,
    ((Finset.range n).filter (fun k => f k = c)).card = ((List.range n).map f).count c := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.range_add_one, Finset.filter_insert, List.range_succ, List.map_append,
      List.count_append, ← ih]
    by_cases h : f n = c
    · rw [if_pos h, Finset.card_insert_of_notMem]
      · simp [h]
      · simp
    · rw [if_neg h]
      simp [h]

end A056888Aux

theorem OMA.solution : OMA.R_oeis_a056888_R1.H3 := by
  intro i hi
  have hlen : OMA.S_oeis_a056888.data.length = 99 := by decide
  have hcongr : (Finset.range 1200).filter (fun k => (Nat.digits 10 (9 ^ k)).sum = 9 * (i + 1)) =
      (Finset.range 1200).filter (fun k => A056888Aux.T.getD k 0 = 9 * (i + 1)) := by
    apply Finset.filter_congr
    intro k hk
    rw [A056888Aux.entry k (Finset.mem_range.mp hk)]
  rw [hcongr]
  refine (A056888Aux.key (fun k => A056888Aux.T.getD k 0) (9 * (i + 1)) 1200).trans ?_
  rw [A056888Aux.hmap]
  exact A056888Aux.hcount i (by omega)
