import OMAReductions.R_oeis_a377224_R1_H3_R1
import Mathlib

/-
  Every n ≤ 1391 satisfies the leftover claim H2 of oeis-a377224.R1.H3.R1, by explicit witnesses.
  The leftover is every n > 1391.
-/

namespace OMA.R_oeis_a377224_R1_H3_R1_H2_R1

private theorem exists_0 (hc : 0 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (0 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1 (hc : 1 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_2 (hc : 2 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (2 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_3 (hc : 3 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_4 (hc : 4 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (4 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_5 (hc : 5 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (5 : ℤ) + 2 := by
  exact ⟨2, 1, 1, by norm_num⟩
private theorem exists_6 (hc : 6 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (6 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_7 (hc : 7 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (7 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_8 (hc : 8 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (8 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_9 (hc : 9 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (9 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_10 (hc : 10 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (10 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_11 (hc : 11 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (11 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_12 (hc : 12 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (12 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_13 (hc : 13 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (13 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_14 (hc : 14 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (14 : ℤ) + 2 := by
  exact ⟨1, 1, 16, by norm_num⟩
private theorem exists_15 (hc : 15 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (15 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_16 (hc : 16 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (16 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_17 (hc : 17 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (17 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_18 (hc : 18 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (18 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_19 (hc : 19 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (19 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_20 (hc : 20 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (20 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_21 (hc : 21 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (21 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_22 (hc : 22 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (22 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_23 (hc : 23 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (23 : ℤ) + 2 := by
  exact ⟨2, 1, 19, by norm_num⟩
private theorem exists_24 (hc : 24 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (24 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_25 (hc : 25 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (25 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_26 (hc : 26 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (26 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_27 (hc : 27 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (27 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_28 (hc : 28 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (28 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_29 (hc : 29 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (29 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_30 (hc : 30 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (30 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_31 (hc : 31 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (31 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_32 (hc : 32 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (32 : ℤ) + 2 := by
  exact ⟨1, 16, 19, by norm_num⟩
private theorem exists_33 (hc : 33 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (33 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_34 (hc : 34 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (34 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_35 (hc : 35 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (35 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_36 (hc : 36 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (36 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_37 (hc : 37 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (37 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_38 (hc : 38 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (38 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_39 (hc : 39 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (39 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_40 (hc : 40 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (40 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_41 (hc : 41 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (41 : ℤ) + 2 := by
  exact ⟨1, 11, 26, by norm_num⟩
private theorem exists_42 (hc : 42 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (42 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_43 (hc : 43 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (43 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_44 (hc : 44 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (44 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_45 (hc : 45 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (45 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_46 (hc : 46 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (46 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_47 (hc : 47 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (47 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_48 (hc : 48 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (48 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_49 (hc : 49 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (49 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_50 (hc : 50 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (50 : ℤ) + 2 := by
  exact ⟨1, 4, 31, by norm_num⟩
private theorem exists_51 (hc : 51 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (51 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_52 (hc : 52 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (52 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_53 (hc : 53 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (53 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_54 (hc : 54 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (54 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_55 (hc : 55 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (55 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_56 (hc : 56 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (56 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_57 (hc : 57 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (57 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_58 (hc : 58 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (58 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_59 (hc : 59 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (59 : ℤ) + 2 := by
  exact ⟨1, 1, 34, by norm_num⟩
private theorem exists_60 (hc : 60 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (60 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_61 (hc : 61 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (61 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_62 (hc : 62 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (62 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_63 (hc : 63 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (63 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_64 (hc : 64 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (64 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_65 (hc : 65 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (65 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_66 (hc : 66 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (66 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_67 (hc : 67 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (67 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_68 (hc : 68 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (68 : ℤ) + 2 := by
  exact ⟨4, 1, 31, by norm_num⟩
private theorem exists_69 (hc : 69 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (69 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_70 (hc : 70 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (70 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_71 (hc : 71 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (71 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_72 (hc : 72 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (72 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_73 (hc : 73 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (73 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_74 (hc : 74 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (74 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_75 (hc : 75 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (75 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_76 (hc : 76 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (76 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_77 (hc : 77 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (77 : ℤ) + 2 := by
  exact ⟨1, 19, 34, by norm_num⟩
private theorem exists_78 (hc : 78 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (78 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_79 (hc : 79 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (79 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_80 (hc : 80 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (80 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_81 (hc : 81 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (81 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_82 (hc : 82 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (82 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_83 (hc : 83 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (83 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_84 (hc : 84 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (84 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_85 (hc : 85 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (85 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_86 (hc : 86 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (86 : ℤ) + 2 := by
  exact ⟨1, 4, 41, by norm_num⟩
private theorem exists_87 (hc : 87 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (87 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_88 (hc : 88 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (88 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_89 (hc : 89 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (89 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_90 (hc : 90 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (90 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_91 (hc : 91 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (91 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_92 (hc : 92 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (92 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_93 (hc : 93 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (93 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_94 (hc : 94 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (94 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_95 (hc : 95 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (95 : ℤ) + 2 := by
  exact ⟨1, 14, 41, by norm_num⟩
private theorem exists_96 (hc : 96 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (96 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_97 (hc : 97 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (97 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_98 (hc : 98 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (98 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_99 (hc : 99 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (99 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_100 (hc : 100 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (100 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_101 (hc : 101 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (101 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_102 (hc : 102 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (102 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_103 (hc : 103 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (103 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_104 (hc : 104 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (104 : ℤ) + 2 := by
  exact ⟨1, 11, 44, by norm_num⟩
private theorem exists_105 (hc : 105 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (105 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_106 (hc : 106 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (106 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_107 (hc : 107 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (107 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_108 (hc : 108 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (108 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_109 (hc : 109 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (109 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_110 (hc : 110 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (110 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_111 (hc : 111 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (111 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_112 (hc : 112 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (112 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_113 (hc : 113 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (113 : ℤ) + 2 := by
  exact ⟨1, 11, 46, by norm_num⟩
private theorem exists_114 (hc : 114 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (114 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_115 (hc : 115 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (115 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_116 (hc : 116 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (116 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_117 (hc : 117 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (117 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_118 (hc : 118 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (118 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_119 (hc : 119 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (119 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_120 (hc : 120 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (120 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_121 (hc : 121 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (121 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_122 (hc : 122 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (122 : ℤ) + 2 := by
  exact ⟨1, 4, 49, by norm_num⟩
private theorem exists_123 (hc : 123 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (123 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_124 (hc : 124 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (124 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_125 (hc : 125 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (125 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_126 (hc : 126 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (126 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_127 (hc : 127 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (127 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_128 (hc : 128 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (128 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_129 (hc : 129 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (129 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_130 (hc : 130 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (130 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_131 (hc : 131 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (131 : ℤ) + 2 := by
  exact ⟨1, 14, 49, by norm_num⟩
private theorem exists_132 (hc : 132 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (132 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_133 (hc : 133 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (133 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_134 (hc : 134 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (134 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_135 (hc : 135 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (135 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_136 (hc : 136 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (136 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_137 (hc : 137 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (137 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_138 (hc : 138 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (138 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_139 (hc : 139 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (139 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_140 (hc : 140 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (140 : ℤ) + 2 := by
  exact ⟨1, 29, 44, by norm_num⟩
private theorem exists_141 (hc : 141 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (141 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_142 (hc : 142 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (142 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_143 (hc : 143 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (143 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_144 (hc : 144 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (144 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_145 (hc : 145 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (145 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_146 (hc : 146 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (146 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_147 (hc : 147 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (147 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_148 (hc : 148 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (148 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_149 (hc : 149 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (149 : ℤ) + 2 := by
  exact ⟨1, 29, 46, by norm_num⟩
private theorem exists_150 (hc : 150 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (150 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_151 (hc : 151 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (151 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_152 (hc : 152 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (152 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_153 (hc : 153 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (153 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_154 (hc : 154 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (154 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_155 (hc : 155 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (155 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_156 (hc : 156 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (156 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_157 (hc : 157 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (157 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_158 (hc : 158 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (158 : ℤ) + 2 := by
  exact ⟨1, 1, 56, by norm_num⟩
private theorem exists_159 (hc : 159 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (159 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_160 (hc : 160 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (160 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_161 (hc : 161 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (161 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_162 (hc : 162 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (162 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_163 (hc : 163 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (163 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_164 (hc : 164 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (164 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_165 (hc : 165 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (165 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_166 (hc : 166 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (166 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_167 (hc : 167 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (167 : ℤ) + 2 := by
  exact ⟨2, 29, 49, by norm_num⟩
private theorem exists_168 (hc : 168 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (168 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_169 (hc : 169 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (169 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_170 (hc : 170 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (170 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_171 (hc : 171 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (171 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_172 (hc : 172 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (172 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_173 (hc : 173 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (173 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_174 (hc : 174 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (174 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_175 (hc : 175 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (175 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_176 (hc : 176 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (176 : ℤ) + 2 := by
  exact ⟨1, 4, 59, by norm_num⟩
private theorem exists_177 (hc : 177 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (177 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_178 (hc : 178 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (178 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_179 (hc : 179 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (179 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_180 (hc : 180 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (180 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_181 (hc : 181 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (181 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_182 (hc : 182 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (182 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_183 (hc : 183 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (183 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_184 (hc : 184 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (184 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_185 (hc : 185 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (185 : ℤ) + 2 := by
  exact ⟨1, 14, 59, by norm_num⟩
private theorem exists_186 (hc : 186 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (186 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_187 (hc : 187 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (187 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_188 (hc : 188 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (188 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_189 (hc : 189 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (189 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_190 (hc : 190 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (190 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_191 (hc : 191 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (191 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_192 (hc : 192 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (192 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_193 (hc : 193 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (193 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_194 (hc : 194 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (194 : ℤ) + 2 := by
  exact ⟨4, 1, 59, by norm_num⟩
private theorem exists_195 (hc : 195 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (195 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_196 (hc : 196 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (196 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_197 (hc : 197 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (197 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_198 (hc : 198 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (198 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_199 (hc : 199 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (199 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_200 (hc : 200 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (200 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_201 (hc : 201 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (201 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_202 (hc : 202 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (202 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_203 (hc : 203 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (203 : ℤ) + 2 := by
  exact ⟨7, 34, 41, by norm_num⟩
private theorem exists_204 (hc : 204 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (204 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_205 (hc : 205 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (205 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_206 (hc : 206 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (206 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_207 (hc : 207 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (207 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_208 (hc : 208 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (208 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_209 (hc : 209 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (209 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_210 (hc : 210 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (210 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_211 (hc : 211 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (211 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_212 (hc : 212 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (212 : ℤ) + 2 := by
  exact ⟨1, 11, 64, by norm_num⟩
private theorem exists_213 (hc : 213 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (213 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_214 (hc : 214 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (214 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_215 (hc : 215 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (215 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_216 (hc : 216 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (216 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_217 (hc : 217 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (217 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_218 (hc : 218 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (218 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_219 (hc : 219 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (219 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_220 (hc : 220 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (220 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_221 (hc : 221 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (221 : ℤ) + 2 := by
  exact ⟨1, 26, 61, by norm_num⟩
private theorem exists_222 (hc : 222 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (222 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_223 (hc : 223 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (223 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_224 (hc : 224 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (224 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_225 (hc : 225 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (225 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_226 (hc : 226 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (226 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_227 (hc : 227 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (227 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_228 (hc : 228 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (228 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_229 (hc : 229 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (229 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_230 (hc : 230 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (230 : ℤ) + 2 := by
  exact ⟨5, 16, 61, by norm_num⟩
private theorem exists_231 (hc : 231 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (231 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_232 (hc : 232 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (232 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_233 (hc : 233 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (233 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_234 (hc : 234 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (234 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_235 (hc : 235 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (235 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_236 (hc : 236 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (236 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_237 (hc : 237 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (237 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_238 (hc : 238 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (238 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_239 (hc : 239 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (239 : ℤ) + 2 := by
  exact ⟨2, 31, 61, by norm_num⟩
private theorem exists_240 (hc : 240 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (240 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_241 (hc : 241 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (241 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_242 (hc : 242 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (242 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_243 (hc : 243 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (243 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_244 (hc : 244 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (244 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_245 (hc : 245 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (245 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_246 (hc : 246 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (246 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_247 (hc : 247 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (247 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_248 (hc : 248 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (248 : ℤ) + 2 := by
  exact ⟨1, 29, 64, by norm_num⟩
private theorem exists_249 (hc : 249 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (249 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_250 (hc : 250 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (250 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_251 (hc : 251 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (251 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_252 (hc : 252 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (252 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_253 (hc : 253 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (253 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_254 (hc : 254 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (254 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_255 (hc : 255 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (255 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_256 (hc : 256 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (256 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_257 (hc : 257 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (257 : ℤ) + 2 := by
  exact ⟨2, 1, 71, by norm_num⟩
private theorem exists_258 (hc : 258 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (258 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_259 (hc : 259 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (259 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_260 (hc : 260 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (260 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_261 (hc : 261 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (261 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_262 (hc : 262 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (262 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_263 (hc : 263 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (263 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_264 (hc : 264 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (264 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_265 (hc : 265 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (265 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_266 (hc : 266 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (266 : ℤ) + 2 := by
  exact ⟨1, 16, 71, by norm_num⟩
private theorem exists_267 (hc : 267 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (267 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_268 (hc : 268 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (268 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_269 (hc : 269 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (269 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_270 (hc : 270 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (270 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_271 (hc : 271 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (271 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_272 (hc : 272 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (272 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_273 (hc : 273 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (273 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_274 (hc : 274 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (274 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_275 (hc : 275 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (275 : ℤ) + 2 := by
  exact ⟨1, 1, 74, by norm_num⟩
private theorem exists_276 (hc : 276 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (276 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_277 (hc : 277 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (277 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_278 (hc : 278 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (278 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_279 (hc : 279 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (279 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_280 (hc : 280 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (280 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_281 (hc : 281 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (281 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_282 (hc : 282 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (282 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_283 (hc : 283 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (283 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_284 (hc : 284 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (284 : ℤ) + 2 := by
  exact ⟨1, 44, 61, by norm_num⟩
private theorem exists_285 (hc : 285 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (285 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_286 (hc : 286 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (286 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_287 (hc : 287 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (287 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_288 (hc : 288 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (288 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_289 (hc : 289 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (289 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_290 (hc : 290 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (290 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_291 (hc : 291 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (291 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_292 (hc : 292 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (292 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_293 (hc : 293 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (293 : ℤ) + 2 := by
  exact ⟨1, 19, 74, by norm_num⟩
private theorem exists_294 (hc : 294 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (294 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_295 (hc : 295 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (295 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_296 (hc : 296 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (296 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_297 (hc : 297 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (297 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_298 (hc : 298 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (298 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_299 (hc : 299 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (299 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_300 (hc : 300 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (300 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_301 (hc : 301 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (301 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_302 (hc : 302 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (302 : ℤ) + 2 := by
  exact ⟨5, 44, 59, by norm_num⟩
private theorem exists_303 (hc : 303 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (303 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_304 (hc : 304 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (304 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_305 (hc : 305 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (305 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_306 (hc : 306 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (306 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_307 (hc : 307 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (307 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_308 (hc : 308 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (308 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_309 (hc : 309 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (309 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_310 (hc : 310 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (310 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_311 (hc : 311 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (311 : ℤ) + 2 := by
  exact ⟨1, 34, 71, by norm_num⟩
private theorem exists_312 (hc : 312 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (312 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_313 (hc : 313 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (313 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_314 (hc : 314 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (314 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_315 (hc : 315 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (315 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_316 (hc : 316 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (316 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_317 (hc : 317 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (317 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_318 (hc : 318 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (318 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_319 (hc : 319 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (319 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_320 (hc : 320 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (320 : ℤ) + 2 := by
  exact ⟨4, 31, 71, by norm_num⟩
private theorem exists_321 (hc : 321 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (321 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_322 (hc : 322 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (322 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_323 (hc : 323 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (323 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_324 (hc : 324 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (324 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_325 (hc : 325 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (325 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_326 (hc : 326 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (326 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_327 (hc : 327 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (327 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_328 (hc : 328 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (328 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_329 (hc : 329 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (329 : ℤ) + 2 := by
  exact ⟨10, 19, 61, by norm_num⟩
private theorem exists_330 (hc : 330 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (330 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_331 (hc : 331 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (331 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_332 (hc : 332 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (332 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_333 (hc : 333 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (333 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_334 (hc : 334 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (334 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_335 (hc : 335 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (335 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_336 (hc : 336 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (336 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_337 (hc : 337 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (337 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_338 (hc : 338 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (338 : ℤ) + 2 := by
  exact ⟨1, 31, 76, by norm_num⟩
private theorem exists_339 (hc : 339 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (339 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_340 (hc : 340 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (340 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_341 (hc : 341 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (341 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_342 (hc : 342 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (342 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_343 (hc : 343 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (343 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_344 (hc : 344 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (344 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_345 (hc : 345 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (345 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_346 (hc : 346 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (346 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_347 (hc : 347 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (347 : ℤ) + 2 := by
  exact ⟨1, 26, 79, by norm_num⟩
private theorem exists_348 (hc : 348 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (348 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_349 (hc : 349 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (349 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_350 (hc : 350 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (350 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_351 (hc : 351 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (351 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_352 (hc : 352 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (352 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_353 (hc : 353 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (353 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_354 (hc : 354 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (354 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_355 (hc : 355 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (355 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_356 (hc : 356 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (356 : ℤ) + 2 := by
  exact ⟨4, 41, 71, by norm_num⟩
private theorem exists_357 (hc : 357 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (357 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_358 (hc : 358 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (358 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_359 (hc : 359 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (359 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_360 (hc : 360 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (360 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_361 (hc : 361 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (361 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_362 (hc : 362 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (362 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_363 (hc : 363 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (363 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_364 (hc : 364 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (364 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_365 (hc : 365 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (365 : ℤ) + 2 := by
  exact ⟨2, 31, 79, by norm_num⟩
private theorem exists_366 (hc : 366 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (366 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_367 (hc : 367 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (367 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_368 (hc : 368 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (368 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_369 (hc : 369 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (369 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_370 (hc : 370 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (370 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_371 (hc : 371 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (371 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_372 (hc : 372 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (372 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_373 (hc : 373 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (373 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_374 (hc : 374 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (374 : ℤ) + 2 := by
  exact ⟨1, 41, 76, by norm_num⟩
private theorem exists_375 (hc : 375 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (375 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_376 (hc : 376 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (376 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_377 (hc : 377 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (377 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_378 (hc : 378 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (378 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_379 (hc : 379 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (379 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_380 (hc : 380 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (380 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_381 (hc : 381 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (381 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_382 (hc : 382 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (382 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_383 (hc : 383 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (383 : ℤ) + 2 := by
  exact ⟨7, 14, 79, by norm_num⟩
private theorem exists_384 (hc : 384 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (384 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_385 (hc : 385 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (385 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_386 (hc : 386 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (386 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_387 (hc : 387 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (387 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_388 (hc : 388 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (388 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_389 (hc : 389 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (389 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_390 (hc : 390 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (390 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_391 (hc : 391 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (391 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_392 (hc : 392 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (392 : ℤ) + 2 := by
  exact ⟨1, 61, 64, by norm_num⟩
private theorem exists_393 (hc : 393 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (393 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_394 (hc : 394 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (394 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_395 (hc : 395 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (395 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_396 (hc : 396 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (396 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_397 (hc : 397 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (397 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_398 (hc : 398 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (398 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_399 (hc : 399 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (399 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_400 (hc : 400 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (400 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_401 (hc : 401 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (401 : ℤ) + 2 := by
  exact ⟨2, 1, 89, by norm_num⟩
private theorem exists_402 (hc : 402 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (402 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_403 (hc : 403 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (403 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_404 (hc : 404 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (404 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_405 (hc : 405 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (405 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_406 (hc : 406 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (406 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_407 (hc : 407 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (407 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_408 (hc : 408 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (408 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_409 (hc : 409 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (409 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_410 (hc : 410 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (410 : ℤ) + 2 := by
  exact ⟨1, 16, 89, by norm_num⟩
private theorem exists_411 (hc : 411 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (411 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_412 (hc : 412 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (412 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_413 (hc : 413 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (413 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_414 (hc : 414 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (414 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_415 (hc : 415 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (415 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_416 (hc : 416 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (416 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_417 (hc : 417 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (417 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_418 (hc : 418 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (418 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_419 (hc : 419 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (419 : ℤ) + 2 := by
  exact ⟨1, 31, 86, by norm_num⟩
private theorem exists_420 (hc : 420 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (420 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_421 (hc : 421 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (421 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_422 (hc : 422 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (422 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_423 (hc : 423 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (423 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_424 (hc : 424 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (424 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_425 (hc : 425 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (425 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_426 (hc : 426 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (426 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_427 (hc : 427 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (427 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_428 (hc : 428 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (428 : ℤ) + 2 := by
  exact ⟨1, 16, 91, by norm_num⟩
private theorem exists_429 (hc : 429 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (429 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_430 (hc : 430 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (430 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_431 (hc : 431 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (431 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_432 (hc : 432 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (432 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_433 (hc : 433 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (433 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_434 (hc : 434 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (434 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_435 (hc : 435 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (435 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_436 (hc : 436 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (436 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_437 (hc : 437 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (437 : ℤ) + 2 := by
  exact ⟨2, 19, 91, by norm_num⟩
private theorem exists_438 (hc : 438 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (438 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_439 (hc : 439 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (439 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_440 (hc : 440 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (440 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_441 (hc : 441 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (441 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_442 (hc : 442 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (442 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_443 (hc : 443 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (443 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_444 (hc : 444 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (444 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_445 (hc : 445 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (445 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_446 (hc : 446 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (446 : ℤ) + 2 := by
  exact ⟨4, 59, 71, by norm_num⟩
private theorem exists_447 (hc : 447 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (447 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_448 (hc : 448 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (448 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_449 (hc : 449 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (449 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_450 (hc : 450 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (450 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_451 (hc : 451 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (451 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_452 (hc : 452 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (452 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_453 (hc : 453 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (453 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_454 (hc : 454 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (454 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_455 (hc : 455 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (455 : ℤ) + 2 := by
  exact ⟨1, 34, 89, by norm_num⟩
private theorem exists_456 (hc : 456 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (456 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_457 (hc : 457 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (457 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_458 (hc : 458 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (458 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_459 (hc : 459 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (459 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_460 (hc : 460 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (460 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_461 (hc : 461 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (461 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_462 (hc : 462 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (462 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_463 (hc : 463 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (463 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_464 (hc : 464 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (464 : ℤ) + 2 := by
  exact ⟨1, 59, 76, by norm_num⟩
private theorem exists_465 (hc : 465 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (465 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_466 (hc : 466 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (466 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_467 (hc : 467 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (467 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_468 (hc : 468 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (468 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_469 (hc : 469 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (469 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_470 (hc : 470 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (470 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_471 (hc : 471 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (471 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_472 (hc : 472 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (472 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_473 (hc : 473 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (473 : ℤ) + 2 := by
  exact ⟨1, 34, 91, by norm_num⟩
private theorem exists_474 (hc : 474 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (474 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_475 (hc : 475 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (475 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_476 (hc : 476 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (476 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_477 (hc : 477 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (477 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_478 (hc : 478 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (478 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_479 (hc : 479 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (479 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_480 (hc : 480 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (480 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_481 (hc : 481 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (481 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_482 (hc : 482 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (482 : ℤ) + 2 := by
  exact ⟨4, 31, 91, by norm_num⟩
private theorem exists_483 (hc : 483 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (483 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_484 (hc : 484 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (484 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_485 (hc : 485 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (485 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_486 (hc : 486 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (486 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_487 (hc : 487 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (487 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_488 (hc : 488 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (488 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_489 (hc : 489 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (489 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_490 (hc : 490 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (490 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_491 (hc : 491 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (491 : ℤ) + 2 := by
  exact ⟨1, 31, 94, by norm_num⟩
private theorem exists_492 (hc : 492 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (492 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_493 (hc : 493 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (493 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_494 (hc : 494 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (494 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_495 (hc : 495 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (495 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_496 (hc : 496 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (496 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_497 (hc : 497 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (497 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_498 (hc : 498 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (498 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_499 (hc : 499 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (499 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_500 (hc : 500 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (500 : ℤ) + 2 := by
  exact ⟨4, 41, 89, by norm_num⟩
private theorem exists_501 (hc : 501 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (501 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_502 (hc : 502 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (502 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_503 (hc : 503 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (503 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_504 (hc : 504 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (504 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_505 (hc : 505 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (505 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_506 (hc : 506 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (506 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_507 (hc : 507 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (507 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_508 (hc : 508 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (508 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_509 (hc : 509 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (509 : ℤ) + 2 := by
  exact ⟨2, 71, 71, by norm_num⟩
private theorem exists_510 (hc : 510 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (510 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_511 (hc : 511 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (511 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_512 (hc : 512 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (512 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_513 (hc : 513 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (513 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_514 (hc : 514 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (514 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_515 (hc : 515 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (515 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_516 (hc : 516 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (516 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_517 (hc : 517 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (517 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_518 (hc : 518 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (518 : ℤ) + 2 := by
  exact ⟨1, 64, 79, by norm_num⟩
private theorem exists_519 (hc : 519 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (519 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_520 (hc : 520 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (520 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_521 (hc : 521 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (521 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_522 (hc : 522 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (522 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_523 (hc : 523 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (523 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_524 (hc : 524 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (524 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_525 (hc : 525 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (525 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_526 (hc : 526 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (526 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_527 (hc : 527 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (527 : ℤ) + 2 := by
  exact ⟨1, 41, 94, by norm_num⟩
private theorem exists_528 (hc : 528 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (528 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_529 (hc : 529 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (529 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_530 (hc : 530 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (530 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_531 (hc : 531 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (531 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_532 (hc : 532 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (532 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_533 (hc : 533 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (533 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_534 (hc : 534 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (534 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_535 (hc : 535 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (535 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_536 (hc : 536 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (536 : ℤ) + 2 := by
  exact ⟨4, 11, 101, by norm_num⟩
private theorem exists_537 (hc : 537 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (537 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_538 (hc : 538 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (538 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_539 (hc : 539 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (539 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_540 (hc : 540 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (540 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_541 (hc : 541 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (541 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_542 (hc : 542 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (542 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_543 (hc : 543 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (543 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_544 (hc : 544 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (544 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_545 (hc : 545 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (545 : ℤ) + 2 := by
  exact ⟨1, 26, 101, by norm_num⟩
private theorem exists_546 (hc : 546 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (546 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_547 (hc : 547 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (547 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_548 (hc : 548 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (548 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_549 (hc : 549 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (549 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_550 (hc : 550 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (550 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_551 (hc : 551 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (551 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_552 (hc : 552 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (552 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_553 (hc : 553 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (553 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_554 (hc : 554 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (554 : ℤ) + 2 := by
  exact ⟨1, 56, 89, by norm_num⟩
private theorem exists_555 (hc : 555 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (555 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_556 (hc : 556 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (556 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_557 (hc : 557 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (557 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_558 (hc : 558 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (558 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_559 (hc : 559 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (559 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_560 (hc : 560 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (560 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_561 (hc : 561 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (561 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_562 (hc : 562 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (562 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_563 (hc : 563 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (563 : ℤ) + 2 := by
  exact ⟨1, 1, 106, by norm_num⟩
private theorem exists_564 (hc : 564 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (564 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_565 (hc : 565 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (565 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_566 (hc : 566 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (566 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_567 (hc : 567 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (567 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_568 (hc : 568 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (568 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_569 (hc : 569 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (569 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_570 (hc : 570 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (570 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_571 (hc : 571 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (571 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_572 (hc : 572 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (572 : ℤ) + 2 := by
  exact ⟨1, 56, 91, by norm_num⟩
private theorem exists_573 (hc : 573 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (573 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_574 (hc : 574 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (574 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_575 (hc : 575 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (575 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_576 (hc : 576 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (576 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_577 (hc : 577 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (577 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_578 (hc : 578 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (578 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_579 (hc : 579 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (579 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_580 (hc : 580 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (580 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_581 (hc : 581 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (581 : ℤ) + 2 := by
  exact ⟨1, 19, 106, by norm_num⟩
private theorem exists_582 (hc : 582 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (582 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_583 (hc : 583 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (583 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_584 (hc : 584 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (584 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_585 (hc : 585 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (585 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_586 (hc : 586 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (586 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_587 (hc : 587 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (587 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_588 (hc : 588 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (588 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_589 (hc : 589 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (589 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_590 (hc : 590 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (590 : ℤ) + 2 := by
  exact ⟨1, 31, 104, by norm_num⟩
private theorem exists_591 (hc : 591 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (591 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_592 (hc : 592 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (592 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_593 (hc : 593 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (593 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_594 (hc : 594 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (594 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_595 (hc : 595 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (595 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_596 (hc : 596 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (596 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_597 (hc : 597 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (597 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_598 (hc : 598 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (598 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_599 (hc : 599 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (599 : ℤ) + 2 := by
  exact ⟨2, 1, 109, by norm_num⟩
private theorem exists_600 (hc : 600 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (600 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_601 (hc : 601 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (601 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_602 (hc : 602 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (602 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_603 (hc : 603 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (603 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_604 (hc : 604 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (604 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_605 (hc : 605 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (605 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_606 (hc : 606 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (606 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_607 (hc : 607 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (607 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_608 (hc : 608 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (608 : ℤ) + 2 := by
  exact ⟨1, 16, 109, by norm_num⟩
private theorem exists_609 (hc : 609 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (609 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_610 (hc : 610 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (610 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_611 (hc : 611 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (611 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_612 (hc : 612 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (612 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_613 (hc : 613 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (613 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_614 (hc : 614 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (614 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_615 (hc : 615 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (615 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_616 (hc : 616 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (616 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_617 (hc : 617 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (617 : ℤ) + 2 := by
  exact ⟨1, 46, 101, by norm_num⟩
private theorem exists_618 (hc : 618 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (618 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_619 (hc : 619 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (619 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_620 (hc : 620 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (620 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_621 (hc : 621 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (621 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_622 (hc : 622 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (622 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_623 (hc : 623 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (623 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_624 (hc : 624 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (624 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_625 (hc : 625 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (625 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_626 (hc : 626 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (626 : ℤ) + 2 := by
  exact ⟨1, 41, 104, by norm_num⟩
private theorem exists_627 (hc : 627 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (627 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_628 (hc : 628 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (628 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_629 (hc : 629 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (629 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_630 (hc : 630 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (630 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_631 (hc : 631 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (631 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_632 (hc : 632 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (632 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_633 (hc : 633 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (633 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_634 (hc : 634 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (634 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_635 (hc : 635 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (635 : ℤ) + 2 := by
  exact ⟨2, 49, 101, by norm_num⟩
private theorem exists_636 (hc : 636 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (636 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_637 (hc : 637 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (637 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_638 (hc : 638 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (638 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_639 (hc : 639 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (639 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_640 (hc : 640 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (640 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_641 (hc : 641 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (641 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_642 (hc : 642 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (642 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_643 (hc : 643 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (643 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_644 (hc : 644 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (644 : ℤ) + 2 := by
  exact ⟨4, 79, 79, by norm_num⟩
private theorem exists_645 (hc : 645 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (645 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_646 (hc : 646 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (646 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_647 (hc : 647 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (647 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_648 (hc : 648 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (648 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_649 (hc : 649 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (649 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_650 (hc : 650 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (650 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_651 (hc : 651 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (651 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_652 (hc : 652 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (652 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_653 (hc : 653 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (653 : ℤ) + 2 := by
  exact ⟨1, 34, 109, by norm_num⟩
private theorem exists_654 (hc : 654 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (654 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_655 (hc : 655 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (655 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_656 (hc : 656 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (656 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_657 (hc : 657 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (657 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_658 (hc : 658 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (658 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_659 (hc : 659 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (659 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_660 (hc : 660 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (660 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_661 (hc : 661 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (661 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_662 (hc : 662 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (662 : ℤ) + 2 := by
  exact ⟨1, 49, 104, by norm_num⟩
private theorem exists_663 (hc : 663 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (663 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_664 (hc : 664 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (664 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_665 (hc : 665 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (665 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_666 (hc : 666 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (666 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_667 (hc : 667 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (667 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_668 (hc : 668 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (668 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_669 (hc : 669 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (669 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_670 (hc : 670 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (670 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_671 (hc : 671 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (671 : ℤ) + 2 := by
  exact ⟨1, 74, 89, by norm_num⟩
private theorem exists_672 (hc : 672 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (672 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_673 (hc : 673 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (673 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_674 (hc : 674 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (674 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_675 (hc : 675 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (675 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_676 (hc : 676 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (676 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_677 (hc : 677 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (677 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_678 (hc : 678 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (678 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_679 (hc : 679 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (679 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_680 (hc : 680 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (680 : ℤ) + 2 := by
  exact ⟨1, 11, 116, by norm_num⟩
private theorem exists_681 (hc : 681 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (681 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_682 (hc : 682 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (682 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_683 (hc : 683 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (683 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_684 (hc : 684 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (684 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_685 (hc : 685 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (685 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_686 (hc : 686 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (686 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_687 (hc : 687 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (687 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_688 (hc : 688 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (688 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_689 (hc : 689 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (689 : ℤ) + 2 := by
  exact ⟨1, 74, 91, by norm_num⟩
private theorem exists_690 (hc : 690 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (690 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_691 (hc : 691 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (691 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_692 (hc : 692 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (692 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_693 (hc : 693 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (693 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_694 (hc : 694 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (694 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_695 (hc : 695 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (695 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_696 (hc : 696 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (696 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_697 (hc : 697 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (697 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_698 (hc : 698 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (698 : ℤ) + 2 := by
  exact ⟨4, 41, 109, by norm_num⟩
private theorem exists_699 (hc : 699 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (699 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_700 (hc : 700 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (700 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_701 (hc : 701 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (701 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_702 (hc : 702 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (702 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_703 (hc : 703 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (703 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_704 (hc : 704 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (704 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_705 (hc : 705 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (705 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_706 (hc : 706 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (706 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_707 (hc : 707 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (707 : ℤ) + 2 := by
  exact ⟨7, 41, 106, by norm_num⟩
private theorem exists_708 (hc : 708 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (708 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_709 (hc : 709 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (709 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_710 (hc : 710 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (710 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_711 (hc : 711 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (711 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_712 (hc : 712 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (712 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_713 (hc : 713 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (713 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_714 (hc : 714 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (714 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_715 (hc : 715 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (715 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_716 (hc : 716 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (716 : ℤ) + 2 := by
  exact ⟨1, 29, 116, by norm_num⟩
private theorem exists_717 (hc : 717 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (717 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_718 (hc : 718 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (718 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_719 (hc : 719 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (719 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_720 (hc : 720 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (720 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_721 (hc : 721 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (721 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_722 (hc : 722 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (722 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_723 (hc : 723 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (723 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_724 (hc : 724 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (724 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_725 (hc : 725 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (725 : ℤ) + 2 := by
  exact ⟨5, 71, 94, by norm_num⟩
private theorem exists_726 (hc : 726 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (726 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_727 (hc : 727 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (727 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_728 (hc : 728 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (728 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_729 (hc : 729 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (729 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_730 (hc : 730 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (730 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_731 (hc : 731 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (731 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_732 (hc : 732 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (732 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_733 (hc : 733 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (733 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_734 (hc : 734 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (734 : ℤ) + 2 := by
  exact ⟨1, 4, 121, by norm_num⟩
private theorem exists_735 (hc : 735 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (735 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_736 (hc : 736 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (736 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_737 (hc : 737 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (737 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_738 (hc : 738 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (738 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_739 (hc : 739 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (739 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_740 (hc : 740 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (740 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_741 (hc : 741 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (741 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_742 (hc : 742 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (742 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_743 (hc : 743 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (743 : ℤ) + 2 := by
  exact ⟨1, 14, 121, by norm_num⟩
private theorem exists_744 (hc : 744 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (744 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_745 (hc : 745 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (745 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_746 (hc : 746 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (746 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_747 (hc : 747 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (747 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_748 (hc : 748 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (748 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_749 (hc : 749 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (749 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_750 (hc : 750 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (750 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_751 (hc : 751 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (751 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_752 (hc : 752 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (752 : ℤ) + 2 := by
  exact ⟨1, 56, 109, by norm_num⟩
private theorem exists_753 (hc : 753 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (753 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_754 (hc : 754 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (754 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_755 (hc : 755 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (755 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_756 (hc : 756 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (756 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_757 (hc : 757 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (757 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_758 (hc : 758 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (758 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_759 (hc : 759 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (759 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_760 (hc : 760 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (760 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_761 (hc : 761 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (761 : ℤ) + 2 := by
  exact ⟨2, 31, 119, by norm_num⟩
private theorem exists_762 (hc : 762 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (762 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_763 (hc : 763 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (763 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_764 (hc : 764 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (764 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_765 (hc : 765 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (765 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_766 (hc : 766 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (766 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_767 (hc : 767 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (767 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_768 (hc : 768 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (768 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_769 (hc : 769 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (769 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_770 (hc : 770 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (770 : ℤ) + 2 := by
  exact ⟨1, 1, 124, by norm_num⟩
private theorem exists_771 (hc : 771 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (771 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_772 (hc : 772 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (772 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_773 (hc : 773 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (773 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_774 (hc : 774 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (774 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_775 (hc : 775 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (775 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_776 (hc : 776 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (776 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_777 (hc : 777 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (777 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_778 (hc : 778 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (778 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_779 (hc : 779 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (779 : ℤ) + 2 := by
  exact ⟨2, 29, 121, by norm_num⟩
private theorem exists_780 (hc : 780 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (780 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_781 (hc : 781 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (781 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_782 (hc : 782 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (782 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_783 (hc : 783 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (783 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_784 (hc : 784 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (784 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_785 (hc : 785 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (785 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_786 (hc : 786 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (786 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_787 (hc : 787 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (787 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_788 (hc : 788 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (788 : ℤ) + 2 := by
  exact ⟨1, 19, 124, by norm_num⟩
private theorem exists_789 (hc : 789 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (789 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_790 (hc : 790 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (790 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_791 (hc : 791 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (791 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_792 (hc : 792 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (792 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_793 (hc : 793 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (793 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_794 (hc : 794 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (794 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_795 (hc : 795 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (795 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_796 (hc : 796 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (796 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_797 (hc : 797 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (797 : ℤ) + 2 := by
  exact ⟨2, 41, 119, by norm_num⟩
private theorem exists_798 (hc : 798 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (798 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_799 (hc : 799 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (799 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_800 (hc : 800 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (800 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_801 (hc : 801 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (801 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_802 (hc : 802 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (802 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_803 (hc : 803 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (803 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_804 (hc : 804 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (804 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_805 (hc : 805 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (805 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_806 (hc : 806 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (806 : ℤ) + 2 := by
  exact ⟨1, 44, 119, by norm_num⟩
private theorem exists_807 (hc : 807 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (807 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_808 (hc : 808 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (808 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_809 (hc : 809 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (809 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_810 (hc : 810 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (810 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_811 (hc : 811 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (811 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_812 (hc : 812 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (812 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_813 (hc : 813 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (813 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_814 (hc : 814 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (814 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_815 (hc : 815 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (815 : ℤ) + 2 := by
  exact ⟨1, 46, 119, by norm_num⟩
private theorem exists_816 (hc : 816 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (816 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_817 (hc : 817 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (817 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_818 (hc : 818 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (818 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_819 (hc : 819 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (819 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_820 (hc : 820 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (820 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_821 (hc : 821 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (821 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_822 (hc : 822 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (822 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_823 (hc : 823 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (823 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_824 (hc : 824 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (824 : ℤ) + 2 := by
  exact ⟨5, 49, 116, by norm_num⟩
private theorem exists_825 (hc : 825 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (825 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_826 (hc : 826 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (826 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_827 (hc : 827 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (827 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_828 (hc : 828 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (828 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_829 (hc : 829 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (829 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_830 (hc : 830 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (830 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_831 (hc : 831 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (831 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_832 (hc : 832 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (832 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_833 (hc : 833 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (833 : ℤ) + 2 := by
  exact ⟨2, 49, 119, by norm_num⟩
private theorem exists_834 (hc : 834 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (834 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_835 (hc : 835 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (835 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_836 (hc : 836 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (836 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_837 (hc : 837 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (837 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_838 (hc : 838 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (838 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_839 (hc : 839 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (839 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_840 (hc : 840 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (840 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_841 (hc : 841 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (841 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_842 (hc : 842 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (842 : ℤ) + 2 := by
  exact ⟨4, 79, 101, by norm_num⟩
private theorem exists_843 (hc : 843 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (843 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_844 (hc : 844 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (844 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_845 (hc : 845 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (845 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_846 (hc : 846 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (846 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_847 (hc : 847 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (847 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_848 (hc : 848 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (848 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_849 (hc : 849 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (849 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_850 (hc : 850 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (850 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_851 (hc : 851 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (851 : ℤ) + 2 := by
  exact ⟨2, 71, 109, by norm_num⟩
private theorem exists_852 (hc : 852 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (852 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_853 (hc : 853 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (853 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_854 (hc : 854 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (854 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_855 (hc : 855 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (855 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_856 (hc : 856 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (856 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_857 (hc : 857 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (857 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_858 (hc : 858 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (858 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_859 (hc : 859 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (859 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_860 (hc : 860 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (860 : ℤ) + 2 := by
  exact ⟨1, 4, 131, by norm_num⟩
private theorem exists_861 (hc : 861 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (861 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_862 (hc : 862 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (862 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_863 (hc : 863 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (863 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_864 (hc : 864 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (864 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_865 (hc : 865 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (865 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_866 (hc : 866 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (866 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_867 (hc : 867 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (867 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_868 (hc : 868 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (868 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_869 (hc : 869 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (869 : ℤ) + 2 := by
  exact ⟨1, 14, 131, by norm_num⟩
private theorem exists_870 (hc : 870 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (870 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_871 (hc : 871 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (871 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_872 (hc : 872 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (872 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_873 (hc : 873 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (873 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_874 (hc : 874 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (874 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_875 (hc : 875 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (875 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_876 (hc : 876 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (876 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_877 (hc : 877 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (877 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_878 (hc : 878 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (878 : ℤ) + 2 := by
  exact ⟨4, 1, 131, by norm_num⟩
private theorem exists_879 (hc : 879 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (879 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_880 (hc : 880 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (880 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_881 (hc : 881 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (881 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_882 (hc : 882 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (882 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_883 (hc : 883 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (883 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_884 (hc : 884 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (884 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_885 (hc : 885 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (885 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_886 (hc : 886 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (886 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_887 (hc : 887 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (887 : ℤ) + 2 := by
  exact ⟨2, 59, 119, by norm_num⟩
private theorem exists_888 (hc : 888 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (888 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_889 (hc : 889 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (889 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_890 (hc : 890 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (890 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_891 (hc : 891 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (891 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_892 (hc : 892 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (892 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_893 (hc : 893 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (893 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_894 (hc : 894 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (894 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_895 (hc : 895 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (895 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_896 (hc : 896 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (896 : ℤ) + 2 := by
  exact ⟨4, 19, 131, by norm_num⟩
private theorem exists_897 (hc : 897 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (897 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_898 (hc : 898 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (898 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_899 (hc : 899 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (899 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_900 (hc : 900 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (900 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_901 (hc : 901 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (901 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_902 (hc : 902 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (902 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_903 (hc : 903 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (903 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_904 (hc : 904 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (904 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_905 (hc : 905 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (905 : ℤ) + 2 := by
  exact ⟨1, 11, 134, by norm_num⟩
private theorem exists_906 (hc : 906 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (906 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_907 (hc : 907 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (907 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_908 (hc : 908 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (908 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_909 (hc : 909 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (909 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_910 (hc : 910 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (910 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_911 (hc : 911 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (911 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_912 (hc : 912 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (912 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_913 (hc : 913 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (913 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_914 (hc : 914 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (914 : ℤ) + 2 := by
  exact ⟨1, 64, 119, by norm_num⟩
private theorem exists_915 (hc : 915 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (915 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_916 (hc : 916 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (916 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_917 (hc : 917 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (917 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_918 (hc : 918 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (918 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_919 (hc : 919 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (919 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_920 (hc : 920 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (920 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_921 (hc : 921 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (921 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_922 (hc : 922 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (922 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_923 (hc : 923 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (923 : ℤ) + 2 := by
  exact ⟨2, 61, 121, by norm_num⟩
private theorem exists_924 (hc : 924 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (924 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_925 (hc : 925 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (925 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_926 (hc : 926 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (926 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_927 (hc : 927 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (927 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_928 (hc : 928 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (928 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_929 (hc : 929 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (929 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_930 (hc : 930 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (930 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_931 (hc : 931 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (931 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_932 (hc : 932 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (932 : ℤ) + 2 := by
  exact ⟨1, 11, 136, by norm_num⟩
private theorem exists_933 (hc : 933 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (933 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_934 (hc : 934 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (934 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_935 (hc : 935 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (935 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_936 (hc : 936 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (936 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_937 (hc : 937 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (937 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_938 (hc : 938 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (938 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_939 (hc : 939 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (939 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_940 (hc : 940 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (940 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_941 (hc : 941 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (941 : ℤ) + 2 := by
  exact ⟨1, 29, 134, by norm_num⟩
private theorem exists_942 (hc : 942 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (942 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_943 (hc : 943 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (943 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_944 (hc : 944 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (944 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_945 (hc : 945 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (945 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_946 (hc : 946 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (946 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_947 (hc : 947 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (947 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_948 (hc : 948 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (948 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_949 (hc : 949 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (949 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_950 (hc : 950 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (950 : ℤ) + 2 := by
  exact ⟨7, 49, 124, by norm_num⟩
private theorem exists_951 (hc : 951 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (951 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_952 (hc : 952 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (952 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_953 (hc : 953 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (953 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_954 (hc : 954 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (954 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_955 (hc : 955 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (955 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_956 (hc : 956 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (956 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_957 (hc : 957 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (957 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_958 (hc : 958 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (958 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_959 (hc : 959 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (959 : ℤ) + 2 := by
  exact ⟨1, 89, 106, by norm_num⟩
private theorem exists_960 (hc : 960 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (960 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_961 (hc : 961 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (961 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_962 (hc : 962 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (962 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_963 (hc : 963 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (963 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_964 (hc : 964 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (964 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_965 (hc : 965 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (965 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_966 (hc : 966 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (966 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_967 (hc : 967 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (967 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_968 (hc : 968 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (968 : ℤ) + 2 := by
  exact ⟨1, 4, 139, by norm_num⟩
private theorem exists_969 (hc : 969 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (969 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_970 (hc : 970 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (970 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_971 (hc : 971 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (971 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_972 (hc : 972 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (972 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_973 (hc : 973 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (973 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_974 (hc : 974 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (974 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_975 (hc : 975 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (975 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_976 (hc : 976 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (976 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_977 (hc : 977 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (977 : ℤ) + 2 := by
  exact ⟨1, 14, 139, by norm_num⟩
private theorem exists_978 (hc : 978 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (978 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_979 (hc : 979 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (979 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_980 (hc : 980 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (980 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_981 (hc : 981 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (981 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_982 (hc : 982 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (982 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_983 (hc : 983 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (983 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_984 (hc : 984 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (984 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_985 (hc : 985 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (985 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_986 (hc : 986 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (986 : ℤ) + 2 := by
  exact ⟨1, 79, 116, by norm_num⟩
private theorem exists_987 (hc : 987 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (987 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_988 (hc : 988 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (988 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_989 (hc : 989 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (989 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_990 (hc : 990 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (990 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_991 (hc : 991 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (991 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_992 (hc : 992 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (992 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_993 (hc : 993 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (993 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_994 (hc : 994 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (994 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_995 (hc : 995 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (995 : ℤ) + 2 := by
  exact ⟨2, 89, 109, by norm_num⟩
private theorem exists_996 (hc : 996 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (996 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_997 (hc : 997 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (997 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_998 (hc : 998 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (998 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_999 (hc : 999 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (999 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1000 (hc : 1000 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1000 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1001 (hc : 1001 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1001 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1002 (hc : 1002 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1002 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1003 (hc : 1003 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1003 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1004 (hc : 1004 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1004 : ℤ) + 2 := by
  exact ⟨4, 19, 139, by norm_num⟩
private theorem exists_1005 (hc : 1005 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1005 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1006 (hc : 1006 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1006 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1007 (hc : 1007 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1007 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1008 (hc : 1008 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1008 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1009 (hc : 1009 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1009 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1010 (hc : 1010 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1010 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1011 (hc : 1011 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1011 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1012 (hc : 1012 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1012 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1013 (hc : 1013 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1013 : ℤ) + 2 := by
  exact ⟨2, 29, 139, by norm_num⟩
private theorem exists_1014 (hc : 1014 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1014 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1015 (hc : 1015 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1015 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1016 (hc : 1016 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1016 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1017 (hc : 1017 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1017 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1018 (hc : 1018 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1018 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1019 (hc : 1019 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1019 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1020 (hc : 1020 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1020 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1021 (hc : 1021 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1021 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1022 (hc : 1022 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1022 : ℤ) + 2 := by
  exact ⟨1, 71, 124, by norm_num⟩
private theorem exists_1023 (hc : 1023 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1023 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1024 (hc : 1024 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1024 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1025 (hc : 1025 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1025 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1026 (hc : 1026 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1026 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1027 (hc : 1027 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1027 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1028 (hc : 1028 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1028 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1029 (hc : 1029 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1029 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1030 (hc : 1030 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1030 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1031 (hc : 1031 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1031 : ℤ) + 2 := by
  exact ⟨5, 26, 139, by norm_num⟩
private theorem exists_1032 (hc : 1032 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1032 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1033 (hc : 1033 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1033 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1034 (hc : 1034 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1034 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1035 (hc : 1035 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1035 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1036 (hc : 1036 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1036 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1037 (hc : 1037 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1037 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1038 (hc : 1038 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1038 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1039 (hc : 1039 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1039 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1040 (hc : 1040 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1040 : ℤ) + 2 := by
  exact ⟨4, 79, 119, by norm_num⟩
private theorem exists_1041 (hc : 1041 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1041 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1042 (hc : 1042 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1042 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1043 (hc : 1043 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1043 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1044 (hc : 1044 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1044 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1045 (hc : 1045 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1045 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1046 (hc : 1046 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1046 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1047 (hc : 1047 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1047 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1048 (hc : 1048 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1048 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1049 (hc : 1049 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1049 : ℤ) + 2 := by
  exact ⟨2, 61, 131, by norm_num⟩
private theorem exists_1050 (hc : 1050 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1050 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1051 (hc : 1051 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1051 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1052 (hc : 1052 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1052 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1053 (hc : 1053 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1053 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1054 (hc : 1054 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1054 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1055 (hc : 1055 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1055 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1056 (hc : 1056 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1056 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1057 (hc : 1057 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1057 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1058 (hc : 1058 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1058 : ℤ) + 2 := by
  exact ⟨7, 76, 119, by norm_num⟩
private theorem exists_1059 (hc : 1059 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1059 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1060 (hc : 1060 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1060 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1061 (hc : 1061 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1061 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1062 (hc : 1062 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1062 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1063 (hc : 1063 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1063 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1064 (hc : 1064 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1064 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1065 (hc : 1065 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1065 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1066 (hc : 1066 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1066 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1067 (hc : 1067 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1067 : ℤ) + 2 := by
  exact ⟨1, 1, 146, by norm_num⟩
private theorem exists_1068 (hc : 1068 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1068 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1069 (hc : 1069 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1069 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1070 (hc : 1070 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1070 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1071 (hc : 1071 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1071 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1072 (hc : 1072 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1072 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1073 (hc : 1073 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1073 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1074 (hc : 1074 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1074 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1075 (hc : 1075 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1075 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1076 (hc : 1076 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1076 : ℤ) + 2 := by
  exact ⟨5, 49, 136, by norm_num⟩
private theorem exists_1077 (hc : 1077 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1077 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1078 (hc : 1078 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1078 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1079 (hc : 1079 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1079 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1080 (hc : 1080 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1080 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1081 (hc : 1081 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1081 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1082 (hc : 1082 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1082 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1083 (hc : 1083 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1083 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1084 (hc : 1084 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1084 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1085 (hc : 1085 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1085 : ℤ) + 2 := by
  exact ⟨1, 19, 146, by norm_num⟩
private theorem exists_1086 (hc : 1086 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1086 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1087 (hc : 1087 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1087 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1088 (hc : 1088 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1088 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1089 (hc : 1089 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1089 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1090 (hc : 1090 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1090 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1091 (hc : 1091 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1091 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1092 (hc : 1092 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1092 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1093 (hc : 1093 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1093 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1094 (hc : 1094 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1094 : ℤ) + 2 := by
  exact ⟨5, 44, 139, by norm_num⟩
private theorem exists_1095 (hc : 1095 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1095 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1096 (hc : 1096 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1096 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1097 (hc : 1097 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1097 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1098 (hc : 1098 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1098 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1099 (hc : 1099 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1099 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1100 (hc : 1100 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1100 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1101 (hc : 1101 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1101 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1102 (hc : 1102 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1102 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1103 (hc : 1103 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1103 : ℤ) + 2 := by
  exact ⟨1, 86, 121, by norm_num⟩
private theorem exists_1104 (hc : 1104 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1104 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1105 (hc : 1105 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1105 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1106 (hc : 1106 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1106 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1107 (hc : 1107 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1107 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1108 (hc : 1108 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1108 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1109 (hc : 1109 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1109 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1110 (hc : 1110 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1110 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1111 (hc : 1111 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1111 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1112 (hc : 1112 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1112 : ℤ) + 2 := by
  exact ⟨1, 4, 149, by norm_num⟩
private theorem exists_1113 (hc : 1113 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1113 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1114 (hc : 1114 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1114 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1115 (hc : 1115 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1115 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1116 (hc : 1116 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1116 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1117 (hc : 1117 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1117 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1118 (hc : 1118 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1118 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1119 (hc : 1119 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1119 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1120 (hc : 1120 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1120 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1121 (hc : 1121 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1121 : ℤ) + 2 := by
  exact ⟨1, 14, 149, by norm_num⟩
private theorem exists_1122 (hc : 1122 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1122 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1123 (hc : 1123 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1123 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1124 (hc : 1124 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1124 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1125 (hc : 1125 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1125 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1126 (hc : 1126 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1126 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1127 (hc : 1127 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1127 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1128 (hc : 1128 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1128 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1129 (hc : 1129 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1129 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1130 (hc : 1130 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1130 : ℤ) + 2 := by
  exact ⟨4, 1, 149, by norm_num⟩
private theorem exists_1131 (hc : 1131 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1131 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1132 (hc : 1132 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1132 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1133 (hc : 1133 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1133 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1134 (hc : 1134 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1134 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1135 (hc : 1135 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1135 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1136 (hc : 1136 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1136 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1137 (hc : 1137 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1137 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1138 (hc : 1138 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1138 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1139 (hc : 1139 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1139 : ℤ) + 2 := by
  exact ⟨5, 29, 146, by norm_num⟩
private theorem exists_1140 (hc : 1140 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1140 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1141 (hc : 1141 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1141 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1142 (hc : 1142 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1142 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1143 (hc : 1143 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1143 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1144 (hc : 1144 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1144 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1145 (hc : 1145 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1145 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1146 (hc : 1146 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1146 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1147 (hc : 1147 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1147 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1148 (hc : 1148 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1148 : ℤ) + 2 := by
  exact ⟨1, 76, 131, by norm_num⟩
private theorem exists_1149 (hc : 1149 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1149 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1150 (hc : 1150 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1150 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1151 (hc : 1151 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1151 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1152 (hc : 1152 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1152 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1153 (hc : 1153 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1153 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1154 (hc : 1154 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1154 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1155 (hc : 1155 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1155 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1156 (hc : 1156 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1156 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1157 (hc : 1157 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1157 : ℤ) + 2 := by
  exact ⟨1, 106, 109, by norm_num⟩
private theorem exists_1158 (hc : 1158 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1158 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1159 (hc : 1159 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1159 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1160 (hc : 1160 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1160 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1161 (hc : 1161 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1161 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1162 (hc : 1162 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1162 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1163 (hc : 1163 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1163 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1164 (hc : 1164 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1164 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1165 (hc : 1165 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1165 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1166 (hc : 1166 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1166 : ℤ) + 2 := by
  exact ⟨1, 89, 124, by norm_num⟩
private theorem exists_1167 (hc : 1167 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1167 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1168 (hc : 1168 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1168 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1169 (hc : 1169 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1169 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1170 (hc : 1170 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1170 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1171 (hc : 1171 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1171 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1172 (hc : 1172 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1172 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1173 (hc : 1173 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1173 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1174 (hc : 1174 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1174 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1175 (hc : 1175 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1175 : ℤ) + 2 := by
  exact ⟨1, 26, 151, by norm_num⟩
private theorem exists_1176 (hc : 1176 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1176 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1177 (hc : 1177 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1177 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1178 (hc : 1178 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1178 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1179 (hc : 1179 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1179 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1180 (hc : 1180 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1180 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1181 (hc : 1181 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1181 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1182 (hc : 1182 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1182 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1183 (hc : 1183 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1183 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1184 (hc : 1184 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1184 : ℤ) + 2 := by
  exact ⟨1, 91, 124, by norm_num⟩
private theorem exists_1185 (hc : 1185 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1185 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1186 (hc : 1186 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1186 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1187 (hc : 1187 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1187 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1188 (hc : 1188 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1188 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1189 (hc : 1189 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1189 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1190 (hc : 1190 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1190 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1191 (hc : 1191 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1191 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1192 (hc : 1192 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1192 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1193 (hc : 1193 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1193 : ℤ) + 2 := by
  exact ⟨1, 11, 154, by norm_num⟩
private theorem exists_1194 (hc : 1194 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1194 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1195 (hc : 1195 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1195 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1196 (hc : 1196 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1196 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1197 (hc : 1197 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1197 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1198 (hc : 1198 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1198 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1199 (hc : 1199 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1199 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1200 (hc : 1200 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1200 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1201 (hc : 1201 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1201 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1202 (hc : 1202 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1202 : ℤ) + 2 := by
  exact ⟨4, 29, 151, by norm_num⟩
private theorem exists_1203 (hc : 1203 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1203 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1204 (hc : 1204 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1204 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1205 (hc : 1205 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1205 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1206 (hc : 1206 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1206 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1207 (hc : 1207 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1207 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1208 (hc : 1208 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1208 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1209 (hc : 1209 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1209 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1210 (hc : 1210 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1210 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1211 (hc : 1211 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1211 : ℤ) + 2 := by
  exact ⟨1, 79, 134, by norm_num⟩
private theorem exists_1212 (hc : 1212 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1212 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1213 (hc : 1213 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1213 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1214 (hc : 1214 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1214 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1215 (hc : 1215 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1215 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1216 (hc : 1216 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1216 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1217 (hc : 1217 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1217 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1218 (hc : 1218 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1218 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1219 (hc : 1219 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1219 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1220 (hc : 1220 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1220 : ℤ) + 2 := by
  exact ⟨8, 1, 151, by norm_num⟩
private theorem exists_1221 (hc : 1221 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1221 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1222 (hc : 1222 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1222 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1223 (hc : 1223 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1223 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1224 (hc : 1224 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1224 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1225 (hc : 1225 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1225 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1226 (hc : 1226 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1226 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1227 (hc : 1227 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1227 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1228 (hc : 1228 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1228 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1229 (hc : 1229 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1229 : ℤ) + 2 := by
  exact ⟨1, 29, 154, by norm_num⟩
private theorem exists_1230 (hc : 1230 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1230 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1231 (hc : 1231 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1231 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1232 (hc : 1232 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1232 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1233 (hc : 1233 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1233 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1234 (hc : 1234 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1234 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1235 (hc : 1235 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1235 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1236 (hc : 1236 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1236 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1237 (hc : 1237 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1237 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1238 (hc : 1238 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1238 : ℤ) + 2 := by
  exact ⟨1, 44, 151, by norm_num⟩
private theorem exists_1239 (hc : 1239 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1239 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1240 (hc : 1240 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1240 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1241 (hc : 1241 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1241 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1242 (hc : 1242 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1242 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1243 (hc : 1243 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1243 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1244 (hc : 1244 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1244 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1245 (hc : 1245 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1245 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1246 (hc : 1246 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1246 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1247 (hc : 1247 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1247 : ℤ) + 2 := by
  exact ⟨1, 46, 151, by norm_num⟩
private theorem exists_1248 (hc : 1248 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1248 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1249 (hc : 1249 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1249 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1250 (hc : 1250 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1250 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1251 (hc : 1251 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1251 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1252 (hc : 1252 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1252 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1253 (hc : 1253 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1253 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1254 (hc : 1254 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1254 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1255 (hc : 1255 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1255 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1256 (hc : 1256 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1256 : ℤ) + 2 := by
  exact ⟨1, 76, 139, by norm_num⟩
private theorem exists_1257 (hc : 1257 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1257 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1258 (hc : 1258 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1258 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1259 (hc : 1259 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1259 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1260 (hc : 1260 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1260 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1261 (hc : 1261 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1261 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1262 (hc : 1262 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1262 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1263 (hc : 1263 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1263 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1264 (hc : 1264 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1264 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1265 (hc : 1265 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1265 : ℤ) + 2 := by
  exact ⟨2, 49, 151, by norm_num⟩
private theorem exists_1266 (hc : 1266 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1266 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1267 (hc : 1267 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1267 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1268 (hc : 1268 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1268 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1269 (hc : 1269 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1269 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1270 (hc : 1270 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1270 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1271 (hc : 1271 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1271 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1272 (hc : 1272 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1272 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1273 (hc : 1273 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1273 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1274 (hc : 1274 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1274 : ℤ) + 2 := by
  exact ⟨1, 104, 121, by norm_num⟩
private theorem exists_1275 (hc : 1275 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1275 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1276 (hc : 1276 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1276 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1277 (hc : 1277 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1277 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1278 (hc : 1278 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1278 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1279 (hc : 1279 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1279 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1280 (hc : 1280 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1280 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1281 (hc : 1281 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1281 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1282 (hc : 1282 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1282 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1283 (hc : 1283 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1283 : ℤ) + 2 := by
  exact ⟨2, 79, 139, by norm_num⟩
private theorem exists_1284 (hc : 1284 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1284 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1285 (hc : 1285 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1285 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1286 (hc : 1286 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1286 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1287 (hc : 1287 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1287 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1288 (hc : 1288 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1288 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1289 (hc : 1289 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1289 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1290 (hc : 1290 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1290 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1291 (hc : 1291 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1291 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1292 (hc : 1292 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1292 : ℤ) + 2 := by
  exact ⟨4, 91, 131, by norm_num⟩
private theorem exists_1293 (hc : 1293 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1293 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1294 (hc : 1294 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1294 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1295 (hc : 1295 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1295 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1296 (hc : 1296 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1296 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1297 (hc : 1297 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1297 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1298 (hc : 1298 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1298 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1299 (hc : 1299 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1299 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1300 (hc : 1300 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1300 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1301 (hc : 1301 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1301 : ℤ) + 2 := by
  exact ⟨1, 94, 131, by norm_num⟩
private theorem exists_1302 (hc : 1302 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1302 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1303 (hc : 1303 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1303 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1304 (hc : 1304 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1304 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1305 (hc : 1305 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1305 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1306 (hc : 1306 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1306 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1307 (hc : 1307 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1307 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1308 (hc : 1308 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1308 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1309 (hc : 1309 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1309 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1310 (hc : 1310 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1310 : ℤ) + 2 := by
  exact ⟨1, 16, 161, by norm_num⟩
private theorem exists_1311 (hc : 1311 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1311 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1312 (hc : 1312 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1312 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1313 (hc : 1313 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1313 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1314 (hc : 1314 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1314 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1315 (hc : 1315 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1315 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1316 (hc : 1316 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1316 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1317 (hc : 1317 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1317 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1318 (hc : 1318 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1318 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1319 (hc : 1319 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1319 : ℤ) + 2 := by
  exact ⟨1, 71, 146, by norm_num⟩
private theorem exists_1320 (hc : 1320 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1320 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1321 (hc : 1321 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1321 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1322 (hc : 1322 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1322 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1323 (hc : 1323 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1323 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1324 (hc : 1324 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1324 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1325 (hc : 1325 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1325 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1326 (hc : 1326 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1326 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1327 (hc : 1327 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1327 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1328 (hc : 1328 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1328 : ℤ) + 2 := by
  exact ⟨5, 4, 161, by norm_num⟩
private theorem exists_1329 (hc : 1329 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1329 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1330 (hc : 1330 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1330 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1331 (hc : 1331 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1331 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1332 (hc : 1332 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1332 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1333 (hc : 1333 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1333 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1334 (hc : 1334 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1334 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1335 (hc : 1335 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1335 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1336 (hc : 1336 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1336 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1337 (hc : 1337 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1337 : ℤ) + 2 := by
  exact ⟨1, 86, 139, by norm_num⟩
private theorem exists_1338 (hc : 1338 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1338 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1339 (hc : 1339 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1339 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1340 (hc : 1340 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1340 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1341 (hc : 1341 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1341 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1342 (hc : 1342 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1342 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1343 (hc : 1343 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1343 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1344 (hc : 1344 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1344 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1345 (hc : 1345 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1345 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1346 (hc : 1346 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1346 : ℤ) + 2 := by
  exact ⟨1, 1, 164, by norm_num⟩
private theorem exists_1347 (hc : 1347 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1347 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1348 (hc : 1348 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1348 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1349 (hc : 1349 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1349 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1350 (hc : 1350 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1350 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1351 (hc : 1351 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1351 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1352 (hc : 1352 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1352 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1353 (hc : 1353 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1353 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1354 (hc : 1354 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1354 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1355 (hc : 1355 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1355 : ℤ) + 2 := by
  exact ⟨1, 34, 161, by norm_num⟩
private theorem exists_1356 (hc : 1356 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1356 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1357 (hc : 1357 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1357 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1358 (hc : 1358 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1358 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1359 (hc : 1359 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1359 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1360 (hc : 1360 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1360 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1361 (hc : 1361 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1361 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1362 (hc : 1362 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1362 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1363 (hc : 1363 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1363 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1364 (hc : 1364 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1364 : ℤ) + 2 := by
  exact ⟨1, 19, 164, by norm_num⟩
private theorem exists_1365 (hc : 1365 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1365 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1366 (hc : 1366 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1366 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1367 (hc : 1367 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1367 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1368 (hc : 1368 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1368 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1369 (hc : 1369 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1369 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1370 (hc : 1370 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1370 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1371 (hc : 1371 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1371 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1372 (hc : 1372 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1372 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1373 (hc : 1373 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1373 : ℤ) + 2 := by
  exact ⟨1, 61, 154, by norm_num⟩
private theorem exists_1374 (hc : 1374 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1374 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1375 (hc : 1375 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1375 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1376 (hc : 1376 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1376 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1377 (hc : 1377 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1377 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1378 (hc : 1378 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1378 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1379 (hc : 1379 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1379 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1380 (hc : 1380 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1380 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1381 (hc : 1381 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1381 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1382 (hc : 1382 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1382 : ℤ) + 2 := by
  exact ⟨1, 116, 119, by norm_num⟩
private theorem exists_1383 (hc : 1383 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1383 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1384 (hc : 1384 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1384 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1385 (hc : 1385 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1385 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1386 (hc : 1386 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1386 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1387 (hc : 1387 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1387 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1388 (hc : 1388 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1388 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1389 (hc : 1389 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1389 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1390 (hc : 1390 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1390 : ℤ) + 2 := by
  exact absurd hc (by decide)
private theorem exists_1391 (hc : 1391 % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (1391 : ℤ) + 2 := by
  exact ⟨5, 59, 154, by norm_num⟩
private theorem exists_block_0_24 (n : ℕ) (hlo : 0 ≤ n) (hhi : n ≤ 24) (hc : n % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (n : ℤ) + 2 := by
  interval_cases n
  · exact exists_0 hc
  · exact exists_1 hc
  · exact exists_2 hc
  · exact exists_3 hc
  · exact exists_4 hc
  · exact exists_5 hc
  · exact exists_6 hc
  · exact exists_7 hc
  · exact exists_8 hc
  · exact exists_9 hc
  · exact exists_10 hc
  · exact exists_11 hc
  · exact exists_12 hc
  · exact exists_13 hc
  · exact exists_14 hc
  · exact exists_15 hc
  · exact exists_16 hc
  · exact exists_17 hc
  · exact exists_18 hc
  · exact exists_19 hc
  · exact exists_20 hc
  · exact exists_21 hc
  · exact exists_22 hc
  · exact exists_23 hc
  · exact exists_24 hc
private theorem exists_block_25_49 (n : ℕ) (hlo : 25 ≤ n) (hhi : n ≤ 49) (hc : n % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (n : ℤ) + 2 := by
  interval_cases n
  · exact exists_25 hc
  · exact exists_26 hc
  · exact exists_27 hc
  · exact exists_28 hc
  · exact exists_29 hc
  · exact exists_30 hc
  · exact exists_31 hc
  · exact exists_32 hc
  · exact exists_33 hc
  · exact exists_34 hc
  · exact exists_35 hc
  · exact exists_36 hc
  · exact exists_37 hc
  · exact exists_38 hc
  · exact exists_39 hc
  · exact exists_40 hc
  · exact exists_41 hc
  · exact exists_42 hc
  · exact exists_43 hc
  · exact exists_44 hc
  · exact exists_45 hc
  · exact exists_46 hc
  · exact exists_47 hc
  · exact exists_48 hc
  · exact exists_49 hc
private theorem exists_block_50_74 (n : ℕ) (hlo : 50 ≤ n) (hhi : n ≤ 74) (hc : n % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (n : ℤ) + 2 := by
  interval_cases n
  · exact exists_50 hc
  · exact exists_51 hc
  · exact exists_52 hc
  · exact exists_53 hc
  · exact exists_54 hc
  · exact exists_55 hc
  · exact exists_56 hc
  · exact exists_57 hc
  · exact exists_58 hc
  · exact exists_59 hc
  · exact exists_60 hc
  · exact exists_61 hc
  · exact exists_62 hc
  · exact exists_63 hc
  · exact exists_64 hc
  · exact exists_65 hc
  · exact exists_66 hc
  · exact exists_67 hc
  · exact exists_68 hc
  · exact exists_69 hc
  · exact exists_70 hc
  · exact exists_71 hc
  · exact exists_72 hc
  · exact exists_73 hc
  · exact exists_74 hc
private theorem exists_block_75_99 (n : ℕ) (hlo : 75 ≤ n) (hhi : n ≤ 99) (hc : n % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (n : ℤ) + 2 := by
  interval_cases n
  · exact exists_75 hc
  · exact exists_76 hc
  · exact exists_77 hc
  · exact exists_78 hc
  · exact exists_79 hc
  · exact exists_80 hc
  · exact exists_81 hc
  · exact exists_82 hc
  · exact exists_83 hc
  · exact exists_84 hc
  · exact exists_85 hc
  · exact exists_86 hc
  · exact exists_87 hc
  · exact exists_88 hc
  · exact exists_89 hc
  · exact exists_90 hc
  · exact exists_91 hc
  · exact exists_92 hc
  · exact exists_93 hc
  · exact exists_94 hc
  · exact exists_95 hc
  · exact exists_96 hc
  · exact exists_97 hc
  · exact exists_98 hc
  · exact exists_99 hc
private theorem exists_block_100_124 (n : ℕ) (hlo : 100 ≤ n) (hhi : n ≤ 124) (hc : n % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (n : ℤ) + 2 := by
  interval_cases n
  · exact exists_100 hc
  · exact exists_101 hc
  · exact exists_102 hc
  · exact exists_103 hc
  · exact exists_104 hc
  · exact exists_105 hc
  · exact exists_106 hc
  · exact exists_107 hc
  · exact exists_108 hc
  · exact exists_109 hc
  · exact exists_110 hc
  · exact exists_111 hc
  · exact exists_112 hc
  · exact exists_113 hc
  · exact exists_114 hc
  · exact exists_115 hc
  · exact exists_116 hc
  · exact exists_117 hc
  · exact exists_118 hc
  · exact exists_119 hc
  · exact exists_120 hc
  · exact exists_121 hc
  · exact exists_122 hc
  · exact exists_123 hc
  · exact exists_124 hc
private theorem exists_block_125_149 (n : ℕ) (hlo : 125 ≤ n) (hhi : n ≤ 149) (hc : n % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (n : ℤ) + 2 := by
  interval_cases n
  · exact exists_125 hc
  · exact exists_126 hc
  · exact exists_127 hc
  · exact exists_128 hc
  · exact exists_129 hc
  · exact exists_130 hc
  · exact exists_131 hc
  · exact exists_132 hc
  · exact exists_133 hc
  · exact exists_134 hc
  · exact exists_135 hc
  · exact exists_136 hc
  · exact exists_137 hc
  · exact exists_138 hc
  · exact exists_139 hc
  · exact exists_140 hc
  · exact exists_141 hc
  · exact exists_142 hc
  · exact exists_143 hc
  · exact exists_144 hc
  · exact exists_145 hc
  · exact exists_146 hc
  · exact exists_147 hc
  · exact exists_148 hc
  · exact exists_149 hc
private theorem exists_block_150_174 (n : ℕ) (hlo : 150 ≤ n) (hhi : n ≤ 174) (hc : n % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (n : ℤ) + 2 := by
  interval_cases n
  · exact exists_150 hc
  · exact exists_151 hc
  · exact exists_152 hc
  · exact exists_153 hc
  · exact exists_154 hc
  · exact exists_155 hc
  · exact exists_156 hc
  · exact exists_157 hc
  · exact exists_158 hc
  · exact exists_159 hc
  · exact exists_160 hc
  · exact exists_161 hc
  · exact exists_162 hc
  · exact exists_163 hc
  · exact exists_164 hc
  · exact exists_165 hc
  · exact exists_166 hc
  · exact exists_167 hc
  · exact exists_168 hc
  · exact exists_169 hc
  · exact exists_170 hc
  · exact exists_171 hc
  · exact exists_172 hc
  · exact exists_173 hc
  · exact exists_174 hc
private theorem exists_block_175_199 (n : ℕ) (hlo : 175 ≤ n) (hhi : n ≤ 199) (hc : n % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (n : ℤ) + 2 := by
  interval_cases n
  · exact exists_175 hc
  · exact exists_176 hc
  · exact exists_177 hc
  · exact exists_178 hc
  · exact exists_179 hc
  · exact exists_180 hc
  · exact exists_181 hc
  · exact exists_182 hc
  · exact exists_183 hc
  · exact exists_184 hc
  · exact exists_185 hc
  · exact exists_186 hc
  · exact exists_187 hc
  · exact exists_188 hc
  · exact exists_189 hc
  · exact exists_190 hc
  · exact exists_191 hc
  · exact exists_192 hc
  · exact exists_193 hc
  · exact exists_194 hc
  · exact exists_195 hc
  · exact exists_196 hc
  · exact exists_197 hc
  · exact exists_198 hc
  · exact exists_199 hc
private theorem exists_block_200_224 (n : ℕ) (hlo : 200 ≤ n) (hhi : n ≤ 224) (hc : n % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (n : ℤ) + 2 := by
  interval_cases n
  · exact exists_200 hc
  · exact exists_201 hc
  · exact exists_202 hc
  · exact exists_203 hc
  · exact exists_204 hc
  · exact exists_205 hc
  · exact exists_206 hc
  · exact exists_207 hc
  · exact exists_208 hc
  · exact exists_209 hc
  · exact exists_210 hc
  · exact exists_211 hc
  · exact exists_212 hc
  · exact exists_213 hc
  · exact exists_214 hc
  · exact exists_215 hc
  · exact exists_216 hc
  · exact exists_217 hc
  · exact exists_218 hc
  · exact exists_219 hc
  · exact exists_220 hc
  · exact exists_221 hc
  · exact exists_222 hc
  · exact exists_223 hc
  · exact exists_224 hc
private theorem exists_block_225_249 (n : ℕ) (hlo : 225 ≤ n) (hhi : n ≤ 249) (hc : n % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (n : ℤ) + 2 := by
  interval_cases n
  · exact exists_225 hc
  · exact exists_226 hc
  · exact exists_227 hc
  · exact exists_228 hc
  · exact exists_229 hc
  · exact exists_230 hc
  · exact exists_231 hc
  · exact exists_232 hc
  · exact exists_233 hc
  · exact exists_234 hc
  · exact exists_235 hc
  · exact exists_236 hc
  · exact exists_237 hc
  · exact exists_238 hc
  · exact exists_239 hc
  · exact exists_240 hc
  · exact exists_241 hc
  · exact exists_242 hc
  · exact exists_243 hc
  · exact exists_244 hc
  · exact exists_245 hc
  · exact exists_246 hc
  · exact exists_247 hc
  · exact exists_248 hc
  · exact exists_249 hc
private theorem exists_block_250_274 (n : ℕ) (hlo : 250 ≤ n) (hhi : n ≤ 274) (hc : n % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (n : ℤ) + 2 := by
  interval_cases n
  · exact exists_250 hc
  · exact exists_251 hc
  · exact exists_252 hc
  · exact exists_253 hc
  · exact exists_254 hc
  · exact exists_255 hc
  · exact exists_256 hc
  · exact exists_257 hc
  · exact exists_258 hc
  · exact exists_259 hc
  · exact exists_260 hc
  · exact exists_261 hc
  · exact exists_262 hc
  · exact exists_263 hc
  · exact exists_264 hc
  · exact exists_265 hc
  · exact exists_266 hc
  · exact exists_267 hc
  · exact exists_268 hc
  · exact exists_269 hc
  · exact exists_270 hc
  · exact exists_271 hc
  · exact exists_272 hc
  · exact exists_273 hc
  · exact exists_274 hc
private theorem exists_block_275_299 (n : ℕ) (hlo : 275 ≤ n) (hhi : n ≤ 299) (hc : n % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (n : ℤ) + 2 := by
  interval_cases n
  · exact exists_275 hc
  · exact exists_276 hc
  · exact exists_277 hc
  · exact exists_278 hc
  · exact exists_279 hc
  · exact exists_280 hc
  · exact exists_281 hc
  · exact exists_282 hc
  · exact exists_283 hc
  · exact exists_284 hc
  · exact exists_285 hc
  · exact exists_286 hc
  · exact exists_287 hc
  · exact exists_288 hc
  · exact exists_289 hc
  · exact exists_290 hc
  · exact exists_291 hc
  · exact exists_292 hc
  · exact exists_293 hc
  · exact exists_294 hc
  · exact exists_295 hc
  · exact exists_296 hc
  · exact exists_297 hc
  · exact exists_298 hc
  · exact exists_299 hc
private theorem exists_block_300_324 (n : ℕ) (hlo : 300 ≤ n) (hhi : n ≤ 324) (hc : n % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (n : ℤ) + 2 := by
  interval_cases n
  · exact exists_300 hc
  · exact exists_301 hc
  · exact exists_302 hc
  · exact exists_303 hc
  · exact exists_304 hc
  · exact exists_305 hc
  · exact exists_306 hc
  · exact exists_307 hc
  · exact exists_308 hc
  · exact exists_309 hc
  · exact exists_310 hc
  · exact exists_311 hc
  · exact exists_312 hc
  · exact exists_313 hc
  · exact exists_314 hc
  · exact exists_315 hc
  · exact exists_316 hc
  · exact exists_317 hc
  · exact exists_318 hc
  · exact exists_319 hc
  · exact exists_320 hc
  · exact exists_321 hc
  · exact exists_322 hc
  · exact exists_323 hc
  · exact exists_324 hc
private theorem exists_block_325_349 (n : ℕ) (hlo : 325 ≤ n) (hhi : n ≤ 349) (hc : n % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (n : ℤ) + 2 := by
  interval_cases n
  · exact exists_325 hc
  · exact exists_326 hc
  · exact exists_327 hc
  · exact exists_328 hc
  · exact exists_329 hc
  · exact exists_330 hc
  · exact exists_331 hc
  · exact exists_332 hc
  · exact exists_333 hc
  · exact exists_334 hc
  · exact exists_335 hc
  · exact exists_336 hc
  · exact exists_337 hc
  · exact exists_338 hc
  · exact exists_339 hc
  · exact exists_340 hc
  · exact exists_341 hc
  · exact exists_342 hc
  · exact exists_343 hc
  · exact exists_344 hc
  · exact exists_345 hc
  · exact exists_346 hc
  · exact exists_347 hc
  · exact exists_348 hc
  · exact exists_349 hc
private theorem exists_block_350_374 (n : ℕ) (hlo : 350 ≤ n) (hhi : n ≤ 374) (hc : n % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (n : ℤ) + 2 := by
  interval_cases n
  · exact exists_350 hc
  · exact exists_351 hc
  · exact exists_352 hc
  · exact exists_353 hc
  · exact exists_354 hc
  · exact exists_355 hc
  · exact exists_356 hc
  · exact exists_357 hc
  · exact exists_358 hc
  · exact exists_359 hc
  · exact exists_360 hc
  · exact exists_361 hc
  · exact exists_362 hc
  · exact exists_363 hc
  · exact exists_364 hc
  · exact exists_365 hc
  · exact exists_366 hc
  · exact exists_367 hc
  · exact exists_368 hc
  · exact exists_369 hc
  · exact exists_370 hc
  · exact exists_371 hc
  · exact exists_372 hc
  · exact exists_373 hc
  · exact exists_374 hc
private theorem exists_block_375_399 (n : ℕ) (hlo : 375 ≤ n) (hhi : n ≤ 399) (hc : n % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (n : ℤ) + 2 := by
  interval_cases n
  · exact exists_375 hc
  · exact exists_376 hc
  · exact exists_377 hc
  · exact exists_378 hc
  · exact exists_379 hc
  · exact exists_380 hc
  · exact exists_381 hc
  · exact exists_382 hc
  · exact exists_383 hc
  · exact exists_384 hc
  · exact exists_385 hc
  · exact exists_386 hc
  · exact exists_387 hc
  · exact exists_388 hc
  · exact exists_389 hc
  · exact exists_390 hc
  · exact exists_391 hc
  · exact exists_392 hc
  · exact exists_393 hc
  · exact exists_394 hc
  · exact exists_395 hc
  · exact exists_396 hc
  · exact exists_397 hc
  · exact exists_398 hc
  · exact exists_399 hc
private theorem exists_block_400_424 (n : ℕ) (hlo : 400 ≤ n) (hhi : n ≤ 424) (hc : n % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (n : ℤ) + 2 := by
  interval_cases n
  · exact exists_400 hc
  · exact exists_401 hc
  · exact exists_402 hc
  · exact exists_403 hc
  · exact exists_404 hc
  · exact exists_405 hc
  · exact exists_406 hc
  · exact exists_407 hc
  · exact exists_408 hc
  · exact exists_409 hc
  · exact exists_410 hc
  · exact exists_411 hc
  · exact exists_412 hc
  · exact exists_413 hc
  · exact exists_414 hc
  · exact exists_415 hc
  · exact exists_416 hc
  · exact exists_417 hc
  · exact exists_418 hc
  · exact exists_419 hc
  · exact exists_420 hc
  · exact exists_421 hc
  · exact exists_422 hc
  · exact exists_423 hc
  · exact exists_424 hc
private theorem exists_block_425_449 (n : ℕ) (hlo : 425 ≤ n) (hhi : n ≤ 449) (hc : n % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (n : ℤ) + 2 := by
  interval_cases n
  · exact exists_425 hc
  · exact exists_426 hc
  · exact exists_427 hc
  · exact exists_428 hc
  · exact exists_429 hc
  · exact exists_430 hc
  · exact exists_431 hc
  · exact exists_432 hc
  · exact exists_433 hc
  · exact exists_434 hc
  · exact exists_435 hc
  · exact exists_436 hc
  · exact exists_437 hc
  · exact exists_438 hc
  · exact exists_439 hc
  · exact exists_440 hc
  · exact exists_441 hc
  · exact exists_442 hc
  · exact exists_443 hc
  · exact exists_444 hc
  · exact exists_445 hc
  · exact exists_446 hc
  · exact exists_447 hc
  · exact exists_448 hc
  · exact exists_449 hc
private theorem exists_block_450_474 (n : ℕ) (hlo : 450 ≤ n) (hhi : n ≤ 474) (hc : n % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (n : ℤ) + 2 := by
  interval_cases n
  · exact exists_450 hc
  · exact exists_451 hc
  · exact exists_452 hc
  · exact exists_453 hc
  · exact exists_454 hc
  · exact exists_455 hc
  · exact exists_456 hc
  · exact exists_457 hc
  · exact exists_458 hc
  · exact exists_459 hc
  · exact exists_460 hc
  · exact exists_461 hc
  · exact exists_462 hc
  · exact exists_463 hc
  · exact exists_464 hc
  · exact exists_465 hc
  · exact exists_466 hc
  · exact exists_467 hc
  · exact exists_468 hc
  · exact exists_469 hc
  · exact exists_470 hc
  · exact exists_471 hc
  · exact exists_472 hc
  · exact exists_473 hc
  · exact exists_474 hc
private theorem exists_block_475_499 (n : ℕ) (hlo : 475 ≤ n) (hhi : n ≤ 499) (hc : n % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (n : ℤ) + 2 := by
  interval_cases n
  · exact exists_475 hc
  · exact exists_476 hc
  · exact exists_477 hc
  · exact exists_478 hc
  · exact exists_479 hc
  · exact exists_480 hc
  · exact exists_481 hc
  · exact exists_482 hc
  · exact exists_483 hc
  · exact exists_484 hc
  · exact exists_485 hc
  · exact exists_486 hc
  · exact exists_487 hc
  · exact exists_488 hc
  · exact exists_489 hc
  · exact exists_490 hc
  · exact exists_491 hc
  · exact exists_492 hc
  · exact exists_493 hc
  · exact exists_494 hc
  · exact exists_495 hc
  · exact exists_496 hc
  · exact exists_497 hc
  · exact exists_498 hc
  · exact exists_499 hc
private theorem exists_block_500_524 (n : ℕ) (hlo : 500 ≤ n) (hhi : n ≤ 524) (hc : n % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (n : ℤ) + 2 := by
  interval_cases n
  · exact exists_500 hc
  · exact exists_501 hc
  · exact exists_502 hc
  · exact exists_503 hc
  · exact exists_504 hc
  · exact exists_505 hc
  · exact exists_506 hc
  · exact exists_507 hc
  · exact exists_508 hc
  · exact exists_509 hc
  · exact exists_510 hc
  · exact exists_511 hc
  · exact exists_512 hc
  · exact exists_513 hc
  · exact exists_514 hc
  · exact exists_515 hc
  · exact exists_516 hc
  · exact exists_517 hc
  · exact exists_518 hc
  · exact exists_519 hc
  · exact exists_520 hc
  · exact exists_521 hc
  · exact exists_522 hc
  · exact exists_523 hc
  · exact exists_524 hc
private theorem exists_block_525_549 (n : ℕ) (hlo : 525 ≤ n) (hhi : n ≤ 549) (hc : n % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (n : ℤ) + 2 := by
  interval_cases n
  · exact exists_525 hc
  · exact exists_526 hc
  · exact exists_527 hc
  · exact exists_528 hc
  · exact exists_529 hc
  · exact exists_530 hc
  · exact exists_531 hc
  · exact exists_532 hc
  · exact exists_533 hc
  · exact exists_534 hc
  · exact exists_535 hc
  · exact exists_536 hc
  · exact exists_537 hc
  · exact exists_538 hc
  · exact exists_539 hc
  · exact exists_540 hc
  · exact exists_541 hc
  · exact exists_542 hc
  · exact exists_543 hc
  · exact exists_544 hc
  · exact exists_545 hc
  · exact exists_546 hc
  · exact exists_547 hc
  · exact exists_548 hc
  · exact exists_549 hc
private theorem exists_block_550_574 (n : ℕ) (hlo : 550 ≤ n) (hhi : n ≤ 574) (hc : n % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (n : ℤ) + 2 := by
  interval_cases n
  · exact exists_550 hc
  · exact exists_551 hc
  · exact exists_552 hc
  · exact exists_553 hc
  · exact exists_554 hc
  · exact exists_555 hc
  · exact exists_556 hc
  · exact exists_557 hc
  · exact exists_558 hc
  · exact exists_559 hc
  · exact exists_560 hc
  · exact exists_561 hc
  · exact exists_562 hc
  · exact exists_563 hc
  · exact exists_564 hc
  · exact exists_565 hc
  · exact exists_566 hc
  · exact exists_567 hc
  · exact exists_568 hc
  · exact exists_569 hc
  · exact exists_570 hc
  · exact exists_571 hc
  · exact exists_572 hc
  · exact exists_573 hc
  · exact exists_574 hc
private theorem exists_block_575_599 (n : ℕ) (hlo : 575 ≤ n) (hhi : n ≤ 599) (hc : n % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (n : ℤ) + 2 := by
  interval_cases n
  · exact exists_575 hc
  · exact exists_576 hc
  · exact exists_577 hc
  · exact exists_578 hc
  · exact exists_579 hc
  · exact exists_580 hc
  · exact exists_581 hc
  · exact exists_582 hc
  · exact exists_583 hc
  · exact exists_584 hc
  · exact exists_585 hc
  · exact exists_586 hc
  · exact exists_587 hc
  · exact exists_588 hc
  · exact exists_589 hc
  · exact exists_590 hc
  · exact exists_591 hc
  · exact exists_592 hc
  · exact exists_593 hc
  · exact exists_594 hc
  · exact exists_595 hc
  · exact exists_596 hc
  · exact exists_597 hc
  · exact exists_598 hc
  · exact exists_599 hc
private theorem exists_block_600_624 (n : ℕ) (hlo : 600 ≤ n) (hhi : n ≤ 624) (hc : n % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (n : ℤ) + 2 := by
  interval_cases n
  · exact exists_600 hc
  · exact exists_601 hc
  · exact exists_602 hc
  · exact exists_603 hc
  · exact exists_604 hc
  · exact exists_605 hc
  · exact exists_606 hc
  · exact exists_607 hc
  · exact exists_608 hc
  · exact exists_609 hc
  · exact exists_610 hc
  · exact exists_611 hc
  · exact exists_612 hc
  · exact exists_613 hc
  · exact exists_614 hc
  · exact exists_615 hc
  · exact exists_616 hc
  · exact exists_617 hc
  · exact exists_618 hc
  · exact exists_619 hc
  · exact exists_620 hc
  · exact exists_621 hc
  · exact exists_622 hc
  · exact exists_623 hc
  · exact exists_624 hc
private theorem exists_block_625_649 (n : ℕ) (hlo : 625 ≤ n) (hhi : n ≤ 649) (hc : n % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (n : ℤ) + 2 := by
  interval_cases n
  · exact exists_625 hc
  · exact exists_626 hc
  · exact exists_627 hc
  · exact exists_628 hc
  · exact exists_629 hc
  · exact exists_630 hc
  · exact exists_631 hc
  · exact exists_632 hc
  · exact exists_633 hc
  · exact exists_634 hc
  · exact exists_635 hc
  · exact exists_636 hc
  · exact exists_637 hc
  · exact exists_638 hc
  · exact exists_639 hc
  · exact exists_640 hc
  · exact exists_641 hc
  · exact exists_642 hc
  · exact exists_643 hc
  · exact exists_644 hc
  · exact exists_645 hc
  · exact exists_646 hc
  · exact exists_647 hc
  · exact exists_648 hc
  · exact exists_649 hc
private theorem exists_block_650_674 (n : ℕ) (hlo : 650 ≤ n) (hhi : n ≤ 674) (hc : n % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (n : ℤ) + 2 := by
  interval_cases n
  · exact exists_650 hc
  · exact exists_651 hc
  · exact exists_652 hc
  · exact exists_653 hc
  · exact exists_654 hc
  · exact exists_655 hc
  · exact exists_656 hc
  · exact exists_657 hc
  · exact exists_658 hc
  · exact exists_659 hc
  · exact exists_660 hc
  · exact exists_661 hc
  · exact exists_662 hc
  · exact exists_663 hc
  · exact exists_664 hc
  · exact exists_665 hc
  · exact exists_666 hc
  · exact exists_667 hc
  · exact exists_668 hc
  · exact exists_669 hc
  · exact exists_670 hc
  · exact exists_671 hc
  · exact exists_672 hc
  · exact exists_673 hc
  · exact exists_674 hc
private theorem exists_block_675_699 (n : ℕ) (hlo : 675 ≤ n) (hhi : n ≤ 699) (hc : n % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (n : ℤ) + 2 := by
  interval_cases n
  · exact exists_675 hc
  · exact exists_676 hc
  · exact exists_677 hc
  · exact exists_678 hc
  · exact exists_679 hc
  · exact exists_680 hc
  · exact exists_681 hc
  · exact exists_682 hc
  · exact exists_683 hc
  · exact exists_684 hc
  · exact exists_685 hc
  · exact exists_686 hc
  · exact exists_687 hc
  · exact exists_688 hc
  · exact exists_689 hc
  · exact exists_690 hc
  · exact exists_691 hc
  · exact exists_692 hc
  · exact exists_693 hc
  · exact exists_694 hc
  · exact exists_695 hc
  · exact exists_696 hc
  · exact exists_697 hc
  · exact exists_698 hc
  · exact exists_699 hc
private theorem exists_block_700_724 (n : ℕ) (hlo : 700 ≤ n) (hhi : n ≤ 724) (hc : n % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (n : ℤ) + 2 := by
  interval_cases n
  · exact exists_700 hc
  · exact exists_701 hc
  · exact exists_702 hc
  · exact exists_703 hc
  · exact exists_704 hc
  · exact exists_705 hc
  · exact exists_706 hc
  · exact exists_707 hc
  · exact exists_708 hc
  · exact exists_709 hc
  · exact exists_710 hc
  · exact exists_711 hc
  · exact exists_712 hc
  · exact exists_713 hc
  · exact exists_714 hc
  · exact exists_715 hc
  · exact exists_716 hc
  · exact exists_717 hc
  · exact exists_718 hc
  · exact exists_719 hc
  · exact exists_720 hc
  · exact exists_721 hc
  · exact exists_722 hc
  · exact exists_723 hc
  · exact exists_724 hc
private theorem exists_block_725_749 (n : ℕ) (hlo : 725 ≤ n) (hhi : n ≤ 749) (hc : n % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (n : ℤ) + 2 := by
  interval_cases n
  · exact exists_725 hc
  · exact exists_726 hc
  · exact exists_727 hc
  · exact exists_728 hc
  · exact exists_729 hc
  · exact exists_730 hc
  · exact exists_731 hc
  · exact exists_732 hc
  · exact exists_733 hc
  · exact exists_734 hc
  · exact exists_735 hc
  · exact exists_736 hc
  · exact exists_737 hc
  · exact exists_738 hc
  · exact exists_739 hc
  · exact exists_740 hc
  · exact exists_741 hc
  · exact exists_742 hc
  · exact exists_743 hc
  · exact exists_744 hc
  · exact exists_745 hc
  · exact exists_746 hc
  · exact exists_747 hc
  · exact exists_748 hc
  · exact exists_749 hc
private theorem exists_block_750_774 (n : ℕ) (hlo : 750 ≤ n) (hhi : n ≤ 774) (hc : n % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (n : ℤ) + 2 := by
  interval_cases n
  · exact exists_750 hc
  · exact exists_751 hc
  · exact exists_752 hc
  · exact exists_753 hc
  · exact exists_754 hc
  · exact exists_755 hc
  · exact exists_756 hc
  · exact exists_757 hc
  · exact exists_758 hc
  · exact exists_759 hc
  · exact exists_760 hc
  · exact exists_761 hc
  · exact exists_762 hc
  · exact exists_763 hc
  · exact exists_764 hc
  · exact exists_765 hc
  · exact exists_766 hc
  · exact exists_767 hc
  · exact exists_768 hc
  · exact exists_769 hc
  · exact exists_770 hc
  · exact exists_771 hc
  · exact exists_772 hc
  · exact exists_773 hc
  · exact exists_774 hc
private theorem exists_block_775_799 (n : ℕ) (hlo : 775 ≤ n) (hhi : n ≤ 799) (hc : n % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (n : ℤ) + 2 := by
  interval_cases n
  · exact exists_775 hc
  · exact exists_776 hc
  · exact exists_777 hc
  · exact exists_778 hc
  · exact exists_779 hc
  · exact exists_780 hc
  · exact exists_781 hc
  · exact exists_782 hc
  · exact exists_783 hc
  · exact exists_784 hc
  · exact exists_785 hc
  · exact exists_786 hc
  · exact exists_787 hc
  · exact exists_788 hc
  · exact exists_789 hc
  · exact exists_790 hc
  · exact exists_791 hc
  · exact exists_792 hc
  · exact exists_793 hc
  · exact exists_794 hc
  · exact exists_795 hc
  · exact exists_796 hc
  · exact exists_797 hc
  · exact exists_798 hc
  · exact exists_799 hc
private theorem exists_block_800_824 (n : ℕ) (hlo : 800 ≤ n) (hhi : n ≤ 824) (hc : n % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (n : ℤ) + 2 := by
  interval_cases n
  · exact exists_800 hc
  · exact exists_801 hc
  · exact exists_802 hc
  · exact exists_803 hc
  · exact exists_804 hc
  · exact exists_805 hc
  · exact exists_806 hc
  · exact exists_807 hc
  · exact exists_808 hc
  · exact exists_809 hc
  · exact exists_810 hc
  · exact exists_811 hc
  · exact exists_812 hc
  · exact exists_813 hc
  · exact exists_814 hc
  · exact exists_815 hc
  · exact exists_816 hc
  · exact exists_817 hc
  · exact exists_818 hc
  · exact exists_819 hc
  · exact exists_820 hc
  · exact exists_821 hc
  · exact exists_822 hc
  · exact exists_823 hc
  · exact exists_824 hc
private theorem exists_block_825_849 (n : ℕ) (hlo : 825 ≤ n) (hhi : n ≤ 849) (hc : n % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (n : ℤ) + 2 := by
  interval_cases n
  · exact exists_825 hc
  · exact exists_826 hc
  · exact exists_827 hc
  · exact exists_828 hc
  · exact exists_829 hc
  · exact exists_830 hc
  · exact exists_831 hc
  · exact exists_832 hc
  · exact exists_833 hc
  · exact exists_834 hc
  · exact exists_835 hc
  · exact exists_836 hc
  · exact exists_837 hc
  · exact exists_838 hc
  · exact exists_839 hc
  · exact exists_840 hc
  · exact exists_841 hc
  · exact exists_842 hc
  · exact exists_843 hc
  · exact exists_844 hc
  · exact exists_845 hc
  · exact exists_846 hc
  · exact exists_847 hc
  · exact exists_848 hc
  · exact exists_849 hc
private theorem exists_block_850_874 (n : ℕ) (hlo : 850 ≤ n) (hhi : n ≤ 874) (hc : n % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (n : ℤ) + 2 := by
  interval_cases n
  · exact exists_850 hc
  · exact exists_851 hc
  · exact exists_852 hc
  · exact exists_853 hc
  · exact exists_854 hc
  · exact exists_855 hc
  · exact exists_856 hc
  · exact exists_857 hc
  · exact exists_858 hc
  · exact exists_859 hc
  · exact exists_860 hc
  · exact exists_861 hc
  · exact exists_862 hc
  · exact exists_863 hc
  · exact exists_864 hc
  · exact exists_865 hc
  · exact exists_866 hc
  · exact exists_867 hc
  · exact exists_868 hc
  · exact exists_869 hc
  · exact exists_870 hc
  · exact exists_871 hc
  · exact exists_872 hc
  · exact exists_873 hc
  · exact exists_874 hc
private theorem exists_block_875_899 (n : ℕ) (hlo : 875 ≤ n) (hhi : n ≤ 899) (hc : n % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (n : ℤ) + 2 := by
  interval_cases n
  · exact exists_875 hc
  · exact exists_876 hc
  · exact exists_877 hc
  · exact exists_878 hc
  · exact exists_879 hc
  · exact exists_880 hc
  · exact exists_881 hc
  · exact exists_882 hc
  · exact exists_883 hc
  · exact exists_884 hc
  · exact exists_885 hc
  · exact exists_886 hc
  · exact exists_887 hc
  · exact exists_888 hc
  · exact exists_889 hc
  · exact exists_890 hc
  · exact exists_891 hc
  · exact exists_892 hc
  · exact exists_893 hc
  · exact exists_894 hc
  · exact exists_895 hc
  · exact exists_896 hc
  · exact exists_897 hc
  · exact exists_898 hc
  · exact exists_899 hc
private theorem exists_block_900_924 (n : ℕ) (hlo : 900 ≤ n) (hhi : n ≤ 924) (hc : n % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (n : ℤ) + 2 := by
  interval_cases n
  · exact exists_900 hc
  · exact exists_901 hc
  · exact exists_902 hc
  · exact exists_903 hc
  · exact exists_904 hc
  · exact exists_905 hc
  · exact exists_906 hc
  · exact exists_907 hc
  · exact exists_908 hc
  · exact exists_909 hc
  · exact exists_910 hc
  · exact exists_911 hc
  · exact exists_912 hc
  · exact exists_913 hc
  · exact exists_914 hc
  · exact exists_915 hc
  · exact exists_916 hc
  · exact exists_917 hc
  · exact exists_918 hc
  · exact exists_919 hc
  · exact exists_920 hc
  · exact exists_921 hc
  · exact exists_922 hc
  · exact exists_923 hc
  · exact exists_924 hc
private theorem exists_block_925_949 (n : ℕ) (hlo : 925 ≤ n) (hhi : n ≤ 949) (hc : n % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (n : ℤ) + 2 := by
  interval_cases n
  · exact exists_925 hc
  · exact exists_926 hc
  · exact exists_927 hc
  · exact exists_928 hc
  · exact exists_929 hc
  · exact exists_930 hc
  · exact exists_931 hc
  · exact exists_932 hc
  · exact exists_933 hc
  · exact exists_934 hc
  · exact exists_935 hc
  · exact exists_936 hc
  · exact exists_937 hc
  · exact exists_938 hc
  · exact exists_939 hc
  · exact exists_940 hc
  · exact exists_941 hc
  · exact exists_942 hc
  · exact exists_943 hc
  · exact exists_944 hc
  · exact exists_945 hc
  · exact exists_946 hc
  · exact exists_947 hc
  · exact exists_948 hc
  · exact exists_949 hc
private theorem exists_block_950_974 (n : ℕ) (hlo : 950 ≤ n) (hhi : n ≤ 974) (hc : n % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (n : ℤ) + 2 := by
  interval_cases n
  · exact exists_950 hc
  · exact exists_951 hc
  · exact exists_952 hc
  · exact exists_953 hc
  · exact exists_954 hc
  · exact exists_955 hc
  · exact exists_956 hc
  · exact exists_957 hc
  · exact exists_958 hc
  · exact exists_959 hc
  · exact exists_960 hc
  · exact exists_961 hc
  · exact exists_962 hc
  · exact exists_963 hc
  · exact exists_964 hc
  · exact exists_965 hc
  · exact exists_966 hc
  · exact exists_967 hc
  · exact exists_968 hc
  · exact exists_969 hc
  · exact exists_970 hc
  · exact exists_971 hc
  · exact exists_972 hc
  · exact exists_973 hc
  · exact exists_974 hc
private theorem exists_block_975_999 (n : ℕ) (hlo : 975 ≤ n) (hhi : n ≤ 999) (hc : n % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (n : ℤ) + 2 := by
  interval_cases n
  · exact exists_975 hc
  · exact exists_976 hc
  · exact exists_977 hc
  · exact exists_978 hc
  · exact exists_979 hc
  · exact exists_980 hc
  · exact exists_981 hc
  · exact exists_982 hc
  · exact exists_983 hc
  · exact exists_984 hc
  · exact exists_985 hc
  · exact exists_986 hc
  · exact exists_987 hc
  · exact exists_988 hc
  · exact exists_989 hc
  · exact exists_990 hc
  · exact exists_991 hc
  · exact exists_992 hc
  · exact exists_993 hc
  · exact exists_994 hc
  · exact exists_995 hc
  · exact exists_996 hc
  · exact exists_997 hc
  · exact exists_998 hc
  · exact exists_999 hc
private theorem exists_block_1000_1024 (n : ℕ) (hlo : 1000 ≤ n) (hhi : n ≤ 1024) (hc : n % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (n : ℤ) + 2 := by
  interval_cases n
  · exact exists_1000 hc
  · exact exists_1001 hc
  · exact exists_1002 hc
  · exact exists_1003 hc
  · exact exists_1004 hc
  · exact exists_1005 hc
  · exact exists_1006 hc
  · exact exists_1007 hc
  · exact exists_1008 hc
  · exact exists_1009 hc
  · exact exists_1010 hc
  · exact exists_1011 hc
  · exact exists_1012 hc
  · exact exists_1013 hc
  · exact exists_1014 hc
  · exact exists_1015 hc
  · exact exists_1016 hc
  · exact exists_1017 hc
  · exact exists_1018 hc
  · exact exists_1019 hc
  · exact exists_1020 hc
  · exact exists_1021 hc
  · exact exists_1022 hc
  · exact exists_1023 hc
  · exact exists_1024 hc
private theorem exists_block_1025_1049 (n : ℕ) (hlo : 1025 ≤ n) (hhi : n ≤ 1049) (hc : n % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (n : ℤ) + 2 := by
  interval_cases n
  · exact exists_1025 hc
  · exact exists_1026 hc
  · exact exists_1027 hc
  · exact exists_1028 hc
  · exact exists_1029 hc
  · exact exists_1030 hc
  · exact exists_1031 hc
  · exact exists_1032 hc
  · exact exists_1033 hc
  · exact exists_1034 hc
  · exact exists_1035 hc
  · exact exists_1036 hc
  · exact exists_1037 hc
  · exact exists_1038 hc
  · exact exists_1039 hc
  · exact exists_1040 hc
  · exact exists_1041 hc
  · exact exists_1042 hc
  · exact exists_1043 hc
  · exact exists_1044 hc
  · exact exists_1045 hc
  · exact exists_1046 hc
  · exact exists_1047 hc
  · exact exists_1048 hc
  · exact exists_1049 hc
private theorem exists_block_1050_1074 (n : ℕ) (hlo : 1050 ≤ n) (hhi : n ≤ 1074) (hc : n % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (n : ℤ) + 2 := by
  interval_cases n
  · exact exists_1050 hc
  · exact exists_1051 hc
  · exact exists_1052 hc
  · exact exists_1053 hc
  · exact exists_1054 hc
  · exact exists_1055 hc
  · exact exists_1056 hc
  · exact exists_1057 hc
  · exact exists_1058 hc
  · exact exists_1059 hc
  · exact exists_1060 hc
  · exact exists_1061 hc
  · exact exists_1062 hc
  · exact exists_1063 hc
  · exact exists_1064 hc
  · exact exists_1065 hc
  · exact exists_1066 hc
  · exact exists_1067 hc
  · exact exists_1068 hc
  · exact exists_1069 hc
  · exact exists_1070 hc
  · exact exists_1071 hc
  · exact exists_1072 hc
  · exact exists_1073 hc
  · exact exists_1074 hc
private theorem exists_block_1075_1099 (n : ℕ) (hlo : 1075 ≤ n) (hhi : n ≤ 1099) (hc : n % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (n : ℤ) + 2 := by
  interval_cases n
  · exact exists_1075 hc
  · exact exists_1076 hc
  · exact exists_1077 hc
  · exact exists_1078 hc
  · exact exists_1079 hc
  · exact exists_1080 hc
  · exact exists_1081 hc
  · exact exists_1082 hc
  · exact exists_1083 hc
  · exact exists_1084 hc
  · exact exists_1085 hc
  · exact exists_1086 hc
  · exact exists_1087 hc
  · exact exists_1088 hc
  · exact exists_1089 hc
  · exact exists_1090 hc
  · exact exists_1091 hc
  · exact exists_1092 hc
  · exact exists_1093 hc
  · exact exists_1094 hc
  · exact exists_1095 hc
  · exact exists_1096 hc
  · exact exists_1097 hc
  · exact exists_1098 hc
  · exact exists_1099 hc
private theorem exists_block_1100_1124 (n : ℕ) (hlo : 1100 ≤ n) (hhi : n ≤ 1124) (hc : n % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (n : ℤ) + 2 := by
  interval_cases n
  · exact exists_1100 hc
  · exact exists_1101 hc
  · exact exists_1102 hc
  · exact exists_1103 hc
  · exact exists_1104 hc
  · exact exists_1105 hc
  · exact exists_1106 hc
  · exact exists_1107 hc
  · exact exists_1108 hc
  · exact exists_1109 hc
  · exact exists_1110 hc
  · exact exists_1111 hc
  · exact exists_1112 hc
  · exact exists_1113 hc
  · exact exists_1114 hc
  · exact exists_1115 hc
  · exact exists_1116 hc
  · exact exists_1117 hc
  · exact exists_1118 hc
  · exact exists_1119 hc
  · exact exists_1120 hc
  · exact exists_1121 hc
  · exact exists_1122 hc
  · exact exists_1123 hc
  · exact exists_1124 hc
private theorem exists_block_1125_1149 (n : ℕ) (hlo : 1125 ≤ n) (hhi : n ≤ 1149) (hc : n % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (n : ℤ) + 2 := by
  interval_cases n
  · exact exists_1125 hc
  · exact exists_1126 hc
  · exact exists_1127 hc
  · exact exists_1128 hc
  · exact exists_1129 hc
  · exact exists_1130 hc
  · exact exists_1131 hc
  · exact exists_1132 hc
  · exact exists_1133 hc
  · exact exists_1134 hc
  · exact exists_1135 hc
  · exact exists_1136 hc
  · exact exists_1137 hc
  · exact exists_1138 hc
  · exact exists_1139 hc
  · exact exists_1140 hc
  · exact exists_1141 hc
  · exact exists_1142 hc
  · exact exists_1143 hc
  · exact exists_1144 hc
  · exact exists_1145 hc
  · exact exists_1146 hc
  · exact exists_1147 hc
  · exact exists_1148 hc
  · exact exists_1149 hc
private theorem exists_block_1150_1174 (n : ℕ) (hlo : 1150 ≤ n) (hhi : n ≤ 1174) (hc : n % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (n : ℤ) + 2 := by
  interval_cases n
  · exact exists_1150 hc
  · exact exists_1151 hc
  · exact exists_1152 hc
  · exact exists_1153 hc
  · exact exists_1154 hc
  · exact exists_1155 hc
  · exact exists_1156 hc
  · exact exists_1157 hc
  · exact exists_1158 hc
  · exact exists_1159 hc
  · exact exists_1160 hc
  · exact exists_1161 hc
  · exact exists_1162 hc
  · exact exists_1163 hc
  · exact exists_1164 hc
  · exact exists_1165 hc
  · exact exists_1166 hc
  · exact exists_1167 hc
  · exact exists_1168 hc
  · exact exists_1169 hc
  · exact exists_1170 hc
  · exact exists_1171 hc
  · exact exists_1172 hc
  · exact exists_1173 hc
  · exact exists_1174 hc
private theorem exists_block_1175_1199 (n : ℕ) (hlo : 1175 ≤ n) (hhi : n ≤ 1199) (hc : n % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (n : ℤ) + 2 := by
  interval_cases n
  · exact exists_1175 hc
  · exact exists_1176 hc
  · exact exists_1177 hc
  · exact exists_1178 hc
  · exact exists_1179 hc
  · exact exists_1180 hc
  · exact exists_1181 hc
  · exact exists_1182 hc
  · exact exists_1183 hc
  · exact exists_1184 hc
  · exact exists_1185 hc
  · exact exists_1186 hc
  · exact exists_1187 hc
  · exact exists_1188 hc
  · exact exists_1189 hc
  · exact exists_1190 hc
  · exact exists_1191 hc
  · exact exists_1192 hc
  · exact exists_1193 hc
  · exact exists_1194 hc
  · exact exists_1195 hc
  · exact exists_1196 hc
  · exact exists_1197 hc
  · exact exists_1198 hc
  · exact exists_1199 hc
private theorem exists_block_1200_1224 (n : ℕ) (hlo : 1200 ≤ n) (hhi : n ≤ 1224) (hc : n % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (n : ℤ) + 2 := by
  interval_cases n
  · exact exists_1200 hc
  · exact exists_1201 hc
  · exact exists_1202 hc
  · exact exists_1203 hc
  · exact exists_1204 hc
  · exact exists_1205 hc
  · exact exists_1206 hc
  · exact exists_1207 hc
  · exact exists_1208 hc
  · exact exists_1209 hc
  · exact exists_1210 hc
  · exact exists_1211 hc
  · exact exists_1212 hc
  · exact exists_1213 hc
  · exact exists_1214 hc
  · exact exists_1215 hc
  · exact exists_1216 hc
  · exact exists_1217 hc
  · exact exists_1218 hc
  · exact exists_1219 hc
  · exact exists_1220 hc
  · exact exists_1221 hc
  · exact exists_1222 hc
  · exact exists_1223 hc
  · exact exists_1224 hc
private theorem exists_block_1225_1249 (n : ℕ) (hlo : 1225 ≤ n) (hhi : n ≤ 1249) (hc : n % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (n : ℤ) + 2 := by
  interval_cases n
  · exact exists_1225 hc
  · exact exists_1226 hc
  · exact exists_1227 hc
  · exact exists_1228 hc
  · exact exists_1229 hc
  · exact exists_1230 hc
  · exact exists_1231 hc
  · exact exists_1232 hc
  · exact exists_1233 hc
  · exact exists_1234 hc
  · exact exists_1235 hc
  · exact exists_1236 hc
  · exact exists_1237 hc
  · exact exists_1238 hc
  · exact exists_1239 hc
  · exact exists_1240 hc
  · exact exists_1241 hc
  · exact exists_1242 hc
  · exact exists_1243 hc
  · exact exists_1244 hc
  · exact exists_1245 hc
  · exact exists_1246 hc
  · exact exists_1247 hc
  · exact exists_1248 hc
  · exact exists_1249 hc
private theorem exists_block_1250_1274 (n : ℕ) (hlo : 1250 ≤ n) (hhi : n ≤ 1274) (hc : n % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (n : ℤ) + 2 := by
  interval_cases n
  · exact exists_1250 hc
  · exact exists_1251 hc
  · exact exists_1252 hc
  · exact exists_1253 hc
  · exact exists_1254 hc
  · exact exists_1255 hc
  · exact exists_1256 hc
  · exact exists_1257 hc
  · exact exists_1258 hc
  · exact exists_1259 hc
  · exact exists_1260 hc
  · exact exists_1261 hc
  · exact exists_1262 hc
  · exact exists_1263 hc
  · exact exists_1264 hc
  · exact exists_1265 hc
  · exact exists_1266 hc
  · exact exists_1267 hc
  · exact exists_1268 hc
  · exact exists_1269 hc
  · exact exists_1270 hc
  · exact exists_1271 hc
  · exact exists_1272 hc
  · exact exists_1273 hc
  · exact exists_1274 hc
private theorem exists_block_1275_1299 (n : ℕ) (hlo : 1275 ≤ n) (hhi : n ≤ 1299) (hc : n % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (n : ℤ) + 2 := by
  interval_cases n
  · exact exists_1275 hc
  · exact exists_1276 hc
  · exact exists_1277 hc
  · exact exists_1278 hc
  · exact exists_1279 hc
  · exact exists_1280 hc
  · exact exists_1281 hc
  · exact exists_1282 hc
  · exact exists_1283 hc
  · exact exists_1284 hc
  · exact exists_1285 hc
  · exact exists_1286 hc
  · exact exists_1287 hc
  · exact exists_1288 hc
  · exact exists_1289 hc
  · exact exists_1290 hc
  · exact exists_1291 hc
  · exact exists_1292 hc
  · exact exists_1293 hc
  · exact exists_1294 hc
  · exact exists_1295 hc
  · exact exists_1296 hc
  · exact exists_1297 hc
  · exact exists_1298 hc
  · exact exists_1299 hc
private theorem exists_block_1300_1324 (n : ℕ) (hlo : 1300 ≤ n) (hhi : n ≤ 1324) (hc : n % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (n : ℤ) + 2 := by
  interval_cases n
  · exact exists_1300 hc
  · exact exists_1301 hc
  · exact exists_1302 hc
  · exact exists_1303 hc
  · exact exists_1304 hc
  · exact exists_1305 hc
  · exact exists_1306 hc
  · exact exists_1307 hc
  · exact exists_1308 hc
  · exact exists_1309 hc
  · exact exists_1310 hc
  · exact exists_1311 hc
  · exact exists_1312 hc
  · exact exists_1313 hc
  · exact exists_1314 hc
  · exact exists_1315 hc
  · exact exists_1316 hc
  · exact exists_1317 hc
  · exact exists_1318 hc
  · exact exists_1319 hc
  · exact exists_1320 hc
  · exact exists_1321 hc
  · exact exists_1322 hc
  · exact exists_1323 hc
  · exact exists_1324 hc
private theorem exists_block_1325_1349 (n : ℕ) (hlo : 1325 ≤ n) (hhi : n ≤ 1349) (hc : n % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (n : ℤ) + 2 := by
  interval_cases n
  · exact exists_1325 hc
  · exact exists_1326 hc
  · exact exists_1327 hc
  · exact exists_1328 hc
  · exact exists_1329 hc
  · exact exists_1330 hc
  · exact exists_1331 hc
  · exact exists_1332 hc
  · exact exists_1333 hc
  · exact exists_1334 hc
  · exact exists_1335 hc
  · exact exists_1336 hc
  · exact exists_1337 hc
  · exact exists_1338 hc
  · exact exists_1339 hc
  · exact exists_1340 hc
  · exact exists_1341 hc
  · exact exists_1342 hc
  · exact exists_1343 hc
  · exact exists_1344 hc
  · exact exists_1345 hc
  · exact exists_1346 hc
  · exact exists_1347 hc
  · exact exists_1348 hc
  · exact exists_1349 hc
private theorem exists_block_1350_1374 (n : ℕ) (hlo : 1350 ≤ n) (hhi : n ≤ 1374) (hc : n % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (n : ℤ) + 2 := by
  interval_cases n
  · exact exists_1350 hc
  · exact exists_1351 hc
  · exact exists_1352 hc
  · exact exists_1353 hc
  · exact exists_1354 hc
  · exact exists_1355 hc
  · exact exists_1356 hc
  · exact exists_1357 hc
  · exact exists_1358 hc
  · exact exists_1359 hc
  · exact exists_1360 hc
  · exact exists_1361 hc
  · exact exists_1362 hc
  · exact exists_1363 hc
  · exact exists_1364 hc
  · exact exists_1365 hc
  · exact exists_1366 hc
  · exact exists_1367 hc
  · exact exists_1368 hc
  · exact exists_1369 hc
  · exact exists_1370 hc
  · exact exists_1371 hc
  · exact exists_1372 hc
  · exact exists_1373 hc
  · exact exists_1374 hc
private theorem exists_block_1375_1391 (n : ℕ) (hlo : 1375 ≤ n) (hhi : n ≤ 1391) (hc : n % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (n : ℤ) + 2 := by
  interval_cases n
  · exact exists_1375 hc
  · exact exists_1376 hc
  · exact exists_1377 hc
  · exact exists_1378 hc
  · exact exists_1379 hc
  · exact exists_1380 hc
  · exact exists_1381 hc
  · exact exists_1382 hc
  · exact exists_1383 hc
  · exact exists_1384 hc
  · exact exists_1385 hc
  · exact exists_1386 hc
  · exact exists_1387 hc
  · exact exists_1388 hc
  · exact exists_1389 hc
  · exact exists_1390 hc
  · exact exists_1391 hc

private theorem exists_of_range (n : ℕ) (hN : n ≤ 1391) (hc : n % 9 = 5) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (n : ℤ) + 2 := by
  rcases Nat.lt_or_ge n 25 with h25 | h25
  · exact exists_block_0_24 n (Nat.zero_le n) (Nat.lt_succ_iff.mp h25) hc
  rcases Nat.lt_or_ge n 50 with h50 | h50
  · exact exists_block_25_49 n h25 (Nat.lt_succ_iff.mp h50) hc
  rcases Nat.lt_or_ge n 75 with h75 | h75
  · exact exists_block_50_74 n h50 (Nat.lt_succ_iff.mp h75) hc
  rcases Nat.lt_or_ge n 100 with h100 | h100
  · exact exists_block_75_99 n h75 (Nat.lt_succ_iff.mp h100) hc
  rcases Nat.lt_or_ge n 125 with h125 | h125
  · exact exists_block_100_124 n h100 (Nat.lt_succ_iff.mp h125) hc
  rcases Nat.lt_or_ge n 150 with h150 | h150
  · exact exists_block_125_149 n h125 (Nat.lt_succ_iff.mp h150) hc
  rcases Nat.lt_or_ge n 175 with h175 | h175
  · exact exists_block_150_174 n h150 (Nat.lt_succ_iff.mp h175) hc
  rcases Nat.lt_or_ge n 200 with h200 | h200
  · exact exists_block_175_199 n h175 (Nat.lt_succ_iff.mp h200) hc
  rcases Nat.lt_or_ge n 225 with h225 | h225
  · exact exists_block_200_224 n h200 (Nat.lt_succ_iff.mp h225) hc
  rcases Nat.lt_or_ge n 250 with h250 | h250
  · exact exists_block_225_249 n h225 (Nat.lt_succ_iff.mp h250) hc
  rcases Nat.lt_or_ge n 275 with h275 | h275
  · exact exists_block_250_274 n h250 (Nat.lt_succ_iff.mp h275) hc
  rcases Nat.lt_or_ge n 300 with h300 | h300
  · exact exists_block_275_299 n h275 (Nat.lt_succ_iff.mp h300) hc
  rcases Nat.lt_or_ge n 325 with h325 | h325
  · exact exists_block_300_324 n h300 (Nat.lt_succ_iff.mp h325) hc
  rcases Nat.lt_or_ge n 350 with h350 | h350
  · exact exists_block_325_349 n h325 (Nat.lt_succ_iff.mp h350) hc
  rcases Nat.lt_or_ge n 375 with h375 | h375
  · exact exists_block_350_374 n h350 (Nat.lt_succ_iff.mp h375) hc
  rcases Nat.lt_or_ge n 400 with h400 | h400
  · exact exists_block_375_399 n h375 (Nat.lt_succ_iff.mp h400) hc
  rcases Nat.lt_or_ge n 425 with h425 | h425
  · exact exists_block_400_424 n h400 (Nat.lt_succ_iff.mp h425) hc
  rcases Nat.lt_or_ge n 450 with h450 | h450
  · exact exists_block_425_449 n h425 (Nat.lt_succ_iff.mp h450) hc
  rcases Nat.lt_or_ge n 475 with h475 | h475
  · exact exists_block_450_474 n h450 (Nat.lt_succ_iff.mp h475) hc
  rcases Nat.lt_or_ge n 500 with h500 | h500
  · exact exists_block_475_499 n h475 (Nat.lt_succ_iff.mp h500) hc
  rcases Nat.lt_or_ge n 525 with h525 | h525
  · exact exists_block_500_524 n h500 (Nat.lt_succ_iff.mp h525) hc
  rcases Nat.lt_or_ge n 550 with h550 | h550
  · exact exists_block_525_549 n h525 (Nat.lt_succ_iff.mp h550) hc
  rcases Nat.lt_or_ge n 575 with h575 | h575
  · exact exists_block_550_574 n h550 (Nat.lt_succ_iff.mp h575) hc
  rcases Nat.lt_or_ge n 600 with h600 | h600
  · exact exists_block_575_599 n h575 (Nat.lt_succ_iff.mp h600) hc
  rcases Nat.lt_or_ge n 625 with h625 | h625
  · exact exists_block_600_624 n h600 (Nat.lt_succ_iff.mp h625) hc
  rcases Nat.lt_or_ge n 650 with h650 | h650
  · exact exists_block_625_649 n h625 (Nat.lt_succ_iff.mp h650) hc
  rcases Nat.lt_or_ge n 675 with h675 | h675
  · exact exists_block_650_674 n h650 (Nat.lt_succ_iff.mp h675) hc
  rcases Nat.lt_or_ge n 700 with h700 | h700
  · exact exists_block_675_699 n h675 (Nat.lt_succ_iff.mp h700) hc
  rcases Nat.lt_or_ge n 725 with h725 | h725
  · exact exists_block_700_724 n h700 (Nat.lt_succ_iff.mp h725) hc
  rcases Nat.lt_or_ge n 750 with h750 | h750
  · exact exists_block_725_749 n h725 (Nat.lt_succ_iff.mp h750) hc
  rcases Nat.lt_or_ge n 775 with h775 | h775
  · exact exists_block_750_774 n h750 (Nat.lt_succ_iff.mp h775) hc
  rcases Nat.lt_or_ge n 800 with h800 | h800
  · exact exists_block_775_799 n h775 (Nat.lt_succ_iff.mp h800) hc
  rcases Nat.lt_or_ge n 825 with h825 | h825
  · exact exists_block_800_824 n h800 (Nat.lt_succ_iff.mp h825) hc
  rcases Nat.lt_or_ge n 850 with h850 | h850
  · exact exists_block_825_849 n h825 (Nat.lt_succ_iff.mp h850) hc
  rcases Nat.lt_or_ge n 875 with h875 | h875
  · exact exists_block_850_874 n h850 (Nat.lt_succ_iff.mp h875) hc
  rcases Nat.lt_or_ge n 900 with h900 | h900
  · exact exists_block_875_899 n h875 (Nat.lt_succ_iff.mp h900) hc
  rcases Nat.lt_or_ge n 925 with h925 | h925
  · exact exists_block_900_924 n h900 (Nat.lt_succ_iff.mp h925) hc
  rcases Nat.lt_or_ge n 950 with h950 | h950
  · exact exists_block_925_949 n h925 (Nat.lt_succ_iff.mp h950) hc
  rcases Nat.lt_or_ge n 975 with h975 | h975
  · exact exists_block_950_974 n h950 (Nat.lt_succ_iff.mp h975) hc
  rcases Nat.lt_or_ge n 1000 with h1000 | h1000
  · exact exists_block_975_999 n h975 (Nat.lt_succ_iff.mp h1000) hc
  rcases Nat.lt_or_ge n 1025 with h1025 | h1025
  · exact exists_block_1000_1024 n h1000 (Nat.lt_succ_iff.mp h1025) hc
  rcases Nat.lt_or_ge n 1050 with h1050 | h1050
  · exact exists_block_1025_1049 n h1025 (Nat.lt_succ_iff.mp h1050) hc
  rcases Nat.lt_or_ge n 1075 with h1075 | h1075
  · exact exists_block_1050_1074 n h1050 (Nat.lt_succ_iff.mp h1075) hc
  rcases Nat.lt_or_ge n 1100 with h1100 | h1100
  · exact exists_block_1075_1099 n h1075 (Nat.lt_succ_iff.mp h1100) hc
  rcases Nat.lt_or_ge n 1125 with h1125 | h1125
  · exact exists_block_1100_1124 n h1100 (Nat.lt_succ_iff.mp h1125) hc
  rcases Nat.lt_or_ge n 1150 with h1150 | h1150
  · exact exists_block_1125_1149 n h1125 (Nat.lt_succ_iff.mp h1150) hc
  rcases Nat.lt_or_ge n 1175 with h1175 | h1175
  · exact exists_block_1150_1174 n h1150 (Nat.lt_succ_iff.mp h1175) hc
  rcases Nat.lt_or_ge n 1200 with h1200 | h1200
  · exact exists_block_1175_1199 n h1175 (Nat.lt_succ_iff.mp h1200) hc
  rcases Nat.lt_or_ge n 1225 with h1225 | h1225
  · exact exists_block_1200_1224 n h1200 (Nat.lt_succ_iff.mp h1225) hc
  rcases Nat.lt_or_ge n 1250 with h1250 | h1250
  · exact exists_block_1225_1249 n h1225 (Nat.lt_succ_iff.mp h1250) hc
  rcases Nat.lt_or_ge n 1275 with h1275 | h1275
  · exact exists_block_1250_1274 n h1250 (Nat.lt_succ_iff.mp h1275) hc
  rcases Nat.lt_or_ge n 1300 with h1300 | h1300
  · exact exists_block_1275_1299 n h1275 (Nat.lt_succ_iff.mp h1300) hc
  rcases Nat.lt_or_ge n 1325 with h1325 | h1325
  · exact exists_block_1300_1324 n h1300 (Nat.lt_succ_iff.mp h1325) hc
  rcases Nat.lt_or_ge n 1350 with h1350 | h1350
  · exact exists_block_1325_1349 n h1325 (Nat.lt_succ_iff.mp h1350) hc
  rcases Nat.lt_or_ge n 1375 with h1375 | h1375
  · exact exists_block_1350_1374 n h1350 (Nat.lt_succ_iff.mp h1375) hc
  exact exists_block_1375_1391 n h1375 hN hc

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 1391 → n % 9 = 5 →
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (n : ℤ) + 2

def H2 : Prop :=
  ∀ n : ℕ, 1391 < n → n % 9 = 5 →
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (n : ℤ) + 2

theorem H1_holds : H1 := by
  intro n hN hc
  exact exists_of_range n hN hc

theorem main : H1 → H2 → OMA.R_oeis_a377224_R1_H3_R1.H2 := by
  intro h1 h2 n hc
  rcases Nat.lt_or_ge 1391 n with h | h
  · exact h2 n h hc
  · exact h1 n h hc

end OMA.R_oeis_a377224_R1_H3_R1_H2_R1
