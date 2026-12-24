import OMAReductions.R_oeis_a053001_R2
import Mathlib

/-
  Explicit Legendre-interval prime witnesses for 1 ≤ N ≤ 160 of H1 of oeis-a053001.R2.
  The leftover is the same statement for 160 < N < 10^12.
-/

namespace OMA.R_oeis_a053001_R2_H1_R1

private theorem exists_1 : ∃ p : ℕ, p.Prime ∧ 1 ^ 2 < p ∧ p < (1 + 1) ^ 2 :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2 : ∃ p : ℕ, p.Prime ∧ 2 ^ 2 < p ∧ p < (2 + 1) ^ 2 :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3 : ∃ p : ℕ, p.Prime ∧ 3 ^ 2 < p ∧ p < (3 + 1) ^ 2 :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4 : ∃ p : ℕ, p.Prime ∧ 4 ^ 2 < p ∧ p < (4 + 1) ^ 2 :=
  ⟨17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5 : ∃ p : ℕ, p.Prime ∧ 5 ^ 2 < p ∧ p < (5 + 1) ^ 2 :=
  ⟨29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6 : ∃ p : ℕ, p.Prime ∧ 6 ^ 2 < p ∧ p < (6 + 1) ^ 2 :=
  ⟨37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_7 : ∃ p : ℕ, p.Prime ∧ 7 ^ 2 < p ∧ p < (7 + 1) ^ 2 :=
  ⟨53, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8 : ∃ p : ℕ, p.Prime ∧ 8 ^ 2 < p ∧ p < (8 + 1) ^ 2 :=
  ⟨67, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9 : ∃ p : ℕ, p.Prime ∧ 9 ^ 2 < p ∧ p < (9 + 1) ^ 2 :=
  ⟨83, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10 : ∃ p : ℕ, p.Prime ∧ 10 ^ 2 < p ∧ p < (10 + 1) ^ 2 :=
  ⟨101, by norm_num, by norm_num, by norm_num⟩
private theorem exists_11 : ∃ p : ℕ, p.Prime ∧ 11 ^ 2 < p ∧ p < (11 + 1) ^ 2 :=
  ⟨127, by norm_num, by norm_num, by norm_num⟩
private theorem exists_12 : ∃ p : ℕ, p.Prime ∧ 12 ^ 2 < p ∧ p < (12 + 1) ^ 2 :=
  ⟨149, by norm_num, by norm_num, by norm_num⟩
private theorem exists_13 : ∃ p : ℕ, p.Prime ∧ 13 ^ 2 < p ∧ p < (13 + 1) ^ 2 :=
  ⟨173, by norm_num, by norm_num, by norm_num⟩
private theorem exists_14 : ∃ p : ℕ, p.Prime ∧ 14 ^ 2 < p ∧ p < (14 + 1) ^ 2 :=
  ⟨197, by norm_num, by norm_num, by norm_num⟩
private theorem exists_15 : ∃ p : ℕ, p.Prime ∧ 15 ^ 2 < p ∧ p < (15 + 1) ^ 2 :=
  ⟨227, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16 : ∃ p : ℕ, p.Prime ∧ 16 ^ 2 < p ∧ p < (16 + 1) ^ 2 :=
  ⟨257, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17 : ∃ p : ℕ, p.Prime ∧ 17 ^ 2 < p ∧ p < (17 + 1) ^ 2 :=
  ⟨293, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18 : ∃ p : ℕ, p.Prime ∧ 18 ^ 2 < p ∧ p < (18 + 1) ^ 2 :=
  ⟨331, by norm_num, by norm_num, by norm_num⟩
private theorem exists_19 : ∃ p : ℕ, p.Prime ∧ 19 ^ 2 < p ∧ p < (19 + 1) ^ 2 :=
  ⟨367, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20 : ∃ p : ℕ, p.Prime ∧ 20 ^ 2 < p ∧ p < (20 + 1) ^ 2 :=
  ⟨401, by norm_num, by norm_num, by norm_num⟩
private theorem exists_21 : ∃ p : ℕ, p.Prime ∧ 21 ^ 2 < p ∧ p < (21 + 1) ^ 2 :=
  ⟨443, by norm_num, by norm_num, by norm_num⟩
private theorem exists_22 : ∃ p : ℕ, p.Prime ∧ 22 ^ 2 < p ∧ p < (22 + 1) ^ 2 :=
  ⟨487, by norm_num, by norm_num, by norm_num⟩
private theorem exists_23 : ∃ p : ℕ, p.Prime ∧ 23 ^ 2 < p ∧ p < (23 + 1) ^ 2 :=
  ⟨541, by norm_num, by norm_num, by norm_num⟩
private theorem exists_24 : ∃ p : ℕ, p.Prime ∧ 24 ^ 2 < p ∧ p < (24 + 1) ^ 2 :=
  ⟨577, by norm_num, by norm_num, by norm_num⟩
private theorem exists_25 : ∃ p : ℕ, p.Prime ∧ 25 ^ 2 < p ∧ p < (25 + 1) ^ 2 :=
  ⟨631, by norm_num, by norm_num, by norm_num⟩
private theorem exists_26 : ∃ p : ℕ, p.Prime ∧ 26 ^ 2 < p ∧ p < (26 + 1) ^ 2 :=
  ⟨677, by norm_num, by norm_num, by norm_num⟩
private theorem exists_27 : ∃ p : ℕ, p.Prime ∧ 27 ^ 2 < p ∧ p < (27 + 1) ^ 2 :=
  ⟨733, by norm_num, by norm_num, by norm_num⟩
private theorem exists_28 : ∃ p : ℕ, p.Prime ∧ 28 ^ 2 < p ∧ p < (28 + 1) ^ 2 :=
  ⟨787, by norm_num, by norm_num, by norm_num⟩
private theorem exists_29 : ∃ p : ℕ, p.Prime ∧ 29 ^ 2 < p ∧ p < (29 + 1) ^ 2 :=
  ⟨853, by norm_num, by norm_num, by norm_num⟩
private theorem exists_30 : ∃ p : ℕ, p.Prime ∧ 30 ^ 2 < p ∧ p < (30 + 1) ^ 2 :=
  ⟨907, by norm_num, by norm_num, by norm_num⟩
private theorem exists_31 : ∃ p : ℕ, p.Prime ∧ 31 ^ 2 < p ∧ p < (31 + 1) ^ 2 :=
  ⟨967, by norm_num, by norm_num, by norm_num⟩
private theorem exists_32 : ∃ p : ℕ, p.Prime ∧ 32 ^ 2 < p ∧ p < (32 + 1) ^ 2 :=
  ⟨1031, by norm_num, by norm_num, by norm_num⟩
private theorem exists_33 : ∃ p : ℕ, p.Prime ∧ 33 ^ 2 < p ∧ p < (33 + 1) ^ 2 :=
  ⟨1091, by norm_num, by norm_num, by norm_num⟩
private theorem exists_34 : ∃ p : ℕ, p.Prime ∧ 34 ^ 2 < p ∧ p < (34 + 1) ^ 2 :=
  ⟨1163, by norm_num, by norm_num, by norm_num⟩
private theorem exists_35 : ∃ p : ℕ, p.Prime ∧ 35 ^ 2 < p ∧ p < (35 + 1) ^ 2 :=
  ⟨1229, by norm_num, by norm_num, by norm_num⟩
private theorem exists_36 : ∃ p : ℕ, p.Prime ∧ 36 ^ 2 < p ∧ p < (36 + 1) ^ 2 :=
  ⟨1297, by norm_num, by norm_num, by norm_num⟩
private theorem exists_37 : ∃ p : ℕ, p.Prime ∧ 37 ^ 2 < p ∧ p < (37 + 1) ^ 2 :=
  ⟨1373, by norm_num, by norm_num, by norm_num⟩
private theorem exists_38 : ∃ p : ℕ, p.Prime ∧ 38 ^ 2 < p ∧ p < (38 + 1) ^ 2 :=
  ⟨1447, by norm_num, by norm_num, by norm_num⟩
private theorem exists_39 : ∃ p : ℕ, p.Prime ∧ 39 ^ 2 < p ∧ p < (39 + 1) ^ 2 :=
  ⟨1523, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40 : ∃ p : ℕ, p.Prime ∧ 40 ^ 2 < p ∧ p < (40 + 1) ^ 2 :=
  ⟨1601, by norm_num, by norm_num, by norm_num⟩
private theorem exists_41 : ∃ p : ℕ, p.Prime ∧ 41 ^ 2 < p ∧ p < (41 + 1) ^ 2 :=
  ⟨1693, by norm_num, by norm_num, by norm_num⟩
private theorem exists_42 : ∃ p : ℕ, p.Prime ∧ 42 ^ 2 < p ∧ p < (42 + 1) ^ 2 :=
  ⟨1777, by norm_num, by norm_num, by norm_num⟩
private theorem exists_43 : ∃ p : ℕ, p.Prime ∧ 43 ^ 2 < p ∧ p < (43 + 1) ^ 2 :=
  ⟨1861, by norm_num, by norm_num, by norm_num⟩
private theorem exists_44 : ∃ p : ℕ, p.Prime ∧ 44 ^ 2 < p ∧ p < (44 + 1) ^ 2 :=
  ⟨1949, by norm_num, by norm_num, by norm_num⟩
private theorem exists_45 : ∃ p : ℕ, p.Prime ∧ 45 ^ 2 < p ∧ p < (45 + 1) ^ 2 :=
  ⟨2027, by norm_num, by norm_num, by norm_num⟩
private theorem exists_46 : ∃ p : ℕ, p.Prime ∧ 46 ^ 2 < p ∧ p < (46 + 1) ^ 2 :=
  ⟨2129, by norm_num, by norm_num, by norm_num⟩
private theorem exists_47 : ∃ p : ℕ, p.Prime ∧ 47 ^ 2 < p ∧ p < (47 + 1) ^ 2 :=
  ⟨2213, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48 : ∃ p : ℕ, p.Prime ∧ 48 ^ 2 < p ∧ p < (48 + 1) ^ 2 :=
  ⟨2309, by norm_num, by norm_num, by norm_num⟩
private theorem exists_49 : ∃ p : ℕ, p.Prime ∧ 49 ^ 2 < p ∧ p < (49 + 1) ^ 2 :=
  ⟨2411, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50 : ∃ p : ℕ, p.Prime ∧ 50 ^ 2 < p ∧ p < (50 + 1) ^ 2 :=
  ⟨2503, by norm_num, by norm_num, by norm_num⟩
private theorem exists_51 : ∃ p : ℕ, p.Prime ∧ 51 ^ 2 < p ∧ p < (51 + 1) ^ 2 :=
  ⟨2609, by norm_num, by norm_num, by norm_num⟩
private theorem exists_52 : ∃ p : ℕ, p.Prime ∧ 52 ^ 2 < p ∧ p < (52 + 1) ^ 2 :=
  ⟨2707, by norm_num, by norm_num, by norm_num⟩
private theorem exists_53 : ∃ p : ℕ, p.Prime ∧ 53 ^ 2 < p ∧ p < (53 + 1) ^ 2 :=
  ⟨2819, by norm_num, by norm_num, by norm_num⟩
private theorem exists_54 : ∃ p : ℕ, p.Prime ∧ 54 ^ 2 < p ∧ p < (54 + 1) ^ 2 :=
  ⟨2917, by norm_num, by norm_num, by norm_num⟩
private theorem exists_55 : ∃ p : ℕ, p.Prime ∧ 55 ^ 2 < p ∧ p < (55 + 1) ^ 2 :=
  ⟨3037, by norm_num, by norm_num, by norm_num⟩
private theorem exists_56 : ∃ p : ℕ, p.Prime ∧ 56 ^ 2 < p ∧ p < (56 + 1) ^ 2 :=
  ⟨3137, by norm_num, by norm_num, by norm_num⟩
private theorem exists_57 : ∃ p : ℕ, p.Prime ∧ 57 ^ 2 < p ∧ p < (57 + 1) ^ 2 :=
  ⟨3251, by norm_num, by norm_num, by norm_num⟩
private theorem exists_58 : ∃ p : ℕ, p.Prime ∧ 58 ^ 2 < p ∧ p < (58 + 1) ^ 2 :=
  ⟨3371, by norm_num, by norm_num, by norm_num⟩
private theorem exists_59 : ∃ p : ℕ, p.Prime ∧ 59 ^ 2 < p ∧ p < (59 + 1) ^ 2 :=
  ⟨3491, by norm_num, by norm_num, by norm_num⟩
private theorem exists_60 : ∃ p : ℕ, p.Prime ∧ 60 ^ 2 < p ∧ p < (60 + 1) ^ 2 :=
  ⟨3607, by norm_num, by norm_num, by norm_num⟩
private theorem exists_61 : ∃ p : ℕ, p.Prime ∧ 61 ^ 2 < p ∧ p < (61 + 1) ^ 2 :=
  ⟨3727, by norm_num, by norm_num, by norm_num⟩
private theorem exists_62 : ∃ p : ℕ, p.Prime ∧ 62 ^ 2 < p ∧ p < (62 + 1) ^ 2 :=
  ⟨3847, by norm_num, by norm_num, by norm_num⟩
private theorem exists_63 : ∃ p : ℕ, p.Prime ∧ 63 ^ 2 < p ∧ p < (63 + 1) ^ 2 :=
  ⟨3989, by norm_num, by norm_num, by norm_num⟩
private theorem exists_64 : ∃ p : ℕ, p.Prime ∧ 64 ^ 2 < p ∧ p < (64 + 1) ^ 2 :=
  ⟨4099, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65 : ∃ p : ℕ, p.Prime ∧ 65 ^ 2 < p ∧ p < (65 + 1) ^ 2 :=
  ⟨4229, by norm_num, by norm_num, by norm_num⟩
private theorem exists_66 : ∃ p : ℕ, p.Prime ∧ 66 ^ 2 < p ∧ p < (66 + 1) ^ 2 :=
  ⟨4357, by norm_num, by norm_num, by norm_num⟩
private theorem exists_67 : ∃ p : ℕ, p.Prime ∧ 67 ^ 2 < p ∧ p < (67 + 1) ^ 2 :=
  ⟨4493, by norm_num, by norm_num, by norm_num⟩
private theorem exists_68 : ∃ p : ℕ, p.Prime ∧ 68 ^ 2 < p ∧ p < (68 + 1) ^ 2 :=
  ⟨4637, by norm_num, by norm_num, by norm_num⟩
private theorem exists_69 : ∃ p : ℕ, p.Prime ∧ 69 ^ 2 < p ∧ p < (69 + 1) ^ 2 :=
  ⟨4783, by norm_num, by norm_num, by norm_num⟩
private theorem exists_70 : ∃ p : ℕ, p.Prime ∧ 70 ^ 2 < p ∧ p < (70 + 1) ^ 2 :=
  ⟨4903, by norm_num, by norm_num, by norm_num⟩
private theorem exists_71 : ∃ p : ℕ, p.Prime ∧ 71 ^ 2 < p ∧ p < (71 + 1) ^ 2 :=
  ⟨5051, by norm_num, by norm_num, by norm_num⟩
private theorem exists_72 : ∃ p : ℕ, p.Prime ∧ 72 ^ 2 < p ∧ p < (72 + 1) ^ 2 :=
  ⟨5189, by norm_num, by norm_num, by norm_num⟩
private theorem exists_73 : ∃ p : ℕ, p.Prime ∧ 73 ^ 2 < p ∧ p < (73 + 1) ^ 2 :=
  ⟨5333, by norm_num, by norm_num, by norm_num⟩
private theorem exists_74 : ∃ p : ℕ, p.Prime ∧ 74 ^ 2 < p ∧ p < (74 + 1) ^ 2 :=
  ⟨5477, by norm_num, by norm_num, by norm_num⟩
private theorem exists_75 : ∃ p : ℕ, p.Prime ∧ 75 ^ 2 < p ∧ p < (75 + 1) ^ 2 :=
  ⟨5639, by norm_num, by norm_num, by norm_num⟩
private theorem exists_76 : ∃ p : ℕ, p.Prime ∧ 76 ^ 2 < p ∧ p < (76 + 1) ^ 2 :=
  ⟨5779, by norm_num, by norm_num, by norm_num⟩
private theorem exists_77 : ∃ p : ℕ, p.Prime ∧ 77 ^ 2 < p ∧ p < (77 + 1) ^ 2 :=
  ⟨5939, by norm_num, by norm_num, by norm_num⟩
private theorem exists_78 : ∃ p : ℕ, p.Prime ∧ 78 ^ 2 < p ∧ p < (78 + 1) ^ 2 :=
  ⟨6089, by norm_num, by norm_num, by norm_num⟩
private theorem exists_79 : ∃ p : ℕ, p.Prime ∧ 79 ^ 2 < p ∧ p < (79 + 1) ^ 2 :=
  ⟨6247, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80 : ∃ p : ℕ, p.Prime ∧ 80 ^ 2 < p ∧ p < (80 + 1) ^ 2 :=
  ⟨6421, by norm_num, by norm_num, by norm_num⟩
private theorem exists_81 : ∃ p : ℕ, p.Prime ∧ 81 ^ 2 < p ∧ p < (81 + 1) ^ 2 :=
  ⟨6563, by norm_num, by norm_num, by norm_num⟩
private theorem exists_82 : ∃ p : ℕ, p.Prime ∧ 82 ^ 2 < p ∧ p < (82 + 1) ^ 2 :=
  ⟨6733, by norm_num, by norm_num, by norm_num⟩
private theorem exists_83 : ∃ p : ℕ, p.Prime ∧ 83 ^ 2 < p ∧ p < (83 + 1) ^ 2 :=
  ⟨6899, by norm_num, by norm_num, by norm_num⟩
private theorem exists_84 : ∃ p : ℕ, p.Prime ∧ 84 ^ 2 < p ∧ p < (84 + 1) ^ 2 :=
  ⟨7057, by norm_num, by norm_num, by norm_num⟩
private theorem exists_85 : ∃ p : ℕ, p.Prime ∧ 85 ^ 2 < p ∧ p < (85 + 1) ^ 2 :=
  ⟨7229, by norm_num, by norm_num, by norm_num⟩
private theorem exists_86 : ∃ p : ℕ, p.Prime ∧ 86 ^ 2 < p ∧ p < (86 + 1) ^ 2 :=
  ⟨7411, by norm_num, by norm_num, by norm_num⟩
private theorem exists_87 : ∃ p : ℕ, p.Prime ∧ 87 ^ 2 < p ∧ p < (87 + 1) ^ 2 :=
  ⟨7573, by norm_num, by norm_num, by norm_num⟩
private theorem exists_88 : ∃ p : ℕ, p.Prime ∧ 88 ^ 2 < p ∧ p < (88 + 1) ^ 2 :=
  ⟨7753, by norm_num, by norm_num, by norm_num⟩
private theorem exists_89 : ∃ p : ℕ, p.Prime ∧ 89 ^ 2 < p ∧ p < (89 + 1) ^ 2 :=
  ⟨7927, by norm_num, by norm_num, by norm_num⟩
private theorem exists_90 : ∃ p : ℕ, p.Prime ∧ 90 ^ 2 < p ∧ p < (90 + 1) ^ 2 :=
  ⟨8101, by norm_num, by norm_num, by norm_num⟩
private theorem exists_91 : ∃ p : ℕ, p.Prime ∧ 91 ^ 2 < p ∧ p < (91 + 1) ^ 2 :=
  ⟨8287, by norm_num, by norm_num, by norm_num⟩
private theorem exists_92 : ∃ p : ℕ, p.Prime ∧ 92 ^ 2 < p ∧ p < (92 + 1) ^ 2 :=
  ⟨8467, by norm_num, by norm_num, by norm_num⟩
private theorem exists_93 : ∃ p : ℕ, p.Prime ∧ 93 ^ 2 < p ∧ p < (93 + 1) ^ 2 :=
  ⟨8663, by norm_num, by norm_num, by norm_num⟩
private theorem exists_94 : ∃ p : ℕ, p.Prime ∧ 94 ^ 2 < p ∧ p < (94 + 1) ^ 2 :=
  ⟨8837, by norm_num, by norm_num, by norm_num⟩
private theorem exists_95 : ∃ p : ℕ, p.Prime ∧ 95 ^ 2 < p ∧ p < (95 + 1) ^ 2 :=
  ⟨9029, by norm_num, by norm_num, by norm_num⟩
private theorem exists_96 : ∃ p : ℕ, p.Prime ∧ 96 ^ 2 < p ∧ p < (96 + 1) ^ 2 :=
  ⟨9221, by norm_num, by norm_num, by norm_num⟩
private theorem exists_97 : ∃ p : ℕ, p.Prime ∧ 97 ^ 2 < p ∧ p < (97 + 1) ^ 2 :=
  ⟨9413, by norm_num, by norm_num, by norm_num⟩
private theorem exists_98 : ∃ p : ℕ, p.Prime ∧ 98 ^ 2 < p ∧ p < (98 + 1) ^ 2 :=
  ⟨9613, by norm_num, by norm_num, by norm_num⟩
private theorem exists_99 : ∃ p : ℕ, p.Prime ∧ 99 ^ 2 < p ∧ p < (99 + 1) ^ 2 :=
  ⟨9803, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100 : ∃ p : ℕ, p.Prime ∧ 100 ^ 2 < p ∧ p < (100 + 1) ^ 2 :=
  ⟨10007, by norm_num, by norm_num, by norm_num⟩
private theorem exists_101 : ∃ p : ℕ, p.Prime ∧ 101 ^ 2 < p ∧ p < (101 + 1) ^ 2 :=
  ⟨10211, by norm_num, by norm_num, by norm_num⟩
private theorem exists_102 : ∃ p : ℕ, p.Prime ∧ 102 ^ 2 < p ∧ p < (102 + 1) ^ 2 :=
  ⟨10427, by norm_num, by norm_num, by norm_num⟩
private theorem exists_103 : ∃ p : ℕ, p.Prime ∧ 103 ^ 2 < p ∧ p < (103 + 1) ^ 2 :=
  ⟨10613, by norm_num, by norm_num, by norm_num⟩
private theorem exists_104 : ∃ p : ℕ, p.Prime ∧ 104 ^ 2 < p ∧ p < (104 + 1) ^ 2 :=
  ⟨10831, by norm_num, by norm_num, by norm_num⟩
private theorem exists_105 : ∃ p : ℕ, p.Prime ∧ 105 ^ 2 < p ∧ p < (105 + 1) ^ 2 :=
  ⟨11027, by norm_num, by norm_num, by norm_num⟩
private theorem exists_106 : ∃ p : ℕ, p.Prime ∧ 106 ^ 2 < p ∧ p < (106 + 1) ^ 2 :=
  ⟨11239, by norm_num, by norm_num, by norm_num⟩
private theorem exists_107 : ∃ p : ℕ, p.Prime ∧ 107 ^ 2 < p ∧ p < (107 + 1) ^ 2 :=
  ⟨11467, by norm_num, by norm_num, by norm_num⟩
private theorem exists_108 : ∃ p : ℕ, p.Prime ∧ 108 ^ 2 < p ∧ p < (108 + 1) ^ 2 :=
  ⟨11677, by norm_num, by norm_num, by norm_num⟩
private theorem exists_109 : ∃ p : ℕ, p.Prime ∧ 109 ^ 2 < p ∧ p < (109 + 1) ^ 2 :=
  ⟨11887, by norm_num, by norm_num, by norm_num⟩
private theorem exists_110 : ∃ p : ℕ, p.Prime ∧ 110 ^ 2 < p ∧ p < (110 + 1) ^ 2 :=
  ⟨12101, by norm_num, by norm_num, by norm_num⟩
private theorem exists_111 : ∃ p : ℕ, p.Prime ∧ 111 ^ 2 < p ∧ p < (111 + 1) ^ 2 :=
  ⟨12323, by norm_num, by norm_num, by norm_num⟩
private theorem exists_112 : ∃ p : ℕ, p.Prime ∧ 112 ^ 2 < p ∧ p < (112 + 1) ^ 2 :=
  ⟨12547, by norm_num, by norm_num, by norm_num⟩
private theorem exists_113 : ∃ p : ℕ, p.Prime ∧ 113 ^ 2 < p ∧ p < (113 + 1) ^ 2 :=
  ⟨12781, by norm_num, by norm_num, by norm_num⟩
private theorem exists_114 : ∃ p : ℕ, p.Prime ∧ 114 ^ 2 < p ∧ p < (114 + 1) ^ 2 :=
  ⟨13001, by norm_num, by norm_num, by norm_num⟩
private theorem exists_115 : ∃ p : ℕ, p.Prime ∧ 115 ^ 2 < p ∧ p < (115 + 1) ^ 2 :=
  ⟨13229, by norm_num, by norm_num, by norm_num⟩
private theorem exists_116 : ∃ p : ℕ, p.Prime ∧ 116 ^ 2 < p ∧ p < (116 + 1) ^ 2 :=
  ⟨13457, by norm_num, by norm_num, by norm_num⟩
private theorem exists_117 : ∃ p : ℕ, p.Prime ∧ 117 ^ 2 < p ∧ p < (117 + 1) ^ 2 :=
  ⟨13691, by norm_num, by norm_num, by norm_num⟩
private theorem exists_118 : ∃ p : ℕ, p.Prime ∧ 118 ^ 2 < p ∧ p < (118 + 1) ^ 2 :=
  ⟨13931, by norm_num, by norm_num, by norm_num⟩
private theorem exists_119 : ∃ p : ℕ, p.Prime ∧ 119 ^ 2 < p ∧ p < (119 + 1) ^ 2 :=
  ⟨14173, by norm_num, by norm_num, by norm_num⟩
private theorem exists_120 : ∃ p : ℕ, p.Prime ∧ 120 ^ 2 < p ∧ p < (120 + 1) ^ 2 :=
  ⟨14401, by norm_num, by norm_num, by norm_num⟩
private theorem exists_121 : ∃ p : ℕ, p.Prime ∧ 121 ^ 2 < p ∧ p < (121 + 1) ^ 2 :=
  ⟨14653, by norm_num, by norm_num, by norm_num⟩
private theorem exists_122 : ∃ p : ℕ, p.Prime ∧ 122 ^ 2 < p ∧ p < (122 + 1) ^ 2 :=
  ⟨14887, by norm_num, by norm_num, by norm_num⟩
private theorem exists_123 : ∃ p : ℕ, p.Prime ∧ 123 ^ 2 < p ∧ p < (123 + 1) ^ 2 :=
  ⟨15131, by norm_num, by norm_num, by norm_num⟩
private theorem exists_124 : ∃ p : ℕ, p.Prime ∧ 124 ^ 2 < p ∧ p < (124 + 1) ^ 2 :=
  ⟨15377, by norm_num, by norm_num, by norm_num⟩
private theorem exists_125 : ∃ p : ℕ, p.Prime ∧ 125 ^ 2 < p ∧ p < (125 + 1) ^ 2 :=
  ⟨15629, by norm_num, by norm_num, by norm_num⟩
private theorem exists_126 : ∃ p : ℕ, p.Prime ∧ 126 ^ 2 < p ∧ p < (126 + 1) ^ 2 :=
  ⟨15877, by norm_num, by norm_num, by norm_num⟩
private theorem exists_127 : ∃ p : ℕ, p.Prime ∧ 127 ^ 2 < p ∧ p < (127 + 1) ^ 2 :=
  ⟨16139, by norm_num, by norm_num, by norm_num⟩
private theorem exists_128 : ∃ p : ℕ, p.Prime ∧ 128 ^ 2 < p ∧ p < (128 + 1) ^ 2 :=
  ⟨16411, by norm_num, by norm_num, by norm_num⟩
private theorem exists_129 : ∃ p : ℕ, p.Prime ∧ 129 ^ 2 < p ∧ p < (129 + 1) ^ 2 :=
  ⟨16649, by norm_num, by norm_num, by norm_num⟩
private theorem exists_130 : ∃ p : ℕ, p.Prime ∧ 130 ^ 2 < p ∧ p < (130 + 1) ^ 2 :=
  ⟨16901, by norm_num, by norm_num, by norm_num⟩
private theorem exists_131 : ∃ p : ℕ, p.Prime ∧ 131 ^ 2 < p ∧ p < (131 + 1) ^ 2 :=
  ⟨17167, by norm_num, by norm_num, by norm_num⟩
private theorem exists_132 : ∃ p : ℕ, p.Prime ∧ 132 ^ 2 < p ∧ p < (132 + 1) ^ 2 :=
  ⟨17431, by norm_num, by norm_num, by norm_num⟩
private theorem exists_133 : ∃ p : ℕ, p.Prime ∧ 133 ^ 2 < p ∧ p < (133 + 1) ^ 2 :=
  ⟨17707, by norm_num, by norm_num, by norm_num⟩
private theorem exists_134 : ∃ p : ℕ, p.Prime ∧ 134 ^ 2 < p ∧ p < (134 + 1) ^ 2 :=
  ⟨17957, by norm_num, by norm_num, by norm_num⟩
private theorem exists_135 : ∃ p : ℕ, p.Prime ∧ 135 ^ 2 < p ∧ p < (135 + 1) ^ 2 :=
  ⟨18229, by norm_num, by norm_num, by norm_num⟩
private theorem exists_136 : ∃ p : ℕ, p.Prime ∧ 136 ^ 2 < p ∧ p < (136 + 1) ^ 2 :=
  ⟨18503, by norm_num, by norm_num, by norm_num⟩
private theorem exists_137 : ∃ p : ℕ, p.Prime ∧ 137 ^ 2 < p ∧ p < (137 + 1) ^ 2 :=
  ⟨18773, by norm_num, by norm_num, by norm_num⟩
private theorem exists_138 : ∃ p : ℕ, p.Prime ∧ 138 ^ 2 < p ∧ p < (138 + 1) ^ 2 :=
  ⟨19051, by norm_num, by norm_num, by norm_num⟩
private theorem exists_139 : ∃ p : ℕ, p.Prime ∧ 139 ^ 2 < p ∧ p < (139 + 1) ^ 2 :=
  ⟨19333, by norm_num, by norm_num, by norm_num⟩
private theorem exists_140 : ∃ p : ℕ, p.Prime ∧ 140 ^ 2 < p ∧ p < (140 + 1) ^ 2 :=
  ⟨19603, by norm_num, by norm_num, by norm_num⟩
private theorem exists_141 : ∃ p : ℕ, p.Prime ∧ 141 ^ 2 < p ∧ p < (141 + 1) ^ 2 :=
  ⟨19889, by norm_num, by norm_num, by norm_num⟩
private theorem exists_142 : ∃ p : ℕ, p.Prime ∧ 142 ^ 2 < p ∧ p < (142 + 1) ^ 2 :=
  ⟨20173, by norm_num, by norm_num, by norm_num⟩
private theorem exists_143 : ∃ p : ℕ, p.Prime ∧ 143 ^ 2 < p ∧ p < (143 + 1) ^ 2 :=
  ⟨20477, by norm_num, by norm_num, by norm_num⟩
private theorem exists_144 : ∃ p : ℕ, p.Prime ∧ 144 ^ 2 < p ∧ p < (144 + 1) ^ 2 :=
  ⟨20743, by norm_num, by norm_num, by norm_num⟩
private theorem exists_145 : ∃ p : ℕ, p.Prime ∧ 145 ^ 2 < p ∧ p < (145 + 1) ^ 2 :=
  ⟨21031, by norm_num, by norm_num, by norm_num⟩
private theorem exists_146 : ∃ p : ℕ, p.Prime ∧ 146 ^ 2 < p ∧ p < (146 + 1) ^ 2 :=
  ⟨21317, by norm_num, by norm_num, by norm_num⟩
private theorem exists_147 : ∃ p : ℕ, p.Prime ∧ 147 ^ 2 < p ∧ p < (147 + 1) ^ 2 :=
  ⟨21611, by norm_num, by norm_num, by norm_num⟩
private theorem exists_148 : ∃ p : ℕ, p.Prime ∧ 148 ^ 2 < p ∧ p < (148 + 1) ^ 2 :=
  ⟨21911, by norm_num, by norm_num, by norm_num⟩
private theorem exists_149 : ∃ p : ℕ, p.Prime ∧ 149 ^ 2 < p ∧ p < (149 + 1) ^ 2 :=
  ⟨22229, by norm_num, by norm_num, by norm_num⟩
private theorem exists_150 : ∃ p : ℕ, p.Prime ∧ 150 ^ 2 < p ∧ p < (150 + 1) ^ 2 :=
  ⟨22501, by norm_num, by norm_num, by norm_num⟩
private theorem exists_151 : ∃ p : ℕ, p.Prime ∧ 151 ^ 2 < p ∧ p < (151 + 1) ^ 2 :=
  ⟨22807, by norm_num, by norm_num, by norm_num⟩
private theorem exists_152 : ∃ p : ℕ, p.Prime ∧ 152 ^ 2 < p ∧ p < (152 + 1) ^ 2 :=
  ⟨23117, by norm_num, by norm_num, by norm_num⟩
private theorem exists_153 : ∃ p : ℕ, p.Prime ∧ 153 ^ 2 < p ∧ p < (153 + 1) ^ 2 :=
  ⟨23417, by norm_num, by norm_num, by norm_num⟩
private theorem exists_154 : ∃ p : ℕ, p.Prime ∧ 154 ^ 2 < p ∧ p < (154 + 1) ^ 2 :=
  ⟨23719, by norm_num, by norm_num, by norm_num⟩
private theorem exists_155 : ∃ p : ℕ, p.Prime ∧ 155 ^ 2 < p ∧ p < (155 + 1) ^ 2 :=
  ⟨24029, by norm_num, by norm_num, by norm_num⟩
private theorem exists_156 : ∃ p : ℕ, p.Prime ∧ 156 ^ 2 < p ∧ p < (156 + 1) ^ 2 :=
  ⟨24337, by norm_num, by norm_num, by norm_num⟩
private theorem exists_157 : ∃ p : ℕ, p.Prime ∧ 157 ^ 2 < p ∧ p < (157 + 1) ^ 2 :=
  ⟨24659, by norm_num, by norm_num, by norm_num⟩
private theorem exists_158 : ∃ p : ℕ, p.Prime ∧ 158 ^ 2 < p ∧ p < (158 + 1) ^ 2 :=
  ⟨24967, by norm_num, by norm_num, by norm_num⟩
private theorem exists_159 : ∃ p : ℕ, p.Prime ∧ 159 ^ 2 < p ∧ p < (159 + 1) ^ 2 :=
  ⟨25301, by norm_num, by norm_num, by norm_num⟩
private theorem exists_160 : ∃ p : ℕ, p.Prime ∧ 160 ^ 2 < p ∧ p < (160 + 1) ^ 2 :=
  ⟨25601, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_1_20 (N : ℕ) (hlo : 1 ≤ N) (hhi : N ≤ 20) :
    ∃ p : ℕ, p.Prime ∧ N ^ 2 < p ∧ p < (N + 1) ^ 2 := by
  interval_cases N
  · exact exists_1
  · exact exists_2
  · exact exists_3
  · exact exists_4
  · exact exists_5
  · exact exists_6
  · exact exists_7
  · exact exists_8
  · exact exists_9
  · exact exists_10
  · exact exists_11
  · exact exists_12
  · exact exists_13
  · exact exists_14
  · exact exists_15
  · exact exists_16
  · exact exists_17
  · exact exists_18
  · exact exists_19
  · exact exists_20
private theorem exists_block_21_40 (N : ℕ) (hlo : 21 ≤ N) (hhi : N ≤ 40) :
    ∃ p : ℕ, p.Prime ∧ N ^ 2 < p ∧ p < (N + 1) ^ 2 := by
  interval_cases N
  · exact exists_21
  · exact exists_22
  · exact exists_23
  · exact exists_24
  · exact exists_25
  · exact exists_26
  · exact exists_27
  · exact exists_28
  · exact exists_29
  · exact exists_30
  · exact exists_31
  · exact exists_32
  · exact exists_33
  · exact exists_34
  · exact exists_35
  · exact exists_36
  · exact exists_37
  · exact exists_38
  · exact exists_39
  · exact exists_40
private theorem exists_block_41_60 (N : ℕ) (hlo : 41 ≤ N) (hhi : N ≤ 60) :
    ∃ p : ℕ, p.Prime ∧ N ^ 2 < p ∧ p < (N + 1) ^ 2 := by
  interval_cases N
  · exact exists_41
  · exact exists_42
  · exact exists_43
  · exact exists_44
  · exact exists_45
  · exact exists_46
  · exact exists_47
  · exact exists_48
  · exact exists_49
  · exact exists_50
  · exact exists_51
  · exact exists_52
  · exact exists_53
  · exact exists_54
  · exact exists_55
  · exact exists_56
  · exact exists_57
  · exact exists_58
  · exact exists_59
  · exact exists_60
private theorem exists_block_61_80 (N : ℕ) (hlo : 61 ≤ N) (hhi : N ≤ 80) :
    ∃ p : ℕ, p.Prime ∧ N ^ 2 < p ∧ p < (N + 1) ^ 2 := by
  interval_cases N
  · exact exists_61
  · exact exists_62
  · exact exists_63
  · exact exists_64
  · exact exists_65
  · exact exists_66
  · exact exists_67
  · exact exists_68
  · exact exists_69
  · exact exists_70
  · exact exists_71
  · exact exists_72
  · exact exists_73
  · exact exists_74
  · exact exists_75
  · exact exists_76
  · exact exists_77
  · exact exists_78
  · exact exists_79
  · exact exists_80
private theorem exists_block_81_100 (N : ℕ) (hlo : 81 ≤ N) (hhi : N ≤ 100) :
    ∃ p : ℕ, p.Prime ∧ N ^ 2 < p ∧ p < (N + 1) ^ 2 := by
  interval_cases N
  · exact exists_81
  · exact exists_82
  · exact exists_83
  · exact exists_84
  · exact exists_85
  · exact exists_86
  · exact exists_87
  · exact exists_88
  · exact exists_89
  · exact exists_90
  · exact exists_91
  · exact exists_92
  · exact exists_93
  · exact exists_94
  · exact exists_95
  · exact exists_96
  · exact exists_97
  · exact exists_98
  · exact exists_99
  · exact exists_100
private theorem exists_block_101_120 (N : ℕ) (hlo : 101 ≤ N) (hhi : N ≤ 120) :
    ∃ p : ℕ, p.Prime ∧ N ^ 2 < p ∧ p < (N + 1) ^ 2 := by
  interval_cases N
  · exact exists_101
  · exact exists_102
  · exact exists_103
  · exact exists_104
  · exact exists_105
  · exact exists_106
  · exact exists_107
  · exact exists_108
  · exact exists_109
  · exact exists_110
  · exact exists_111
  · exact exists_112
  · exact exists_113
  · exact exists_114
  · exact exists_115
  · exact exists_116
  · exact exists_117
  · exact exists_118
  · exact exists_119
  · exact exists_120
private theorem exists_block_121_140 (N : ℕ) (hlo : 121 ≤ N) (hhi : N ≤ 140) :
    ∃ p : ℕ, p.Prime ∧ N ^ 2 < p ∧ p < (N + 1) ^ 2 := by
  interval_cases N
  · exact exists_121
  · exact exists_122
  · exact exists_123
  · exact exists_124
  · exact exists_125
  · exact exists_126
  · exact exists_127
  · exact exists_128
  · exact exists_129
  · exact exists_130
  · exact exists_131
  · exact exists_132
  · exact exists_133
  · exact exists_134
  · exact exists_135
  · exact exists_136
  · exact exists_137
  · exact exists_138
  · exact exists_139
  · exact exists_140
private theorem exists_block_141_160 (N : ℕ) (hlo : 141 ≤ N) (hhi : N ≤ 160) :
    ∃ p : ℕ, p.Prime ∧ N ^ 2 < p ∧ p < (N + 1) ^ 2 := by
  interval_cases N
  · exact exists_141
  · exact exists_142
  · exact exists_143
  · exact exists_144
  · exact exists_145
  · exact exists_146
  · exact exists_147
  · exact exists_148
  · exact exists_149
  · exact exists_150
  · exact exists_151
  · exact exists_152
  · exact exists_153
  · exact exists_154
  · exact exists_155
  · exact exists_156
  · exact exists_157
  · exact exists_158
  · exact exists_159
  · exact exists_160

private theorem exists_of_range (N : ℕ) (hlo : 1 ≤ N) (hN : N ≤ 160) :
    ∃ p : ℕ, p.Prime ∧ N ^ 2 < p ∧ p < (N + 1) ^ 2 := by
  rcases Nat.lt_or_ge N 21 with h21 | h21
  · exact exists_block_1_20 N hlo (Nat.lt_succ_iff.mp h21)
  rcases Nat.lt_or_ge N 41 with h41 | h41
  · exact exists_block_21_40 N h21 (Nat.lt_succ_iff.mp h41)
  rcases Nat.lt_or_ge N 61 with h61 | h61
  · exact exists_block_41_60 N h41 (Nat.lt_succ_iff.mp h61)
  rcases Nat.lt_or_ge N 81 with h81 | h81
  · exact exists_block_61_80 N h61 (Nat.lt_succ_iff.mp h81)
  rcases Nat.lt_or_ge N 101 with h101 | h101
  · exact exists_block_81_100 N h81 (Nat.lt_succ_iff.mp h101)
  rcases Nat.lt_or_ge N 121 with h121 | h121
  · exact exists_block_101_120 N h101 (Nat.lt_succ_iff.mp h121)
  rcases Nat.lt_or_ge N 141 with h141 | h141
  · exact exists_block_121_140 N h121 (Nat.lt_succ_iff.mp h141)
  exact exists_block_141_160 N h141 hN

def H1 : Prop :=
  ∀ N : ℕ, 1 ≤ N → N ≤ 160 → ∃ p : ℕ, p.Prime ∧ N ^ 2 < p ∧ p < (N + 1) ^ 2

def H2 : Prop :=
  ∀ N : ℕ, 160 < N → N < 10 ^ 12 → ∃ p : ℕ, p.Prime ∧ N ^ 2 < p ∧ p < (N + 1) ^ 2

theorem H1_holds : H1 := by
  intro N hlo hhi
  exact exists_of_range N hlo hhi

theorem main : H1 → H2 → OMA.R_oeis_a053001_R2.H1 := by
  intro h1 h2 N hlo hhi
  rcases Nat.lt_or_ge 160 N with h | h
  · exact h2 N h hhi
  · exact h1 N hlo h

end OMA.R_oeis_a053001_R2_H1_R1
