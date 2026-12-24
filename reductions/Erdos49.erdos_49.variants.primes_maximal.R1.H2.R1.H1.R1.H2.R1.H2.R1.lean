import OMAReductions.R_Erdos49_erdos_49_variants_primes_maximal_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-
  Every n with 2 ≤ n ≤ 151: there is a prime r with n·n < r < n(n + 1).
  The leftover is every n > 151.
-/

namespace OMA.R_Erdos49_erdos_49_variants_primes_maximal_R1_H2_R1_H1_R1_H2_R1_H2_R1

private theorem exists_2 : ∃ r : ℕ, r.Prime ∧ 2 * 2 < r ∧ r < 2 * (2 + 1) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3 : ∃ r : ℕ, r.Prime ∧ 3 * 3 < r ∧ r < 3 * (3 + 1) :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4 : ∃ r : ℕ, r.Prime ∧ 4 * 4 < r ∧ r < 4 * (4 + 1) :=
  ⟨17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5 : ∃ r : ℕ, r.Prime ∧ 5 * 5 < r ∧ r < 5 * (5 + 1) :=
  ⟨29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6 : ∃ r : ℕ, r.Prime ∧ 6 * 6 < r ∧ r < 6 * (6 + 1) :=
  ⟨37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_7 : ∃ r : ℕ, r.Prime ∧ 7 * 7 < r ∧ r < 7 * (7 + 1) :=
  ⟨53, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8 : ∃ r : ℕ, r.Prime ∧ 8 * 8 < r ∧ r < 8 * (8 + 1) :=
  ⟨67, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9 : ∃ r : ℕ, r.Prime ∧ 9 * 9 < r ∧ r < 9 * (9 + 1) :=
  ⟨83, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10 : ∃ r : ℕ, r.Prime ∧ 10 * 10 < r ∧ r < 10 * (10 + 1) :=
  ⟨101, by norm_num, by norm_num, by norm_num⟩
private theorem exists_11 : ∃ r : ℕ, r.Prime ∧ 11 * 11 < r ∧ r < 11 * (11 + 1) :=
  ⟨127, by norm_num, by norm_num, by norm_num⟩
private theorem exists_12 : ∃ r : ℕ, r.Prime ∧ 12 * 12 < r ∧ r < 12 * (12 + 1) :=
  ⟨149, by norm_num, by norm_num, by norm_num⟩
private theorem exists_13 : ∃ r : ℕ, r.Prime ∧ 13 * 13 < r ∧ r < 13 * (13 + 1) :=
  ⟨173, by norm_num, by norm_num, by norm_num⟩
private theorem exists_14 : ∃ r : ℕ, r.Prime ∧ 14 * 14 < r ∧ r < 14 * (14 + 1) :=
  ⟨197, by norm_num, by norm_num, by norm_num⟩
private theorem exists_15 : ∃ r : ℕ, r.Prime ∧ 15 * 15 < r ∧ r < 15 * (15 + 1) :=
  ⟨227, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16 : ∃ r : ℕ, r.Prime ∧ 16 * 16 < r ∧ r < 16 * (16 + 1) :=
  ⟨257, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17 : ∃ r : ℕ, r.Prime ∧ 17 * 17 < r ∧ r < 17 * (17 + 1) :=
  ⟨293, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18 : ∃ r : ℕ, r.Prime ∧ 18 * 18 < r ∧ r < 18 * (18 + 1) :=
  ⟨331, by norm_num, by norm_num, by norm_num⟩
private theorem exists_19 : ∃ r : ℕ, r.Prime ∧ 19 * 19 < r ∧ r < 19 * (19 + 1) :=
  ⟨367, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20 : ∃ r : ℕ, r.Prime ∧ 20 * 20 < r ∧ r < 20 * (20 + 1) :=
  ⟨401, by norm_num, by norm_num, by norm_num⟩
private theorem exists_21 : ∃ r : ℕ, r.Prime ∧ 21 * 21 < r ∧ r < 21 * (21 + 1) :=
  ⟨443, by norm_num, by norm_num, by norm_num⟩
private theorem exists_22 : ∃ r : ℕ, r.Prime ∧ 22 * 22 < r ∧ r < 22 * (22 + 1) :=
  ⟨487, by norm_num, by norm_num, by norm_num⟩
private theorem exists_23 : ∃ r : ℕ, r.Prime ∧ 23 * 23 < r ∧ r < 23 * (23 + 1) :=
  ⟨541, by norm_num, by norm_num, by norm_num⟩
private theorem exists_24 : ∃ r : ℕ, r.Prime ∧ 24 * 24 < r ∧ r < 24 * (24 + 1) :=
  ⟨577, by norm_num, by norm_num, by norm_num⟩
private theorem exists_25 : ∃ r : ℕ, r.Prime ∧ 25 * 25 < r ∧ r < 25 * (25 + 1) :=
  ⟨631, by norm_num, by norm_num, by norm_num⟩
private theorem exists_26 : ∃ r : ℕ, r.Prime ∧ 26 * 26 < r ∧ r < 26 * (26 + 1) :=
  ⟨677, by norm_num, by norm_num, by norm_num⟩
private theorem exists_27 : ∃ r : ℕ, r.Prime ∧ 27 * 27 < r ∧ r < 27 * (27 + 1) :=
  ⟨733, by norm_num, by norm_num, by norm_num⟩
private theorem exists_28 : ∃ r : ℕ, r.Prime ∧ 28 * 28 < r ∧ r < 28 * (28 + 1) :=
  ⟨787, by norm_num, by norm_num, by norm_num⟩
private theorem exists_29 : ∃ r : ℕ, r.Prime ∧ 29 * 29 < r ∧ r < 29 * (29 + 1) :=
  ⟨853, by norm_num, by norm_num, by norm_num⟩
private theorem exists_30 : ∃ r : ℕ, r.Prime ∧ 30 * 30 < r ∧ r < 30 * (30 + 1) :=
  ⟨907, by norm_num, by norm_num, by norm_num⟩
private theorem exists_31 : ∃ r : ℕ, r.Prime ∧ 31 * 31 < r ∧ r < 31 * (31 + 1) :=
  ⟨967, by norm_num, by norm_num, by norm_num⟩
private theorem exists_32 : ∃ r : ℕ, r.Prime ∧ 32 * 32 < r ∧ r < 32 * (32 + 1) :=
  ⟨1031, by norm_num, by norm_num, by norm_num⟩
private theorem exists_33 : ∃ r : ℕ, r.Prime ∧ 33 * 33 < r ∧ r < 33 * (33 + 1) :=
  ⟨1091, by norm_num, by norm_num, by norm_num⟩
private theorem exists_34 : ∃ r : ℕ, r.Prime ∧ 34 * 34 < r ∧ r < 34 * (34 + 1) :=
  ⟨1163, by norm_num, by norm_num, by norm_num⟩
private theorem exists_35 : ∃ r : ℕ, r.Prime ∧ 35 * 35 < r ∧ r < 35 * (35 + 1) :=
  ⟨1229, by norm_num, by norm_num, by norm_num⟩
private theorem exists_36 : ∃ r : ℕ, r.Prime ∧ 36 * 36 < r ∧ r < 36 * (36 + 1) :=
  ⟨1297, by norm_num, by norm_num, by norm_num⟩
private theorem exists_37 : ∃ r : ℕ, r.Prime ∧ 37 * 37 < r ∧ r < 37 * (37 + 1) :=
  ⟨1373, by norm_num, by norm_num, by norm_num⟩
private theorem exists_38 : ∃ r : ℕ, r.Prime ∧ 38 * 38 < r ∧ r < 38 * (38 + 1) :=
  ⟨1447, by norm_num, by norm_num, by norm_num⟩
private theorem exists_39 : ∃ r : ℕ, r.Prime ∧ 39 * 39 < r ∧ r < 39 * (39 + 1) :=
  ⟨1523, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40 : ∃ r : ℕ, r.Prime ∧ 40 * 40 < r ∧ r < 40 * (40 + 1) :=
  ⟨1601, by norm_num, by norm_num, by norm_num⟩
private theorem exists_41 : ∃ r : ℕ, r.Prime ∧ 41 * 41 < r ∧ r < 41 * (41 + 1) :=
  ⟨1693, by norm_num, by norm_num, by norm_num⟩
private theorem exists_42 : ∃ r : ℕ, r.Prime ∧ 42 * 42 < r ∧ r < 42 * (42 + 1) :=
  ⟨1777, by norm_num, by norm_num, by norm_num⟩
private theorem exists_43 : ∃ r : ℕ, r.Prime ∧ 43 * 43 < r ∧ r < 43 * (43 + 1) :=
  ⟨1861, by norm_num, by norm_num, by norm_num⟩
private theorem exists_44 : ∃ r : ℕ, r.Prime ∧ 44 * 44 < r ∧ r < 44 * (44 + 1) :=
  ⟨1949, by norm_num, by norm_num, by norm_num⟩
private theorem exists_45 : ∃ r : ℕ, r.Prime ∧ 45 * 45 < r ∧ r < 45 * (45 + 1) :=
  ⟨2027, by norm_num, by norm_num, by norm_num⟩
private theorem exists_46 : ∃ r : ℕ, r.Prime ∧ 46 * 46 < r ∧ r < 46 * (46 + 1) :=
  ⟨2129, by norm_num, by norm_num, by norm_num⟩
private theorem exists_47 : ∃ r : ℕ, r.Prime ∧ 47 * 47 < r ∧ r < 47 * (47 + 1) :=
  ⟨2213, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48 : ∃ r : ℕ, r.Prime ∧ 48 * 48 < r ∧ r < 48 * (48 + 1) :=
  ⟨2309, by norm_num, by norm_num, by norm_num⟩
private theorem exists_49 : ∃ r : ℕ, r.Prime ∧ 49 * 49 < r ∧ r < 49 * (49 + 1) :=
  ⟨2411, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50 : ∃ r : ℕ, r.Prime ∧ 50 * 50 < r ∧ r < 50 * (50 + 1) :=
  ⟨2503, by norm_num, by norm_num, by norm_num⟩
private theorem exists_51 : ∃ r : ℕ, r.Prime ∧ 51 * 51 < r ∧ r < 51 * (51 + 1) :=
  ⟨2609, by norm_num, by norm_num, by norm_num⟩
private theorem exists_52 : ∃ r : ℕ, r.Prime ∧ 52 * 52 < r ∧ r < 52 * (52 + 1) :=
  ⟨2707, by norm_num, by norm_num, by norm_num⟩
private theorem exists_53 : ∃ r : ℕ, r.Prime ∧ 53 * 53 < r ∧ r < 53 * (53 + 1) :=
  ⟨2819, by norm_num, by norm_num, by norm_num⟩
private theorem exists_54 : ∃ r : ℕ, r.Prime ∧ 54 * 54 < r ∧ r < 54 * (54 + 1) :=
  ⟨2917, by norm_num, by norm_num, by norm_num⟩
private theorem exists_55 : ∃ r : ℕ, r.Prime ∧ 55 * 55 < r ∧ r < 55 * (55 + 1) :=
  ⟨3037, by norm_num, by norm_num, by norm_num⟩
private theorem exists_56 : ∃ r : ℕ, r.Prime ∧ 56 * 56 < r ∧ r < 56 * (56 + 1) :=
  ⟨3137, by norm_num, by norm_num, by norm_num⟩
private theorem exists_57 : ∃ r : ℕ, r.Prime ∧ 57 * 57 < r ∧ r < 57 * (57 + 1) :=
  ⟨3251, by norm_num, by norm_num, by norm_num⟩
private theorem exists_58 : ∃ r : ℕ, r.Prime ∧ 58 * 58 < r ∧ r < 58 * (58 + 1) :=
  ⟨3371, by norm_num, by norm_num, by norm_num⟩
private theorem exists_59 : ∃ r : ℕ, r.Prime ∧ 59 * 59 < r ∧ r < 59 * (59 + 1) :=
  ⟨3491, by norm_num, by norm_num, by norm_num⟩
private theorem exists_60 : ∃ r : ℕ, r.Prime ∧ 60 * 60 < r ∧ r < 60 * (60 + 1) :=
  ⟨3607, by norm_num, by norm_num, by norm_num⟩
private theorem exists_61 : ∃ r : ℕ, r.Prime ∧ 61 * 61 < r ∧ r < 61 * (61 + 1) :=
  ⟨3727, by norm_num, by norm_num, by norm_num⟩
private theorem exists_62 : ∃ r : ℕ, r.Prime ∧ 62 * 62 < r ∧ r < 62 * (62 + 1) :=
  ⟨3847, by norm_num, by norm_num, by norm_num⟩
private theorem exists_63 : ∃ r : ℕ, r.Prime ∧ 63 * 63 < r ∧ r < 63 * (63 + 1) :=
  ⟨3989, by norm_num, by norm_num, by norm_num⟩
private theorem exists_64 : ∃ r : ℕ, r.Prime ∧ 64 * 64 < r ∧ r < 64 * (64 + 1) :=
  ⟨4099, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65 : ∃ r : ℕ, r.Prime ∧ 65 * 65 < r ∧ r < 65 * (65 + 1) :=
  ⟨4229, by norm_num, by norm_num, by norm_num⟩
private theorem exists_66 : ∃ r : ℕ, r.Prime ∧ 66 * 66 < r ∧ r < 66 * (66 + 1) :=
  ⟨4357, by norm_num, by norm_num, by norm_num⟩
private theorem exists_67 : ∃ r : ℕ, r.Prime ∧ 67 * 67 < r ∧ r < 67 * (67 + 1) :=
  ⟨4493, by norm_num, by norm_num, by norm_num⟩
private theorem exists_68 : ∃ r : ℕ, r.Prime ∧ 68 * 68 < r ∧ r < 68 * (68 + 1) :=
  ⟨4637, by norm_num, by norm_num, by norm_num⟩
private theorem exists_69 : ∃ r : ℕ, r.Prime ∧ 69 * 69 < r ∧ r < 69 * (69 + 1) :=
  ⟨4783, by norm_num, by norm_num, by norm_num⟩
private theorem exists_70 : ∃ r : ℕ, r.Prime ∧ 70 * 70 < r ∧ r < 70 * (70 + 1) :=
  ⟨4903, by norm_num, by norm_num, by norm_num⟩
private theorem exists_71 : ∃ r : ℕ, r.Prime ∧ 71 * 71 < r ∧ r < 71 * (71 + 1) :=
  ⟨5051, by norm_num, by norm_num, by norm_num⟩
private theorem exists_72 : ∃ r : ℕ, r.Prime ∧ 72 * 72 < r ∧ r < 72 * (72 + 1) :=
  ⟨5189, by norm_num, by norm_num, by norm_num⟩
private theorem exists_73 : ∃ r : ℕ, r.Prime ∧ 73 * 73 < r ∧ r < 73 * (73 + 1) :=
  ⟨5333, by norm_num, by norm_num, by norm_num⟩
private theorem exists_74 : ∃ r : ℕ, r.Prime ∧ 74 * 74 < r ∧ r < 74 * (74 + 1) :=
  ⟨5477, by norm_num, by norm_num, by norm_num⟩
private theorem exists_75 : ∃ r : ℕ, r.Prime ∧ 75 * 75 < r ∧ r < 75 * (75 + 1) :=
  ⟨5639, by norm_num, by norm_num, by norm_num⟩
private theorem exists_76 : ∃ r : ℕ, r.Prime ∧ 76 * 76 < r ∧ r < 76 * (76 + 1) :=
  ⟨5779, by norm_num, by norm_num, by norm_num⟩
private theorem exists_77 : ∃ r : ℕ, r.Prime ∧ 77 * 77 < r ∧ r < 77 * (77 + 1) :=
  ⟨5939, by norm_num, by norm_num, by norm_num⟩
private theorem exists_78 : ∃ r : ℕ, r.Prime ∧ 78 * 78 < r ∧ r < 78 * (78 + 1) :=
  ⟨6089, by norm_num, by norm_num, by norm_num⟩
private theorem exists_79 : ∃ r : ℕ, r.Prime ∧ 79 * 79 < r ∧ r < 79 * (79 + 1) :=
  ⟨6247, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80 : ∃ r : ℕ, r.Prime ∧ 80 * 80 < r ∧ r < 80 * (80 + 1) :=
  ⟨6421, by norm_num, by norm_num, by norm_num⟩
private theorem exists_81 : ∃ r : ℕ, r.Prime ∧ 81 * 81 < r ∧ r < 81 * (81 + 1) :=
  ⟨6563, by norm_num, by norm_num, by norm_num⟩
private theorem exists_82 : ∃ r : ℕ, r.Prime ∧ 82 * 82 < r ∧ r < 82 * (82 + 1) :=
  ⟨6733, by norm_num, by norm_num, by norm_num⟩
private theorem exists_83 : ∃ r : ℕ, r.Prime ∧ 83 * 83 < r ∧ r < 83 * (83 + 1) :=
  ⟨6899, by norm_num, by norm_num, by norm_num⟩
private theorem exists_84 : ∃ r : ℕ, r.Prime ∧ 84 * 84 < r ∧ r < 84 * (84 + 1) :=
  ⟨7057, by norm_num, by norm_num, by norm_num⟩
private theorem exists_85 : ∃ r : ℕ, r.Prime ∧ 85 * 85 < r ∧ r < 85 * (85 + 1) :=
  ⟨7229, by norm_num, by norm_num, by norm_num⟩
private theorem exists_86 : ∃ r : ℕ, r.Prime ∧ 86 * 86 < r ∧ r < 86 * (86 + 1) :=
  ⟨7411, by norm_num, by norm_num, by norm_num⟩
private theorem exists_87 : ∃ r : ℕ, r.Prime ∧ 87 * 87 < r ∧ r < 87 * (87 + 1) :=
  ⟨7573, by norm_num, by norm_num, by norm_num⟩
private theorem exists_88 : ∃ r : ℕ, r.Prime ∧ 88 * 88 < r ∧ r < 88 * (88 + 1) :=
  ⟨7753, by norm_num, by norm_num, by norm_num⟩
private theorem exists_89 : ∃ r : ℕ, r.Prime ∧ 89 * 89 < r ∧ r < 89 * (89 + 1) :=
  ⟨7927, by norm_num, by norm_num, by norm_num⟩
private theorem exists_90 : ∃ r : ℕ, r.Prime ∧ 90 * 90 < r ∧ r < 90 * (90 + 1) :=
  ⟨8101, by norm_num, by norm_num, by norm_num⟩
private theorem exists_91 : ∃ r : ℕ, r.Prime ∧ 91 * 91 < r ∧ r < 91 * (91 + 1) :=
  ⟨8287, by norm_num, by norm_num, by norm_num⟩
private theorem exists_92 : ∃ r : ℕ, r.Prime ∧ 92 * 92 < r ∧ r < 92 * (92 + 1) :=
  ⟨8467, by norm_num, by norm_num, by norm_num⟩
private theorem exists_93 : ∃ r : ℕ, r.Prime ∧ 93 * 93 < r ∧ r < 93 * (93 + 1) :=
  ⟨8663, by norm_num, by norm_num, by norm_num⟩
private theorem exists_94 : ∃ r : ℕ, r.Prime ∧ 94 * 94 < r ∧ r < 94 * (94 + 1) :=
  ⟨8837, by norm_num, by norm_num, by norm_num⟩
private theorem exists_95 : ∃ r : ℕ, r.Prime ∧ 95 * 95 < r ∧ r < 95 * (95 + 1) :=
  ⟨9029, by norm_num, by norm_num, by norm_num⟩
private theorem exists_96 : ∃ r : ℕ, r.Prime ∧ 96 * 96 < r ∧ r < 96 * (96 + 1) :=
  ⟨9221, by norm_num, by norm_num, by norm_num⟩
private theorem exists_97 : ∃ r : ℕ, r.Prime ∧ 97 * 97 < r ∧ r < 97 * (97 + 1) :=
  ⟨9413, by norm_num, by norm_num, by norm_num⟩
private theorem exists_98 : ∃ r : ℕ, r.Prime ∧ 98 * 98 < r ∧ r < 98 * (98 + 1) :=
  ⟨9613, by norm_num, by norm_num, by norm_num⟩
private theorem exists_99 : ∃ r : ℕ, r.Prime ∧ 99 * 99 < r ∧ r < 99 * (99 + 1) :=
  ⟨9803, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100 : ∃ r : ℕ, r.Prime ∧ 100 * 100 < r ∧ r < 100 * (100 + 1) :=
  ⟨10007, by norm_num, by norm_num, by norm_num⟩
private theorem exists_101 : ∃ r : ℕ, r.Prime ∧ 101 * 101 < r ∧ r < 101 * (101 + 1) :=
  ⟨10211, by norm_num, by norm_num, by norm_num⟩
private theorem exists_102 : ∃ r : ℕ, r.Prime ∧ 102 * 102 < r ∧ r < 102 * (102 + 1) :=
  ⟨10427, by norm_num, by norm_num, by norm_num⟩
private theorem exists_103 : ∃ r : ℕ, r.Prime ∧ 103 * 103 < r ∧ r < 103 * (103 + 1) :=
  ⟨10613, by norm_num, by norm_num, by norm_num⟩
private theorem exists_104 : ∃ r : ℕ, r.Prime ∧ 104 * 104 < r ∧ r < 104 * (104 + 1) :=
  ⟨10831, by norm_num, by norm_num, by norm_num⟩
private theorem exists_105 : ∃ r : ℕ, r.Prime ∧ 105 * 105 < r ∧ r < 105 * (105 + 1) :=
  ⟨11027, by norm_num, by norm_num, by norm_num⟩
private theorem exists_106 : ∃ r : ℕ, r.Prime ∧ 106 * 106 < r ∧ r < 106 * (106 + 1) :=
  ⟨11239, by norm_num, by norm_num, by norm_num⟩
private theorem exists_107 : ∃ r : ℕ, r.Prime ∧ 107 * 107 < r ∧ r < 107 * (107 + 1) :=
  ⟨11467, by norm_num, by norm_num, by norm_num⟩
private theorem exists_108 : ∃ r : ℕ, r.Prime ∧ 108 * 108 < r ∧ r < 108 * (108 + 1) :=
  ⟨11677, by norm_num, by norm_num, by norm_num⟩
private theorem exists_109 : ∃ r : ℕ, r.Prime ∧ 109 * 109 < r ∧ r < 109 * (109 + 1) :=
  ⟨11887, by norm_num, by norm_num, by norm_num⟩
private theorem exists_110 : ∃ r : ℕ, r.Prime ∧ 110 * 110 < r ∧ r < 110 * (110 + 1) :=
  ⟨12101, by norm_num, by norm_num, by norm_num⟩
private theorem exists_111 : ∃ r : ℕ, r.Prime ∧ 111 * 111 < r ∧ r < 111 * (111 + 1) :=
  ⟨12323, by norm_num, by norm_num, by norm_num⟩
private theorem exists_112 : ∃ r : ℕ, r.Prime ∧ 112 * 112 < r ∧ r < 112 * (112 + 1) :=
  ⟨12547, by norm_num, by norm_num, by norm_num⟩
private theorem exists_113 : ∃ r : ℕ, r.Prime ∧ 113 * 113 < r ∧ r < 113 * (113 + 1) :=
  ⟨12781, by norm_num, by norm_num, by norm_num⟩
private theorem exists_114 : ∃ r : ℕ, r.Prime ∧ 114 * 114 < r ∧ r < 114 * (114 + 1) :=
  ⟨13001, by norm_num, by norm_num, by norm_num⟩
private theorem exists_115 : ∃ r : ℕ, r.Prime ∧ 115 * 115 < r ∧ r < 115 * (115 + 1) :=
  ⟨13229, by norm_num, by norm_num, by norm_num⟩
private theorem exists_116 : ∃ r : ℕ, r.Prime ∧ 116 * 116 < r ∧ r < 116 * (116 + 1) :=
  ⟨13457, by norm_num, by norm_num, by norm_num⟩
private theorem exists_117 : ∃ r : ℕ, r.Prime ∧ 117 * 117 < r ∧ r < 117 * (117 + 1) :=
  ⟨13691, by norm_num, by norm_num, by norm_num⟩
private theorem exists_118 : ∃ r : ℕ, r.Prime ∧ 118 * 118 < r ∧ r < 118 * (118 + 1) :=
  ⟨13931, by norm_num, by norm_num, by norm_num⟩
private theorem exists_119 : ∃ r : ℕ, r.Prime ∧ 119 * 119 < r ∧ r < 119 * (119 + 1) :=
  ⟨14173, by norm_num, by norm_num, by norm_num⟩
private theorem exists_120 : ∃ r : ℕ, r.Prime ∧ 120 * 120 < r ∧ r < 120 * (120 + 1) :=
  ⟨14401, by norm_num, by norm_num, by norm_num⟩
private theorem exists_121 : ∃ r : ℕ, r.Prime ∧ 121 * 121 < r ∧ r < 121 * (121 + 1) :=
  ⟨14653, by norm_num, by norm_num, by norm_num⟩
private theorem exists_122 : ∃ r : ℕ, r.Prime ∧ 122 * 122 < r ∧ r < 122 * (122 + 1) :=
  ⟨14887, by norm_num, by norm_num, by norm_num⟩
private theorem exists_123 : ∃ r : ℕ, r.Prime ∧ 123 * 123 < r ∧ r < 123 * (123 + 1) :=
  ⟨15131, by norm_num, by norm_num, by norm_num⟩
private theorem exists_124 : ∃ r : ℕ, r.Prime ∧ 124 * 124 < r ∧ r < 124 * (124 + 1) :=
  ⟨15377, by norm_num, by norm_num, by norm_num⟩
private theorem exists_125 : ∃ r : ℕ, r.Prime ∧ 125 * 125 < r ∧ r < 125 * (125 + 1) :=
  ⟨15629, by norm_num, by norm_num, by norm_num⟩
private theorem exists_126 : ∃ r : ℕ, r.Prime ∧ 126 * 126 < r ∧ r < 126 * (126 + 1) :=
  ⟨15877, by norm_num, by norm_num, by norm_num⟩
private theorem exists_127 : ∃ r : ℕ, r.Prime ∧ 127 * 127 < r ∧ r < 127 * (127 + 1) :=
  ⟨16139, by norm_num, by norm_num, by norm_num⟩
private theorem exists_128 : ∃ r : ℕ, r.Prime ∧ 128 * 128 < r ∧ r < 128 * (128 + 1) :=
  ⟨16411, by norm_num, by norm_num, by norm_num⟩
private theorem exists_129 : ∃ r : ℕ, r.Prime ∧ 129 * 129 < r ∧ r < 129 * (129 + 1) :=
  ⟨16649, by norm_num, by norm_num, by norm_num⟩
private theorem exists_130 : ∃ r : ℕ, r.Prime ∧ 130 * 130 < r ∧ r < 130 * (130 + 1) :=
  ⟨16901, by norm_num, by norm_num, by norm_num⟩
private theorem exists_131 : ∃ r : ℕ, r.Prime ∧ 131 * 131 < r ∧ r < 131 * (131 + 1) :=
  ⟨17167, by norm_num, by norm_num, by norm_num⟩
private theorem exists_132 : ∃ r : ℕ, r.Prime ∧ 132 * 132 < r ∧ r < 132 * (132 + 1) :=
  ⟨17431, by norm_num, by norm_num, by norm_num⟩
private theorem exists_133 : ∃ r : ℕ, r.Prime ∧ 133 * 133 < r ∧ r < 133 * (133 + 1) :=
  ⟨17707, by norm_num, by norm_num, by norm_num⟩
private theorem exists_134 : ∃ r : ℕ, r.Prime ∧ 134 * 134 < r ∧ r < 134 * (134 + 1) :=
  ⟨17957, by norm_num, by norm_num, by norm_num⟩
private theorem exists_135 : ∃ r : ℕ, r.Prime ∧ 135 * 135 < r ∧ r < 135 * (135 + 1) :=
  ⟨18229, by norm_num, by norm_num, by norm_num⟩
private theorem exists_136 : ∃ r : ℕ, r.Prime ∧ 136 * 136 < r ∧ r < 136 * (136 + 1) :=
  ⟨18503, by norm_num, by norm_num, by norm_num⟩
private theorem exists_137 : ∃ r : ℕ, r.Prime ∧ 137 * 137 < r ∧ r < 137 * (137 + 1) :=
  ⟨18773, by norm_num, by norm_num, by norm_num⟩
private theorem exists_138 : ∃ r : ℕ, r.Prime ∧ 138 * 138 < r ∧ r < 138 * (138 + 1) :=
  ⟨19051, by norm_num, by norm_num, by norm_num⟩
private theorem exists_139 : ∃ r : ℕ, r.Prime ∧ 139 * 139 < r ∧ r < 139 * (139 + 1) :=
  ⟨19333, by norm_num, by norm_num, by norm_num⟩
private theorem exists_140 : ∃ r : ℕ, r.Prime ∧ 140 * 140 < r ∧ r < 140 * (140 + 1) :=
  ⟨19603, by norm_num, by norm_num, by norm_num⟩
private theorem exists_141 : ∃ r : ℕ, r.Prime ∧ 141 * 141 < r ∧ r < 141 * (141 + 1) :=
  ⟨19889, by norm_num, by norm_num, by norm_num⟩
private theorem exists_142 : ∃ r : ℕ, r.Prime ∧ 142 * 142 < r ∧ r < 142 * (142 + 1) :=
  ⟨20173, by norm_num, by norm_num, by norm_num⟩
private theorem exists_143 : ∃ r : ℕ, r.Prime ∧ 143 * 143 < r ∧ r < 143 * (143 + 1) :=
  ⟨20477, by norm_num, by norm_num, by norm_num⟩
private theorem exists_144 : ∃ r : ℕ, r.Prime ∧ 144 * 144 < r ∧ r < 144 * (144 + 1) :=
  ⟨20743, by norm_num, by norm_num, by norm_num⟩
private theorem exists_145 : ∃ r : ℕ, r.Prime ∧ 145 * 145 < r ∧ r < 145 * (145 + 1) :=
  ⟨21031, by norm_num, by norm_num, by norm_num⟩
private theorem exists_146 : ∃ r : ℕ, r.Prime ∧ 146 * 146 < r ∧ r < 146 * (146 + 1) :=
  ⟨21317, by norm_num, by norm_num, by norm_num⟩
private theorem exists_147 : ∃ r : ℕ, r.Prime ∧ 147 * 147 < r ∧ r < 147 * (147 + 1) :=
  ⟨21611, by norm_num, by norm_num, by norm_num⟩
private theorem exists_148 : ∃ r : ℕ, r.Prime ∧ 148 * 148 < r ∧ r < 148 * (148 + 1) :=
  ⟨21911, by norm_num, by norm_num, by norm_num⟩
private theorem exists_149 : ∃ r : ℕ, r.Prime ∧ 149 * 149 < r ∧ r < 149 * (149 + 1) :=
  ⟨22229, by norm_num, by norm_num, by norm_num⟩
private theorem exists_150 : ∃ r : ℕ, r.Prime ∧ 150 * 150 < r ∧ r < 150 * (150 + 1) :=
  ⟨22501, by norm_num, by norm_num, by norm_num⟩
private theorem exists_151 : ∃ r : ℕ, r.Prime ∧ 151 * 151 < r ∧ r < 151 * (151 + 1) :=
  ⟨22807, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_2_21 (n : ℕ) (hlo : 2 ≤ n) (hhi : n ≤ 21) :
    ∃ r : ℕ, r.Prime ∧ n * n < r ∧ r < n * (n + 1) := by
  interval_cases n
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
  · exact exists_21
private theorem exists_block_22_41 (n : ℕ) (hlo : 22 ≤ n) (hhi : n ≤ 41) :
    ∃ r : ℕ, r.Prime ∧ n * n < r ∧ r < n * (n + 1) := by
  interval_cases n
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
  · exact exists_41
private theorem exists_block_42_61 (n : ℕ) (hlo : 42 ≤ n) (hhi : n ≤ 61) :
    ∃ r : ℕ, r.Prime ∧ n * n < r ∧ r < n * (n + 1) := by
  interval_cases n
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
  · exact exists_61
private theorem exists_block_62_81 (n : ℕ) (hlo : 62 ≤ n) (hhi : n ≤ 81) :
    ∃ r : ℕ, r.Prime ∧ n * n < r ∧ r < n * (n + 1) := by
  interval_cases n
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
  · exact exists_81
private theorem exists_block_82_101 (n : ℕ) (hlo : 82 ≤ n) (hhi : n ≤ 101) :
    ∃ r : ℕ, r.Prime ∧ n * n < r ∧ r < n * (n + 1) := by
  interval_cases n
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
  · exact exists_101
private theorem exists_block_102_121 (n : ℕ) (hlo : 102 ≤ n) (hhi : n ≤ 121) :
    ∃ r : ℕ, r.Prime ∧ n * n < r ∧ r < n * (n + 1) := by
  interval_cases n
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
  · exact exists_121
private theorem exists_block_122_141 (n : ℕ) (hlo : 122 ≤ n) (hhi : n ≤ 141) :
    ∃ r : ℕ, r.Prime ∧ n * n < r ∧ r < n * (n + 1) := by
  interval_cases n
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
  · exact exists_141
private theorem exists_block_142_151 (n : ℕ) (hlo : 142 ≤ n) (hhi : n ≤ 151) :
    ∃ r : ℕ, r.Prime ∧ n * n < r ∧ r < n * (n + 1) := by
  interval_cases n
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

private theorem exists_of_range (n : ℕ) (hn : 1 < n) (hN : n ≤ 151) :
    ∃ r : ℕ, r.Prime ∧ n * n < r ∧ r < n * (n + 1) := by
  rcases Nat.lt_or_ge n 22 with h22 | h22
  · exact exists_block_2_21 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h22)
  rcases Nat.lt_or_ge n 42 with h42 | h42
  · exact exists_block_22_41 n h22 (Nat.lt_succ_iff.mp h42)
  rcases Nat.lt_or_ge n 62 with h62 | h62
  · exact exists_block_42_61 n h42 (Nat.lt_succ_iff.mp h62)
  rcases Nat.lt_or_ge n 82 with h82 | h82
  · exact exists_block_62_81 n h62 (Nat.lt_succ_iff.mp h82)
  rcases Nat.lt_or_ge n 102 with h102 | h102
  · exact exists_block_82_101 n h82 (Nat.lt_succ_iff.mp h102)
  rcases Nat.lt_or_ge n 122 with h122 | h122
  · exact exists_block_102_121 n h102 (Nat.lt_succ_iff.mp h122)
  rcases Nat.lt_or_ge n 142 with h142 | h142
  · exact exists_block_122_141 n h122 (Nat.lt_succ_iff.mp h142)
  exact exists_block_142_151 n h142 hN

def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ≤ 151 → ∃ r : ℕ, r.Prime ∧ n * n < r ∧ r < n * (n + 1)

def H2 : Prop :=
  ∀ n : ℕ, 151 < n → ∃ r : ℕ, r.Prime ∧ n * n < r ∧ r < n * (n + 1)

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_Erdos49_erdos_49_variants_primes_maximal_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hl
  rcases Nat.lt_or_ge 151 n with h | h
  · exact h2 n h
  · exact h1 n hl h

end OMA.R_Erdos49_erdos_49_variants_primes_maximal_R1_H2_R1_H1_R1_H2_R1_H2_R1
