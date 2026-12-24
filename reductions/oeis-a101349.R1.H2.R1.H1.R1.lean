import OMAReductions.R_oeis_a101349_R1_H2_R1
import Mathlib

/-
  Every k with 0 < k ≤ 150 has a prime strictly between k^3 and (k+1)^3.
  The leftover is every k > 150 with k^3 ≤ 1649*10^37.
-/

namespace OMA.R_oeis_a101349_R1_H2_R1_H1_R1

private theorem exists_1 : ∃ p : ℕ, p.Prime ∧ 1 ^ 3 < p ∧ p < (1 + 1) ^ 3 :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2 : ∃ p : ℕ, p.Prime ∧ 2 ^ 3 < p ∧ p < (2 + 1) ^ 3 :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3 : ∃ p : ℕ, p.Prime ∧ 3 ^ 3 < p ∧ p < (3 + 1) ^ 3 :=
  ⟨29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4 : ∃ p : ℕ, p.Prime ∧ 4 ^ 3 < p ∧ p < (4 + 1) ^ 3 :=
  ⟨67, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5 : ∃ p : ℕ, p.Prime ∧ 5 ^ 3 < p ∧ p < (5 + 1) ^ 3 :=
  ⟨127, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6 : ∃ p : ℕ, p.Prime ∧ 6 ^ 3 < p ∧ p < (6 + 1) ^ 3 :=
  ⟨223, by norm_num, by norm_num, by norm_num⟩
private theorem exists_7 : ∃ p : ℕ, p.Prime ∧ 7 ^ 3 < p ∧ p < (7 + 1) ^ 3 :=
  ⟨347, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8 : ∃ p : ℕ, p.Prime ∧ 8 ^ 3 < p ∧ p < (8 + 1) ^ 3 :=
  ⟨521, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9 : ∃ p : ℕ, p.Prime ∧ 9 ^ 3 < p ∧ p < (9 + 1) ^ 3 :=
  ⟨733, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10 : ∃ p : ℕ, p.Prime ∧ 10 ^ 3 < p ∧ p < (10 + 1) ^ 3 :=
  ⟨1009, by norm_num, by norm_num, by norm_num⟩
private theorem exists_11 : ∃ p : ℕ, p.Prime ∧ 11 ^ 3 < p ∧ p < (11 + 1) ^ 3 :=
  ⟨1361, by norm_num, by norm_num, by norm_num⟩
private theorem exists_12 : ∃ p : ℕ, p.Prime ∧ 12 ^ 3 < p ∧ p < (12 + 1) ^ 3 :=
  ⟨1733, by norm_num, by norm_num, by norm_num⟩
private theorem exists_13 : ∃ p : ℕ, p.Prime ∧ 13 ^ 3 < p ∧ p < (13 + 1) ^ 3 :=
  ⟨2203, by norm_num, by norm_num, by norm_num⟩
private theorem exists_14 : ∃ p : ℕ, p.Prime ∧ 14 ^ 3 < p ∧ p < (14 + 1) ^ 3 :=
  ⟨2749, by norm_num, by norm_num, by norm_num⟩
private theorem exists_15 : ∃ p : ℕ, p.Prime ∧ 15 ^ 3 < p ∧ p < (15 + 1) ^ 3 :=
  ⟨3389, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16 : ∃ p : ℕ, p.Prime ∧ 16 ^ 3 < p ∧ p < (16 + 1) ^ 3 :=
  ⟨4099, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17 : ∃ p : ℕ, p.Prime ∧ 17 ^ 3 < p ∧ p < (17 + 1) ^ 3 :=
  ⟨4919, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18 : ∃ p : ℕ, p.Prime ∧ 18 ^ 3 < p ∧ p < (18 + 1) ^ 3 :=
  ⟨5839, by norm_num, by norm_num, by norm_num⟩
private theorem exists_19 : ∃ p : ℕ, p.Prime ∧ 19 ^ 3 < p ∧ p < (19 + 1) ^ 3 :=
  ⟨6863, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20 : ∃ p : ℕ, p.Prime ∧ 20 ^ 3 < p ∧ p < (20 + 1) ^ 3 :=
  ⟨8009, by norm_num, by norm_num, by norm_num⟩
private theorem exists_21 : ∃ p : ℕ, p.Prime ∧ 21 ^ 3 < p ∧ p < (21 + 1) ^ 3 :=
  ⟨9277, by norm_num, by norm_num, by norm_num⟩
private theorem exists_22 : ∃ p : ℕ, p.Prime ∧ 22 ^ 3 < p ∧ p < (22 + 1) ^ 3 :=
  ⟨10651, by norm_num, by norm_num, by norm_num⟩
private theorem exists_23 : ∃ p : ℕ, p.Prime ∧ 23 ^ 3 < p ∧ p < (23 + 1) ^ 3 :=
  ⟨12197, by norm_num, by norm_num, by norm_num⟩
private theorem exists_24 : ∃ p : ℕ, p.Prime ∧ 24 ^ 3 < p ∧ p < (24 + 1) ^ 3 :=
  ⟨13829, by norm_num, by norm_num, by norm_num⟩
private theorem exists_25 : ∃ p : ℕ, p.Prime ∧ 25 ^ 3 < p ∧ p < (25 + 1) ^ 3 :=
  ⟨15629, by norm_num, by norm_num, by norm_num⟩
private theorem exists_26 : ∃ p : ℕ, p.Prime ∧ 26 ^ 3 < p ∧ p < (26 + 1) ^ 3 :=
  ⟨17579, by norm_num, by norm_num, by norm_num⟩
private theorem exists_27 : ∃ p : ℕ, p.Prime ∧ 27 ^ 3 < p ∧ p < (27 + 1) ^ 3 :=
  ⟨19687, by norm_num, by norm_num, by norm_num⟩
private theorem exists_28 : ∃ p : ℕ, p.Prime ∧ 28 ^ 3 < p ∧ p < (28 + 1) ^ 3 :=
  ⟨21961, by norm_num, by norm_num, by norm_num⟩
private theorem exists_29 : ∃ p : ℕ, p.Prime ∧ 29 ^ 3 < p ∧ p < (29 + 1) ^ 3 :=
  ⟨24391, by norm_num, by norm_num, by norm_num⟩
private theorem exists_30 : ∃ p : ℕ, p.Prime ∧ 30 ^ 3 < p ∧ p < (30 + 1) ^ 3 :=
  ⟨27011, by norm_num, by norm_num, by norm_num⟩
private theorem exists_31 : ∃ p : ℕ, p.Prime ∧ 31 ^ 3 < p ∧ p < (31 + 1) ^ 3 :=
  ⟨29803, by norm_num, by norm_num, by norm_num⟩
private theorem exists_32 : ∃ p : ℕ, p.Prime ∧ 32 ^ 3 < p ∧ p < (32 + 1) ^ 3 :=
  ⟨32771, by norm_num, by norm_num, by norm_num⟩
private theorem exists_33 : ∃ p : ℕ, p.Prime ∧ 33 ^ 3 < p ∧ p < (33 + 1) ^ 3 :=
  ⟨35951, by norm_num, by norm_num, by norm_num⟩
private theorem exists_34 : ∃ p : ℕ, p.Prime ∧ 34 ^ 3 < p ∧ p < (34 + 1) ^ 3 :=
  ⟨39313, by norm_num, by norm_num, by norm_num⟩
private theorem exists_35 : ∃ p : ℕ, p.Prime ∧ 35 ^ 3 < p ∧ p < (35 + 1) ^ 3 :=
  ⟨42899, by norm_num, by norm_num, by norm_num⟩
private theorem exists_36 : ∃ p : ℕ, p.Prime ∧ 36 ^ 3 < p ∧ p < (36 + 1) ^ 3 :=
  ⟨46663, by norm_num, by norm_num, by norm_num⟩
private theorem exists_37 : ∃ p : ℕ, p.Prime ∧ 37 ^ 3 < p ∧ p < (37 + 1) ^ 3 :=
  ⟨50671, by norm_num, by norm_num, by norm_num⟩
private theorem exists_38 : ∃ p : ℕ, p.Prime ∧ 38 ^ 3 < p ∧ p < (38 + 1) ^ 3 :=
  ⟨54877, by norm_num, by norm_num, by norm_num⟩
private theorem exists_39 : ∃ p : ℕ, p.Prime ∧ 39 ^ 3 < p ∧ p < (39 + 1) ^ 3 :=
  ⟨59333, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40 : ∃ p : ℕ, p.Prime ∧ 40 ^ 3 < p ∧ p < (40 + 1) ^ 3 :=
  ⟨64007, by norm_num, by norm_num, by norm_num⟩
private theorem exists_41 : ∃ p : ℕ, p.Prime ∧ 41 ^ 3 < p ∧ p < (41 + 1) ^ 3 :=
  ⟨68927, by norm_num, by norm_num, by norm_num⟩
private theorem exists_42 : ∃ p : ℕ, p.Prime ∧ 42 ^ 3 < p ∧ p < (42 + 1) ^ 3 :=
  ⟨74093, by norm_num, by norm_num, by norm_num⟩
private theorem exists_43 : ∃ p : ℕ, p.Prime ∧ 43 ^ 3 < p ∧ p < (43 + 1) ^ 3 :=
  ⟨79531, by norm_num, by norm_num, by norm_num⟩
private theorem exists_44 : ∃ p : ℕ, p.Prime ∧ 44 ^ 3 < p ∧ p < (44 + 1) ^ 3 :=
  ⟨85193, by norm_num, by norm_num, by norm_num⟩
private theorem exists_45 : ∃ p : ℕ, p.Prime ∧ 45 ^ 3 < p ∧ p < (45 + 1) ^ 3 :=
  ⟨91127, by norm_num, by norm_num, by norm_num⟩
private theorem exists_46 : ∃ p : ℕ, p.Prime ∧ 46 ^ 3 < p ∧ p < (46 + 1) ^ 3 :=
  ⟨97367, by norm_num, by norm_num, by norm_num⟩
private theorem exists_47 : ∃ p : ℕ, p.Prime ∧ 47 ^ 3 < p ∧ p < (47 + 1) ^ 3 :=
  ⟨103837, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48 : ∃ p : ℕ, p.Prime ∧ 48 ^ 3 < p ∧ p < (48 + 1) ^ 3 :=
  ⟨110597, by norm_num, by norm_num, by norm_num⟩
private theorem exists_49 : ∃ p : ℕ, p.Prime ∧ 49 ^ 3 < p ∧ p < (49 + 1) ^ 3 :=
  ⟨117659, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50 : ∃ p : ℕ, p.Prime ∧ 50 ^ 3 < p ∧ p < (50 + 1) ^ 3 :=
  ⟨125003, by norm_num, by norm_num, by norm_num⟩
private theorem exists_51 : ∃ p : ℕ, p.Prime ∧ 51 ^ 3 < p ∧ p < (51 + 1) ^ 3 :=
  ⟨132661, by norm_num, by norm_num, by norm_num⟩
private theorem exists_52 : ∃ p : ℕ, p.Prime ∧ 52 ^ 3 < p ∧ p < (52 + 1) ^ 3 :=
  ⟨140611, by norm_num, by norm_num, by norm_num⟩
private theorem exists_53 : ∃ p : ℕ, p.Prime ∧ 53 ^ 3 < p ∧ p < (53 + 1) ^ 3 :=
  ⟨148891, by norm_num, by norm_num, by norm_num⟩
private theorem exists_54 : ∃ p : ℕ, p.Prime ∧ 54 ^ 3 < p ∧ p < (54 + 1) ^ 3 :=
  ⟨157477, by norm_num, by norm_num, by norm_num⟩
private theorem exists_55 : ∃ p : ℕ, p.Prime ∧ 55 ^ 3 < p ∧ p < (55 + 1) ^ 3 :=
  ⟨166393, by norm_num, by norm_num, by norm_num⟩
private theorem exists_56 : ∃ p : ℕ, p.Prime ∧ 56 ^ 3 < p ∧ p < (56 + 1) ^ 3 :=
  ⟨175621, by norm_num, by norm_num, by norm_num⟩
private theorem exists_57 : ∃ p : ℕ, p.Prime ∧ 57 ^ 3 < p ∧ p < (57 + 1) ^ 3 :=
  ⟨185221, by norm_num, by norm_num, by norm_num⟩
private theorem exists_58 : ∃ p : ℕ, p.Prime ∧ 58 ^ 3 < p ∧ p < (58 + 1) ^ 3 :=
  ⟨195121, by norm_num, by norm_num, by norm_num⟩
private theorem exists_59 : ∃ p : ℕ, p.Prime ∧ 59 ^ 3 < p ∧ p < (59 + 1) ^ 3 :=
  ⟨205391, by norm_num, by norm_num, by norm_num⟩
private theorem exists_60 : ∃ p : ℕ, p.Prime ∧ 60 ^ 3 < p ∧ p < (60 + 1) ^ 3 :=
  ⟨216023, by norm_num, by norm_num, by norm_num⟩
private theorem exists_61 : ∃ p : ℕ, p.Prime ∧ 61 ^ 3 < p ∧ p < (61 + 1) ^ 3 :=
  ⟨226991, by norm_num, by norm_num, by norm_num⟩
private theorem exists_62 : ∃ p : ℕ, p.Prime ∧ 62 ^ 3 < p ∧ p < (62 + 1) ^ 3 :=
  ⟨238331, by norm_num, by norm_num, by norm_num⟩
private theorem exists_63 : ∃ p : ℕ, p.Prime ∧ 63 ^ 3 < p ∧ p < (63 + 1) ^ 3 :=
  ⟨250049, by norm_num, by norm_num, by norm_num⟩
private theorem exists_64 : ∃ p : ℕ, p.Prime ∧ 64 ^ 3 < p ∧ p < (64 + 1) ^ 3 :=
  ⟨262147, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65 : ∃ p : ℕ, p.Prime ∧ 65 ^ 3 < p ∧ p < (65 + 1) ^ 3 :=
  ⟨274627, by norm_num, by norm_num, by norm_num⟩
private theorem exists_66 : ∃ p : ℕ, p.Prime ∧ 66 ^ 3 < p ∧ p < (66 + 1) ^ 3 :=
  ⟨287501, by norm_num, by norm_num, by norm_num⟩
private theorem exists_67 : ∃ p : ℕ, p.Prime ∧ 67 ^ 3 < p ∧ p < (67 + 1) ^ 3 :=
  ⟨300779, by norm_num, by norm_num, by norm_num⟩
private theorem exists_68 : ∃ p : ℕ, p.Prime ∧ 68 ^ 3 < p ∧ p < (68 + 1) ^ 3 :=
  ⟨314441, by norm_num, by norm_num, by norm_num⟩
private theorem exists_69 : ∃ p : ℕ, p.Prime ∧ 69 ^ 3 < p ∧ p < (69 + 1) ^ 3 :=
  ⟨328511, by norm_num, by norm_num, by norm_num⟩
private theorem exists_70 : ∃ p : ℕ, p.Prime ∧ 70 ^ 3 < p ∧ p < (70 + 1) ^ 3 :=
  ⟨343019, by norm_num, by norm_num, by norm_num⟩
private theorem exists_71 : ∃ p : ℕ, p.Prime ∧ 71 ^ 3 < p ∧ p < (71 + 1) ^ 3 :=
  ⟨357913, by norm_num, by norm_num, by norm_num⟩
private theorem exists_72 : ∃ p : ℕ, p.Prime ∧ 72 ^ 3 < p ∧ p < (72 + 1) ^ 3 :=
  ⟨373273, by norm_num, by norm_num, by norm_num⟩
private theorem exists_73 : ∃ p : ℕ, p.Prime ∧ 73 ^ 3 < p ∧ p < (73 + 1) ^ 3 :=
  ⟨389023, by norm_num, by norm_num, by norm_num⟩
private theorem exists_74 : ∃ p : ℕ, p.Prime ∧ 74 ^ 3 < p ∧ p < (74 + 1) ^ 3 :=
  ⟨405227, by norm_num, by norm_num, by norm_num⟩
private theorem exists_75 : ∃ p : ℕ, p.Prime ∧ 75 ^ 3 < p ∧ p < (75 + 1) ^ 3 :=
  ⟨421891, by norm_num, by norm_num, by norm_num⟩
private theorem exists_76 : ∃ p : ℕ, p.Prime ∧ 76 ^ 3 < p ∧ p < (76 + 1) ^ 3 :=
  ⟨438979, by norm_num, by norm_num, by norm_num⟩
private theorem exists_77 : ∃ p : ℕ, p.Prime ∧ 77 ^ 3 < p ∧ p < (77 + 1) ^ 3 :=
  ⟨456539, by norm_num, by norm_num, by norm_num⟩
private theorem exists_78 : ∃ p : ℕ, p.Prime ∧ 78 ^ 3 < p ∧ p < (78 + 1) ^ 3 :=
  ⟨474557, by norm_num, by norm_num, by norm_num⟩
private theorem exists_79 : ∃ p : ℕ, p.Prime ∧ 79 ^ 3 < p ∧ p < (79 + 1) ^ 3 :=
  ⟨493043, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80 : ∃ p : ℕ, p.Prime ∧ 80 ^ 3 < p ∧ p < (80 + 1) ^ 3 :=
  ⟨512009, by norm_num, by norm_num, by norm_num⟩
private theorem exists_81 : ∃ p : ℕ, p.Prime ∧ 81 ^ 3 < p ∧ p < (81 + 1) ^ 3 :=
  ⟨531457, by norm_num, by norm_num, by norm_num⟩
private theorem exists_82 : ∃ p : ℕ, p.Prime ∧ 82 ^ 3 < p ∧ p < (82 + 1) ^ 3 :=
  ⟨551381, by norm_num, by norm_num, by norm_num⟩
private theorem exists_83 : ∃ p : ℕ, p.Prime ∧ 83 ^ 3 < p ∧ p < (83 + 1) ^ 3 :=
  ⟨571789, by norm_num, by norm_num, by norm_num⟩
private theorem exists_84 : ∃ p : ℕ, p.Prime ∧ 84 ^ 3 < p ∧ p < (84 + 1) ^ 3 :=
  ⟨592723, by norm_num, by norm_num, by norm_num⟩
private theorem exists_85 : ∃ p : ℕ, p.Prime ∧ 85 ^ 3 < p ∧ p < (85 + 1) ^ 3 :=
  ⟨614129, by norm_num, by norm_num, by norm_num⟩
private theorem exists_86 : ∃ p : ℕ, p.Prime ∧ 86 ^ 3 < p ∧ p < (86 + 1) ^ 3 :=
  ⟨636059, by norm_num, by norm_num, by norm_num⟩
private theorem exists_87 : ∃ p : ℕ, p.Prime ∧ 87 ^ 3 < p ∧ p < (87 + 1) ^ 3 :=
  ⟨658507, by norm_num, by norm_num, by norm_num⟩
private theorem exists_88 : ∃ p : ℕ, p.Prime ∧ 88 ^ 3 < p ∧ p < (88 + 1) ^ 3 :=
  ⟨681481, by norm_num, by norm_num, by norm_num⟩
private theorem exists_89 : ∃ p : ℕ, p.Prime ∧ 89 ^ 3 < p ∧ p < (89 + 1) ^ 3 :=
  ⟨704983, by norm_num, by norm_num, by norm_num⟩
private theorem exists_90 : ∃ p : ℕ, p.Prime ∧ 90 ^ 3 < p ∧ p < (90 + 1) ^ 3 :=
  ⟨729019, by norm_num, by norm_num, by norm_num⟩
private theorem exists_91 : ∃ p : ℕ, p.Prime ∧ 91 ^ 3 < p ∧ p < (91 + 1) ^ 3 :=
  ⟨753583, by norm_num, by norm_num, by norm_num⟩
private theorem exists_92 : ∃ p : ℕ, p.Prime ∧ 92 ^ 3 < p ∧ p < (92 + 1) ^ 3 :=
  ⟨778693, by norm_num, by norm_num, by norm_num⟩
private theorem exists_93 : ∃ p : ℕ, p.Prime ∧ 93 ^ 3 < p ∧ p < (93 + 1) ^ 3 :=
  ⟨804367, by norm_num, by norm_num, by norm_num⟩
private theorem exists_94 : ∃ p : ℕ, p.Prime ∧ 94 ^ 3 < p ∧ p < (94 + 1) ^ 3 :=
  ⟨830587, by norm_num, by norm_num, by norm_num⟩
private theorem exists_95 : ∃ p : ℕ, p.Prime ∧ 95 ^ 3 < p ∧ p < (95 + 1) ^ 3 :=
  ⟨857407, by norm_num, by norm_num, by norm_num⟩
private theorem exists_96 : ∃ p : ℕ, p.Prime ∧ 96 ^ 3 < p ∧ p < (96 + 1) ^ 3 :=
  ⟨884743, by norm_num, by norm_num, by norm_num⟩
private theorem exists_97 : ∃ p : ℕ, p.Prime ∧ 97 ^ 3 < p ∧ p < (97 + 1) ^ 3 :=
  ⟨912727, by norm_num, by norm_num, by norm_num⟩
private theorem exists_98 : ∃ p : ℕ, p.Prime ∧ 98 ^ 3 < p ∧ p < (98 + 1) ^ 3 :=
  ⟨941201, by norm_num, by norm_num, by norm_num⟩
private theorem exists_99 : ∃ p : ℕ, p.Prime ∧ 99 ^ 3 < p ∧ p < (99 + 1) ^ 3 :=
  ⟨970303, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100 : ∃ p : ℕ, p.Prime ∧ 100 ^ 3 < p ∧ p < (100 + 1) ^ 3 :=
  ⟨1000003, by norm_num, by norm_num, by norm_num⟩
private theorem exists_101 : ∃ p : ℕ, p.Prime ∧ 101 ^ 3 < p ∧ p < (101 + 1) ^ 3 :=
  ⟨1030307, by norm_num, by norm_num, by norm_num⟩
private theorem exists_102 : ∃ p : ℕ, p.Prime ∧ 102 ^ 3 < p ∧ p < (102 + 1) ^ 3 :=
  ⟨1061227, by norm_num, by norm_num, by norm_num⟩
private theorem exists_103 : ∃ p : ℕ, p.Prime ∧ 103 ^ 3 < p ∧ p < (103 + 1) ^ 3 :=
  ⟨1092731, by norm_num, by norm_num, by norm_num⟩
private theorem exists_104 : ∃ p : ℕ, p.Prime ∧ 104 ^ 3 < p ∧ p < (104 + 1) ^ 3 :=
  ⟨1124867, by norm_num, by norm_num, by norm_num⟩
private theorem exists_105 : ∃ p : ℕ, p.Prime ∧ 105 ^ 3 < p ∧ p < (105 + 1) ^ 3 :=
  ⟨1157627, by norm_num, by norm_num, by norm_num⟩
private theorem exists_106 : ∃ p : ℕ, p.Prime ∧ 106 ^ 3 < p ∧ p < (106 + 1) ^ 3 :=
  ⟨1191019, by norm_num, by norm_num, by norm_num⟩
private theorem exists_107 : ∃ p : ℕ, p.Prime ∧ 107 ^ 3 < p ∧ p < (107 + 1) ^ 3 :=
  ⟨1225061, by norm_num, by norm_num, by norm_num⟩
private theorem exists_108 : ∃ p : ℕ, p.Prime ∧ 108 ^ 3 < p ∧ p < (108 + 1) ^ 3 :=
  ⟨1259737, by norm_num, by norm_num, by norm_num⟩
private theorem exists_109 : ∃ p : ℕ, p.Prime ∧ 109 ^ 3 < p ∧ p < (109 + 1) ^ 3 :=
  ⟨1295033, by norm_num, by norm_num, by norm_num⟩
private theorem exists_110 : ∃ p : ℕ, p.Prime ∧ 110 ^ 3 < p ∧ p < (110 + 1) ^ 3 :=
  ⟨1331023, by norm_num, by norm_num, by norm_num⟩
private theorem exists_111 : ∃ p : ℕ, p.Prime ∧ 111 ^ 3 < p ∧ p < (111 + 1) ^ 3 :=
  ⟨1367647, by norm_num, by norm_num, by norm_num⟩
private theorem exists_112 : ∃ p : ℕ, p.Prime ∧ 112 ^ 3 < p ∧ p < (112 + 1) ^ 3 :=
  ⟨1404937, by norm_num, by norm_num, by norm_num⟩
private theorem exists_113 : ∃ p : ℕ, p.Prime ∧ 113 ^ 3 < p ∧ p < (113 + 1) ^ 3 :=
  ⟨1442899, by norm_num, by norm_num, by norm_num⟩
private theorem exists_114 : ∃ p : ℕ, p.Prime ∧ 114 ^ 3 < p ∧ p < (114 + 1) ^ 3 :=
  ⟨1481551, by norm_num, by norm_num, by norm_num⟩
private theorem exists_115 : ∃ p : ℕ, p.Prime ∧ 115 ^ 3 < p ∧ p < (115 + 1) ^ 3 :=
  ⟨1520879, by norm_num, by norm_num, by norm_num⟩
private theorem exists_116 : ∃ p : ℕ, p.Prime ∧ 116 ^ 3 < p ∧ p < (116 + 1) ^ 3 :=
  ⟨1560901, by norm_num, by norm_num, by norm_num⟩
private theorem exists_117 : ∃ p : ℕ, p.Prime ∧ 117 ^ 3 < p ∧ p < (117 + 1) ^ 3 :=
  ⟨1601617, by norm_num, by norm_num, by norm_num⟩
private theorem exists_118 : ∃ p : ℕ, p.Prime ∧ 118 ^ 3 < p ∧ p < (118 + 1) ^ 3 :=
  ⟨1643039, by norm_num, by norm_num, by norm_num⟩
private theorem exists_119 : ∃ p : ℕ, p.Prime ∧ 119 ^ 3 < p ∧ p < (119 + 1) ^ 3 :=
  ⟨1685171, by norm_num, by norm_num, by norm_num⟩
private theorem exists_120 : ∃ p : ℕ, p.Prime ∧ 120 ^ 3 < p ∧ p < (120 + 1) ^ 3 :=
  ⟨1728017, by norm_num, by norm_num, by norm_num⟩
private theorem exists_121 : ∃ p : ℕ, p.Prime ∧ 121 ^ 3 < p ∧ p < (121 + 1) ^ 3 :=
  ⟨1771607, by norm_num, by norm_num, by norm_num⟩
private theorem exists_122 : ∃ p : ℕ, p.Prime ∧ 122 ^ 3 < p ∧ p < (122 + 1) ^ 3 :=
  ⟨1815859, by norm_num, by norm_num, by norm_num⟩
private theorem exists_123 : ∃ p : ℕ, p.Prime ∧ 123 ^ 3 < p ∧ p < (123 + 1) ^ 3 :=
  ⟨1860869, by norm_num, by norm_num, by norm_num⟩
private theorem exists_124 : ∃ p : ℕ, p.Prime ∧ 124 ^ 3 < p ∧ p < (124 + 1) ^ 3 :=
  ⟨1906627, by norm_num, by norm_num, by norm_num⟩
private theorem exists_125 : ∃ p : ℕ, p.Prime ∧ 125 ^ 3 < p ∧ p < (125 + 1) ^ 3 :=
  ⟨1953151, by norm_num, by norm_num, by norm_num⟩
private theorem exists_126 : ∃ p : ℕ, p.Prime ∧ 126 ^ 3 < p ∧ p < (126 + 1) ^ 3 :=
  ⟨2000381, by norm_num, by norm_num, by norm_num⟩
private theorem exists_127 : ∃ p : ℕ, p.Prime ∧ 127 ^ 3 < p ∧ p < (127 + 1) ^ 3 :=
  ⟨2048413, by norm_num, by norm_num, by norm_num⟩
private theorem exists_128 : ∃ p : ℕ, p.Prime ∧ 128 ^ 3 < p ∧ p < (128 + 1) ^ 3 :=
  ⟨2097169, by norm_num, by norm_num, by norm_num⟩
private theorem exists_129 : ∃ p : ℕ, p.Prime ∧ 129 ^ 3 < p ∧ p < (129 + 1) ^ 3 :=
  ⟨2146691, by norm_num, by norm_num, by norm_num⟩
private theorem exists_130 : ∃ p : ℕ, p.Prime ∧ 130 ^ 3 < p ∧ p < (130 + 1) ^ 3 :=
  ⟨2197021, by norm_num, by norm_num, by norm_num⟩
private theorem exists_131 : ∃ p : ℕ, p.Prime ∧ 131 ^ 3 < p ∧ p < (131 + 1) ^ 3 :=
  ⟨2248117, by norm_num, by norm_num, by norm_num⟩
private theorem exists_132 : ∃ p : ℕ, p.Prime ∧ 132 ^ 3 < p ∧ p < (132 + 1) ^ 3 :=
  ⟨2300003, by norm_num, by norm_num, by norm_num⟩
private theorem exists_133 : ∃ p : ℕ, p.Prime ∧ 133 ^ 3 < p ∧ p < (133 + 1) ^ 3 :=
  ⟨2352641, by norm_num, by norm_num, by norm_num⟩
private theorem exists_134 : ∃ p : ℕ, p.Prime ∧ 134 ^ 3 < p ∧ p < (134 + 1) ^ 3 :=
  ⟨2406121, by norm_num, by norm_num, by norm_num⟩
private theorem exists_135 : ∃ p : ℕ, p.Prime ∧ 135 ^ 3 < p ∧ p < (135 + 1) ^ 3 :=
  ⟨2460397, by norm_num, by norm_num, by norm_num⟩
private theorem exists_136 : ∃ p : ℕ, p.Prime ∧ 136 ^ 3 < p ∧ p < (136 + 1) ^ 3 :=
  ⟨2515477, by norm_num, by norm_num, by norm_num⟩
private theorem exists_137 : ∃ p : ℕ, p.Prime ∧ 137 ^ 3 < p ∧ p < (137 + 1) ^ 3 :=
  ⟨2571409, by norm_num, by norm_num, by norm_num⟩
private theorem exists_138 : ∃ p : ℕ, p.Prime ∧ 138 ^ 3 < p ∧ p < (138 + 1) ^ 3 :=
  ⟨2628077, by norm_num, by norm_num, by norm_num⟩
private theorem exists_139 : ∃ p : ℕ, p.Prime ∧ 139 ^ 3 < p ∧ p < (139 + 1) ^ 3 :=
  ⟨2685629, by norm_num, by norm_num, by norm_num⟩
private theorem exists_140 : ∃ p : ℕ, p.Prime ∧ 140 ^ 3 < p ∧ p < (140 + 1) ^ 3 :=
  ⟨2744003, by norm_num, by norm_num, by norm_num⟩
private theorem exists_141 : ∃ p : ℕ, p.Prime ∧ 141 ^ 3 < p ∧ p < (141 + 1) ^ 3 :=
  ⟨2803253, by norm_num, by norm_num, by norm_num⟩
private theorem exists_142 : ∃ p : ℕ, p.Prime ∧ 142 ^ 3 < p ∧ p < (142 + 1) ^ 3 :=
  ⟨2863291, by norm_num, by norm_num, by norm_num⟩
private theorem exists_143 : ∃ p : ℕ, p.Prime ∧ 143 ^ 3 < p ∧ p < (143 + 1) ^ 3 :=
  ⟨2924209, by norm_num, by norm_num, by norm_num⟩
private theorem exists_144 : ∃ p : ℕ, p.Prime ∧ 144 ^ 3 < p ∧ p < (144 + 1) ^ 3 :=
  ⟨2985991, by norm_num, by norm_num, by norm_num⟩
private theorem exists_145 : ∃ p : ℕ, p.Prime ∧ 145 ^ 3 < p ∧ p < (145 + 1) ^ 3 :=
  ⟨3048629, by norm_num, by norm_num, by norm_num⟩
private theorem exists_146 : ∃ p : ℕ, p.Prime ∧ 146 ^ 3 < p ∧ p < (146 + 1) ^ 3 :=
  ⟨3112141, by norm_num, by norm_num, by norm_num⟩
private theorem exists_147 : ∃ p : ℕ, p.Prime ∧ 147 ^ 3 < p ∧ p < (147 + 1) ^ 3 :=
  ⟨3176533, by norm_num, by norm_num, by norm_num⟩
private theorem exists_148 : ∃ p : ℕ, p.Prime ∧ 148 ^ 3 < p ∧ p < (148 + 1) ^ 3 :=
  ⟨3241801, by norm_num, by norm_num, by norm_num⟩
private theorem exists_149 : ∃ p : ℕ, p.Prime ∧ 149 ^ 3 < p ∧ p < (149 + 1) ^ 3 :=
  ⟨3307973, by norm_num, by norm_num, by norm_num⟩
private theorem exists_150 : ∃ p : ℕ, p.Prime ∧ 150 ^ 3 < p ∧ p < (150 + 1) ^ 3 :=
  ⟨3375007, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_1_20 (k : ℕ) (hlo : 1 ≤ k) (hhi : k ≤ 20) :
    ∃ p : ℕ, p.Prime ∧ k ^ 3 < p ∧ p < (k + 1) ^ 3 := by
  interval_cases k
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
private theorem exists_block_21_40 (k : ℕ) (hlo : 21 ≤ k) (hhi : k ≤ 40) :
    ∃ p : ℕ, p.Prime ∧ k ^ 3 < p ∧ p < (k + 1) ^ 3 := by
  interval_cases k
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
private theorem exists_block_41_60 (k : ℕ) (hlo : 41 ≤ k) (hhi : k ≤ 60) :
    ∃ p : ℕ, p.Prime ∧ k ^ 3 < p ∧ p < (k + 1) ^ 3 := by
  interval_cases k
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
private theorem exists_block_61_80 (k : ℕ) (hlo : 61 ≤ k) (hhi : k ≤ 80) :
    ∃ p : ℕ, p.Prime ∧ k ^ 3 < p ∧ p < (k + 1) ^ 3 := by
  interval_cases k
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
private theorem exists_block_81_100 (k : ℕ) (hlo : 81 ≤ k) (hhi : k ≤ 100) :
    ∃ p : ℕ, p.Prime ∧ k ^ 3 < p ∧ p < (k + 1) ^ 3 := by
  interval_cases k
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
private theorem exists_block_101_120 (k : ℕ) (hlo : 101 ≤ k) (hhi : k ≤ 120) :
    ∃ p : ℕ, p.Prime ∧ k ^ 3 < p ∧ p < (k + 1) ^ 3 := by
  interval_cases k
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
private theorem exists_block_121_140 (k : ℕ) (hlo : 121 ≤ k) (hhi : k ≤ 140) :
    ∃ p : ℕ, p.Prime ∧ k ^ 3 < p ∧ p < (k + 1) ^ 3 := by
  interval_cases k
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
private theorem exists_block_141_150 (k : ℕ) (hlo : 141 ≤ k) (hhi : k ≤ 150) :
    ∃ p : ℕ, p.Prime ∧ k ^ 3 < p ∧ p < (k + 1) ^ 3 := by
  interval_cases k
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

private theorem exists_of_range (k : ℕ) (hn : 0 < k) (hN : k ≤ 150) :
    ∃ p : ℕ, p.Prime ∧ k ^ 3 < p ∧ p < (k + 1) ^ 3 := by
  rcases Nat.lt_or_ge k 21 with h21 | h21
  · exact exists_block_1_20 k (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h21)
  rcases Nat.lt_or_ge k 41 with h41 | h41
  · exact exists_block_21_40 k h21 (Nat.lt_succ_iff.mp h41)
  rcases Nat.lt_or_ge k 61 with h61 | h61
  · exact exists_block_41_60 k h41 (Nat.lt_succ_iff.mp h61)
  rcases Nat.lt_or_ge k 81 with h81 | h81
  · exact exists_block_61_80 k h61 (Nat.lt_succ_iff.mp h81)
  rcases Nat.lt_or_ge k 101 with h101 | h101
  · exact exists_block_81_100 k h81 (Nat.lt_succ_iff.mp h101)
  rcases Nat.lt_or_ge k 121 with h121 | h121
  · exact exists_block_101_120 k h101 (Nat.lt_succ_iff.mp h121)
  rcases Nat.lt_or_ge k 141 with h141 | h141
  · exact exists_block_121_140 k h121 (Nat.lt_succ_iff.mp h141)
  exact exists_block_141_150 k h141 hN

def H1 : Prop :=
  ∀ k : ℕ, 0 < k → k ≤ 150 → ∃ p : ℕ, p.Prime ∧ k ^ 3 < p ∧ p < (k + 1) ^ 3

def H2 : Prop :=
  ∀ k : ℕ, 150 < k → k ^ 3 ≤ 1649 * 10 ^ 37 → ∃ p : ℕ, p.Prime ∧ k ^ 3 < p ∧ p < (k + 1) ^ 3

theorem H1_holds : H1 := by
  intro k hk hN
  exact exists_of_range k hk hN

theorem main : H1 → H2 → OMA.R_oeis_a101349_R1_H2_R1.H1 := by
  intro h1 h2 k hk hle
  rcases Nat.lt_or_ge 150 k with h | h
  · exact h2 k h hle
  · exact h1 k hk h

end OMA.R_oeis_a101349_R1_H2_R1_H1_R1
