import OMAReductions.R_oeis_a111252_R1
import Mathlib

/-
  Explicit Legendre-interval prime witnesses for k ≤ 200 (k ≡ 2 mod 3, 2k+1 prime) of H2 of oeis-a111252.R1.
  The leftover is the same statement for k > 200.
-/

namespace OMA.R_oeis_a111252_R1_H2_R1

private theorem exists_0 (hm : 0 % 3 = 2) (hp : (2 * 0 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 0 ^ 2 < p ∧ p < (0 + 1) ^ 2 :=
  by omega
private theorem exists_1 (hm : 1 % 3 = 2) (hp : (2 * 1 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1 ^ 2 < p ∧ p < (1 + 1) ^ 2 :=
  by omega
private theorem exists_2 (hm : 2 % 3 = 2) (hp : (2 * 2 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 2 ^ 2 < p ∧ p < (2 + 1) ^ 2 :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3 (hm : 3 % 3 = 2) (hp : (2 * 3 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 3 ^ 2 < p ∧ p < (3 + 1) ^ 2 :=
  by omega
private theorem exists_4 (hm : 4 % 3 = 2) (hp : (2 * 4 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 4 ^ 2 < p ∧ p < (4 + 1) ^ 2 :=
  by omega
private theorem exists_5 (hm : 5 % 3 = 2) (hp : (2 * 5 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 5 ^ 2 < p ∧ p < (5 + 1) ^ 2 :=
  ⟨29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6 (hm : 6 % 3 = 2) (hp : (2 * 6 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 6 ^ 2 < p ∧ p < (6 + 1) ^ 2 :=
  by omega
private theorem exists_7 (hm : 7 % 3 = 2) (hp : (2 * 7 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 7 ^ 2 < p ∧ p < (7 + 1) ^ 2 :=
  by omega
private theorem exists_8 (hm : 8 % 3 = 2) (hp : (2 * 8 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 8 ^ 2 < p ∧ p < (8 + 1) ^ 2 :=
  ⟨67, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9 (hm : 9 % 3 = 2) (hp : (2 * 9 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 9 ^ 2 < p ∧ p < (9 + 1) ^ 2 :=
  by omega
private theorem exists_10 (hm : 10 % 3 = 2) (hp : (2 * 10 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 10 ^ 2 < p ∧ p < (10 + 1) ^ 2 :=
  by omega
private theorem exists_11 (hm : 11 % 3 = 2) (hp : (2 * 11 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 11 ^ 2 < p ∧ p < (11 + 1) ^ 2 :=
  ⟨127, by norm_num, by norm_num, by norm_num⟩
private theorem exists_12 (hm : 12 % 3 = 2) (hp : (2 * 12 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 12 ^ 2 < p ∧ p < (12 + 1) ^ 2 :=
  by omega
private theorem exists_13 (hm : 13 % 3 = 2) (hp : (2 * 13 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 13 ^ 2 < p ∧ p < (13 + 1) ^ 2 :=
  by omega
private theorem exists_14 (hm : 14 % 3 = 2) (hp : (2 * 14 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 14 ^ 2 < p ∧ p < (14 + 1) ^ 2 :=
  ⟨197, by norm_num, by norm_num, by norm_num⟩
private theorem exists_15 (hm : 15 % 3 = 2) (hp : (2 * 15 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 15 ^ 2 < p ∧ p < (15 + 1) ^ 2 :=
  by omega
private theorem exists_16 (hm : 16 % 3 = 2) (hp : (2 * 16 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 16 ^ 2 < p ∧ p < (16 + 1) ^ 2 :=
  by omega
private theorem exists_17 (hm : 17 % 3 = 2) (hp : (2 * 17 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 17 ^ 2 < p ∧ p < (17 + 1) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_18 (hm : 18 % 3 = 2) (hp : (2 * 18 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 18 ^ 2 < p ∧ p < (18 + 1) ^ 2 :=
  by omega
private theorem exists_19 (hm : 19 % 3 = 2) (hp : (2 * 19 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 19 ^ 2 < p ∧ p < (19 + 1) ^ 2 :=
  by omega
private theorem exists_20 (hm : 20 % 3 = 2) (hp : (2 * 20 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 20 ^ 2 < p ∧ p < (20 + 1) ^ 2 :=
  ⟨401, by norm_num, by norm_num, by norm_num⟩
private theorem exists_21 (hm : 21 % 3 = 2) (hp : (2 * 21 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 21 ^ 2 < p ∧ p < (21 + 1) ^ 2 :=
  by omega
private theorem exists_22 (hm : 22 % 3 = 2) (hp : (2 * 22 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 22 ^ 2 < p ∧ p < (22 + 1) ^ 2 :=
  by omega
private theorem exists_23 (hm : 23 % 3 = 2) (hp : (2 * 23 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 23 ^ 2 < p ∧ p < (23 + 1) ^ 2 :=
  ⟨541, by norm_num, by norm_num, by norm_num⟩
private theorem exists_24 (hm : 24 % 3 = 2) (hp : (2 * 24 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 24 ^ 2 < p ∧ p < (24 + 1) ^ 2 :=
  by omega
private theorem exists_25 (hm : 25 % 3 = 2) (hp : (2 * 25 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 25 ^ 2 < p ∧ p < (25 + 1) ^ 2 :=
  by omega
private theorem exists_26 (hm : 26 % 3 = 2) (hp : (2 * 26 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 26 ^ 2 < p ∧ p < (26 + 1) ^ 2 :=
  ⟨677, by norm_num, by norm_num, by norm_num⟩
private theorem exists_27 (hm : 27 % 3 = 2) (hp : (2 * 27 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 27 ^ 2 < p ∧ p < (27 + 1) ^ 2 :=
  by omega
private theorem exists_28 (hm : 28 % 3 = 2) (hp : (2 * 28 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 28 ^ 2 < p ∧ p < (28 + 1) ^ 2 :=
  by omega
private theorem exists_29 (hm : 29 % 3 = 2) (hp : (2 * 29 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 29 ^ 2 < p ∧ p < (29 + 1) ^ 2 :=
  ⟨853, by norm_num, by norm_num, by norm_num⟩
private theorem exists_30 (hm : 30 % 3 = 2) (hp : (2 * 30 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 30 ^ 2 < p ∧ p < (30 + 1) ^ 2 :=
  by omega
private theorem exists_31 (hm : 31 % 3 = 2) (hp : (2 * 31 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 31 ^ 2 < p ∧ p < (31 + 1) ^ 2 :=
  by omega
private theorem exists_32 (hm : 32 % 3 = 2) (hp : (2 * 32 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 32 ^ 2 < p ∧ p < (32 + 1) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_33 (hm : 33 % 3 = 2) (hp : (2 * 33 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 33 ^ 2 < p ∧ p < (33 + 1) ^ 2 :=
  by omega
private theorem exists_34 (hm : 34 % 3 = 2) (hp : (2 * 34 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 34 ^ 2 < p ∧ p < (34 + 1) ^ 2 :=
  by omega
private theorem exists_35 (hm : 35 % 3 = 2) (hp : (2 * 35 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 35 ^ 2 < p ∧ p < (35 + 1) ^ 2 :=
  ⟨1229, by norm_num, by norm_num, by norm_num⟩
private theorem exists_36 (hm : 36 % 3 = 2) (hp : (2 * 36 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 36 ^ 2 < p ∧ p < (36 + 1) ^ 2 :=
  by omega
private theorem exists_37 (hm : 37 % 3 = 2) (hp : (2 * 37 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 37 ^ 2 < p ∧ p < (37 + 1) ^ 2 :=
  by omega
private theorem exists_38 (hm : 38 % 3 = 2) (hp : (2 * 38 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 38 ^ 2 < p ∧ p < (38 + 1) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_39 (hm : 39 % 3 = 2) (hp : (2 * 39 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 39 ^ 2 < p ∧ p < (39 + 1) ^ 2 :=
  by omega
private theorem exists_40 (hm : 40 % 3 = 2) (hp : (2 * 40 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 40 ^ 2 < p ∧ p < (40 + 1) ^ 2 :=
  by omega
private theorem exists_41 (hm : 41 % 3 = 2) (hp : (2 * 41 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 41 ^ 2 < p ∧ p < (41 + 1) ^ 2 :=
  ⟨1693, by norm_num, by norm_num, by norm_num⟩
private theorem exists_42 (hm : 42 % 3 = 2) (hp : (2 * 42 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 42 ^ 2 < p ∧ p < (42 + 1) ^ 2 :=
  by omega
private theorem exists_43 (hm : 43 % 3 = 2) (hp : (2 * 43 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 43 ^ 2 < p ∧ p < (43 + 1) ^ 2 :=
  by omega
private theorem exists_44 (hm : 44 % 3 = 2) (hp : (2 * 44 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 44 ^ 2 < p ∧ p < (44 + 1) ^ 2 :=
  ⟨1949, by norm_num, by norm_num, by norm_num⟩
private theorem exists_45 (hm : 45 % 3 = 2) (hp : (2 * 45 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 45 ^ 2 < p ∧ p < (45 + 1) ^ 2 :=
  by omega
private theorem exists_46 (hm : 46 % 3 = 2) (hp : (2 * 46 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 46 ^ 2 < p ∧ p < (46 + 1) ^ 2 :=
  by omega
private theorem exists_47 (hm : 47 % 3 = 2) (hp : (2 * 47 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 47 ^ 2 < p ∧ p < (47 + 1) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_48 (hm : 48 % 3 = 2) (hp : (2 * 48 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 48 ^ 2 < p ∧ p < (48 + 1) ^ 2 :=
  by omega
private theorem exists_49 (hm : 49 % 3 = 2) (hp : (2 * 49 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 49 ^ 2 < p ∧ p < (49 + 1) ^ 2 :=
  by omega
private theorem exists_50 (hm : 50 % 3 = 2) (hp : (2 * 50 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 50 ^ 2 < p ∧ p < (50 + 1) ^ 2 :=
  ⟨2503, by norm_num, by norm_num, by norm_num⟩
private theorem exists_51 (hm : 51 % 3 = 2) (hp : (2 * 51 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 51 ^ 2 < p ∧ p < (51 + 1) ^ 2 :=
  by omega
private theorem exists_52 (hm : 52 % 3 = 2) (hp : (2 * 52 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 52 ^ 2 < p ∧ p < (52 + 1) ^ 2 :=
  by omega
private theorem exists_53 (hm : 53 % 3 = 2) (hp : (2 * 53 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 53 ^ 2 < p ∧ p < (53 + 1) ^ 2 :=
  ⟨2819, by norm_num, by norm_num, by norm_num⟩
private theorem exists_54 (hm : 54 % 3 = 2) (hp : (2 * 54 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 54 ^ 2 < p ∧ p < (54 + 1) ^ 2 :=
  by omega
private theorem exists_55 (hm : 55 % 3 = 2) (hp : (2 * 55 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 55 ^ 2 < p ∧ p < (55 + 1) ^ 2 :=
  by omega
private theorem exists_56 (hm : 56 % 3 = 2) (hp : (2 * 56 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 56 ^ 2 < p ∧ p < (56 + 1) ^ 2 :=
  ⟨3137, by norm_num, by norm_num, by norm_num⟩
private theorem exists_57 (hm : 57 % 3 = 2) (hp : (2 * 57 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 57 ^ 2 < p ∧ p < (57 + 1) ^ 2 :=
  by omega
private theorem exists_58 (hm : 58 % 3 = 2) (hp : (2 * 58 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 58 ^ 2 < p ∧ p < (58 + 1) ^ 2 :=
  by omega
private theorem exists_59 (hm : 59 % 3 = 2) (hp : (2 * 59 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 59 ^ 2 < p ∧ p < (59 + 1) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_60 (hm : 60 % 3 = 2) (hp : (2 * 60 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 60 ^ 2 < p ∧ p < (60 + 1) ^ 2 :=
  by omega
private theorem exists_61 (hm : 61 % 3 = 2) (hp : (2 * 61 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 61 ^ 2 < p ∧ p < (61 + 1) ^ 2 :=
  by omega
private theorem exists_62 (hm : 62 % 3 = 2) (hp : (2 * 62 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 62 ^ 2 < p ∧ p < (62 + 1) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_63 (hm : 63 % 3 = 2) (hp : (2 * 63 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 63 ^ 2 < p ∧ p < (63 + 1) ^ 2 :=
  by omega
private theorem exists_64 (hm : 64 % 3 = 2) (hp : (2 * 64 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 64 ^ 2 < p ∧ p < (64 + 1) ^ 2 :=
  by omega
private theorem exists_65 (hm : 65 % 3 = 2) (hp : (2 * 65 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 65 ^ 2 < p ∧ p < (65 + 1) ^ 2 :=
  ⟨4229, by norm_num, by norm_num, by norm_num⟩
private theorem exists_66 (hm : 66 % 3 = 2) (hp : (2 * 66 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 66 ^ 2 < p ∧ p < (66 + 1) ^ 2 :=
  by omega
private theorem exists_67 (hm : 67 % 3 = 2) (hp : (2 * 67 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 67 ^ 2 < p ∧ p < (67 + 1) ^ 2 :=
  by omega
private theorem exists_68 (hm : 68 % 3 = 2) (hp : (2 * 68 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 68 ^ 2 < p ∧ p < (68 + 1) ^ 2 :=
  ⟨4637, by norm_num, by norm_num, by norm_num⟩
private theorem exists_69 (hm : 69 % 3 = 2) (hp : (2 * 69 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 69 ^ 2 < p ∧ p < (69 + 1) ^ 2 :=
  by omega
private theorem exists_70 (hm : 70 % 3 = 2) (hp : (2 * 70 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 70 ^ 2 < p ∧ p < (70 + 1) ^ 2 :=
  by omega
private theorem exists_71 (hm : 71 % 3 = 2) (hp : (2 * 71 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 71 ^ 2 < p ∧ p < (71 + 1) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_72 (hm : 72 % 3 = 2) (hp : (2 * 72 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 72 ^ 2 < p ∧ p < (72 + 1) ^ 2 :=
  by omega
private theorem exists_73 (hm : 73 % 3 = 2) (hp : (2 * 73 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 73 ^ 2 < p ∧ p < (73 + 1) ^ 2 :=
  by omega
private theorem exists_74 (hm : 74 % 3 = 2) (hp : (2 * 74 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 74 ^ 2 < p ∧ p < (74 + 1) ^ 2 :=
  ⟨5477, by norm_num, by norm_num, by norm_num⟩
private theorem exists_75 (hm : 75 % 3 = 2) (hp : (2 * 75 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 75 ^ 2 < p ∧ p < (75 + 1) ^ 2 :=
  by omega
private theorem exists_76 (hm : 76 % 3 = 2) (hp : (2 * 76 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 76 ^ 2 < p ∧ p < (76 + 1) ^ 2 :=
  by omega
private theorem exists_77 (hm : 77 % 3 = 2) (hp : (2 * 77 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 77 ^ 2 < p ∧ p < (77 + 1) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_78 (hm : 78 % 3 = 2) (hp : (2 * 78 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 78 ^ 2 < p ∧ p < (78 + 1) ^ 2 :=
  by omega
private theorem exists_79 (hm : 79 % 3 = 2) (hp : (2 * 79 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 79 ^ 2 < p ∧ p < (79 + 1) ^ 2 :=
  by omega
private theorem exists_80 (hm : 80 % 3 = 2) (hp : (2 * 80 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 80 ^ 2 < p ∧ p < (80 + 1) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_81 (hm : 81 % 3 = 2) (hp : (2 * 81 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 81 ^ 2 < p ∧ p < (81 + 1) ^ 2 :=
  by omega
private theorem exists_82 (hm : 82 % 3 = 2) (hp : (2 * 82 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 82 ^ 2 < p ∧ p < (82 + 1) ^ 2 :=
  by omega
private theorem exists_83 (hm : 83 % 3 = 2) (hp : (2 * 83 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 83 ^ 2 < p ∧ p < (83 + 1) ^ 2 :=
  ⟨6899, by norm_num, by norm_num, by norm_num⟩
private theorem exists_84 (hm : 84 % 3 = 2) (hp : (2 * 84 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 84 ^ 2 < p ∧ p < (84 + 1) ^ 2 :=
  by omega
private theorem exists_85 (hm : 85 % 3 = 2) (hp : (2 * 85 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 85 ^ 2 < p ∧ p < (85 + 1) ^ 2 :=
  by omega
private theorem exists_86 (hm : 86 % 3 = 2) (hp : (2 * 86 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 86 ^ 2 < p ∧ p < (86 + 1) ^ 2 :=
  ⟨7411, by norm_num, by norm_num, by norm_num⟩
private theorem exists_87 (hm : 87 % 3 = 2) (hp : (2 * 87 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 87 ^ 2 < p ∧ p < (87 + 1) ^ 2 :=
  by omega
private theorem exists_88 (hm : 88 % 3 = 2) (hp : (2 * 88 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 88 ^ 2 < p ∧ p < (88 + 1) ^ 2 :=
  by omega
private theorem exists_89 (hm : 89 % 3 = 2) (hp : (2 * 89 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 89 ^ 2 < p ∧ p < (89 + 1) ^ 2 :=
  ⟨7927, by norm_num, by norm_num, by norm_num⟩
private theorem exists_90 (hm : 90 % 3 = 2) (hp : (2 * 90 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 90 ^ 2 < p ∧ p < (90 + 1) ^ 2 :=
  by omega
private theorem exists_91 (hm : 91 % 3 = 2) (hp : (2 * 91 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 91 ^ 2 < p ∧ p < (91 + 1) ^ 2 :=
  by omega
private theorem exists_92 (hm : 92 % 3 = 2) (hp : (2 * 92 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 92 ^ 2 < p ∧ p < (92 + 1) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_93 (hm : 93 % 3 = 2) (hp : (2 * 93 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 93 ^ 2 < p ∧ p < (93 + 1) ^ 2 :=
  by omega
private theorem exists_94 (hm : 94 % 3 = 2) (hp : (2 * 94 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 94 ^ 2 < p ∧ p < (94 + 1) ^ 2 :=
  by omega
private theorem exists_95 (hm : 95 % 3 = 2) (hp : (2 * 95 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 95 ^ 2 < p ∧ p < (95 + 1) ^ 2 :=
  ⟨9029, by norm_num, by norm_num, by norm_num⟩
private theorem exists_96 (hm : 96 % 3 = 2) (hp : (2 * 96 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 96 ^ 2 < p ∧ p < (96 + 1) ^ 2 :=
  by omega
private theorem exists_97 (hm : 97 % 3 = 2) (hp : (2 * 97 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 97 ^ 2 < p ∧ p < (97 + 1) ^ 2 :=
  by omega
private theorem exists_98 (hm : 98 % 3 = 2) (hp : (2 * 98 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 98 ^ 2 < p ∧ p < (98 + 1) ^ 2 :=
  ⟨9613, by norm_num, by norm_num, by norm_num⟩
private theorem exists_99 (hm : 99 % 3 = 2) (hp : (2 * 99 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 99 ^ 2 < p ∧ p < (99 + 1) ^ 2 :=
  by omega
private theorem exists_100 (hm : 100 % 3 = 2) (hp : (2 * 100 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 100 ^ 2 < p ∧ p < (100 + 1) ^ 2 :=
  by omega
private theorem exists_101 (hm : 101 % 3 = 2) (hp : (2 * 101 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 101 ^ 2 < p ∧ p < (101 + 1) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_102 (hm : 102 % 3 = 2) (hp : (2 * 102 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 102 ^ 2 < p ∧ p < (102 + 1) ^ 2 :=
  by omega
private theorem exists_103 (hm : 103 % 3 = 2) (hp : (2 * 103 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 103 ^ 2 < p ∧ p < (103 + 1) ^ 2 :=
  by omega
private theorem exists_104 (hm : 104 % 3 = 2) (hp : (2 * 104 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 104 ^ 2 < p ∧ p < (104 + 1) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_105 (hm : 105 % 3 = 2) (hp : (2 * 105 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 105 ^ 2 < p ∧ p < (105 + 1) ^ 2 :=
  by omega
private theorem exists_106 (hm : 106 % 3 = 2) (hp : (2 * 106 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 106 ^ 2 < p ∧ p < (106 + 1) ^ 2 :=
  by omega
private theorem exists_107 (hm : 107 % 3 = 2) (hp : (2 * 107 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 107 ^ 2 < p ∧ p < (107 + 1) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_108 (hm : 108 % 3 = 2) (hp : (2 * 108 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 108 ^ 2 < p ∧ p < (108 + 1) ^ 2 :=
  by omega
private theorem exists_109 (hm : 109 % 3 = 2) (hp : (2 * 109 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 109 ^ 2 < p ∧ p < (109 + 1) ^ 2 :=
  by omega
private theorem exists_110 (hm : 110 % 3 = 2) (hp : (2 * 110 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 110 ^ 2 < p ∧ p < (110 + 1) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_111 (hm : 111 % 3 = 2) (hp : (2 * 111 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 111 ^ 2 < p ∧ p < (111 + 1) ^ 2 :=
  by omega
private theorem exists_112 (hm : 112 % 3 = 2) (hp : (2 * 112 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 112 ^ 2 < p ∧ p < (112 + 1) ^ 2 :=
  by omega
private theorem exists_113 (hm : 113 % 3 = 2) (hp : (2 * 113 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 113 ^ 2 < p ∧ p < (113 + 1) ^ 2 :=
  ⟨12781, by norm_num, by norm_num, by norm_num⟩
private theorem exists_114 (hm : 114 % 3 = 2) (hp : (2 * 114 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 114 ^ 2 < p ∧ p < (114 + 1) ^ 2 :=
  by omega
private theorem exists_115 (hm : 115 % 3 = 2) (hp : (2 * 115 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 115 ^ 2 < p ∧ p < (115 + 1) ^ 2 :=
  by omega
private theorem exists_116 (hm : 116 % 3 = 2) (hp : (2 * 116 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 116 ^ 2 < p ∧ p < (116 + 1) ^ 2 :=
  ⟨13457, by norm_num, by norm_num, by norm_num⟩
private theorem exists_117 (hm : 117 % 3 = 2) (hp : (2 * 117 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 117 ^ 2 < p ∧ p < (117 + 1) ^ 2 :=
  by omega
private theorem exists_118 (hm : 118 % 3 = 2) (hp : (2 * 118 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 118 ^ 2 < p ∧ p < (118 + 1) ^ 2 :=
  by omega
private theorem exists_119 (hm : 119 % 3 = 2) (hp : (2 * 119 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 119 ^ 2 < p ∧ p < (119 + 1) ^ 2 :=
  ⟨14173, by norm_num, by norm_num, by norm_num⟩
private theorem exists_120 (hm : 120 % 3 = 2) (hp : (2 * 120 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 120 ^ 2 < p ∧ p < (120 + 1) ^ 2 :=
  by omega
private theorem exists_121 (hm : 121 % 3 = 2) (hp : (2 * 121 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 121 ^ 2 < p ∧ p < (121 + 1) ^ 2 :=
  by omega
private theorem exists_122 (hm : 122 % 3 = 2) (hp : (2 * 122 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 122 ^ 2 < p ∧ p < (122 + 1) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_123 (hm : 123 % 3 = 2) (hp : (2 * 123 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 123 ^ 2 < p ∧ p < (123 + 1) ^ 2 :=
  by omega
private theorem exists_124 (hm : 124 % 3 = 2) (hp : (2 * 124 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 124 ^ 2 < p ∧ p < (124 + 1) ^ 2 :=
  by omega
private theorem exists_125 (hm : 125 % 3 = 2) (hp : (2 * 125 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 125 ^ 2 < p ∧ p < (125 + 1) ^ 2 :=
  ⟨15629, by norm_num, by norm_num, by norm_num⟩
private theorem exists_126 (hm : 126 % 3 = 2) (hp : (2 * 126 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 126 ^ 2 < p ∧ p < (126 + 1) ^ 2 :=
  by omega
private theorem exists_127 (hm : 127 % 3 = 2) (hp : (2 * 127 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 127 ^ 2 < p ∧ p < (127 + 1) ^ 2 :=
  by omega
private theorem exists_128 (hm : 128 % 3 = 2) (hp : (2 * 128 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 128 ^ 2 < p ∧ p < (128 + 1) ^ 2 :=
  ⟨16411, by norm_num, by norm_num, by norm_num⟩
private theorem exists_129 (hm : 129 % 3 = 2) (hp : (2 * 129 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 129 ^ 2 < p ∧ p < (129 + 1) ^ 2 :=
  by omega
private theorem exists_130 (hm : 130 % 3 = 2) (hp : (2 * 130 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 130 ^ 2 < p ∧ p < (130 + 1) ^ 2 :=
  by omega
private theorem exists_131 (hm : 131 % 3 = 2) (hp : (2 * 131 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 131 ^ 2 < p ∧ p < (131 + 1) ^ 2 :=
  ⟨17167, by norm_num, by norm_num, by norm_num⟩
private theorem exists_132 (hm : 132 % 3 = 2) (hp : (2 * 132 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 132 ^ 2 < p ∧ p < (132 + 1) ^ 2 :=
  by omega
private theorem exists_133 (hm : 133 % 3 = 2) (hp : (2 * 133 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 133 ^ 2 < p ∧ p < (133 + 1) ^ 2 :=
  by omega
private theorem exists_134 (hm : 134 % 3 = 2) (hp : (2 * 134 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 134 ^ 2 < p ∧ p < (134 + 1) ^ 2 :=
  ⟨17957, by norm_num, by norm_num, by norm_num⟩
private theorem exists_135 (hm : 135 % 3 = 2) (hp : (2 * 135 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 135 ^ 2 < p ∧ p < (135 + 1) ^ 2 :=
  by omega
private theorem exists_136 (hm : 136 % 3 = 2) (hp : (2 * 136 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 136 ^ 2 < p ∧ p < (136 + 1) ^ 2 :=
  by omega
private theorem exists_137 (hm : 137 % 3 = 2) (hp : (2 * 137 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 137 ^ 2 < p ∧ p < (137 + 1) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_138 (hm : 138 % 3 = 2) (hp : (2 * 138 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 138 ^ 2 < p ∧ p < (138 + 1) ^ 2 :=
  by omega
private theorem exists_139 (hm : 139 % 3 = 2) (hp : (2 * 139 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 139 ^ 2 < p ∧ p < (139 + 1) ^ 2 :=
  by omega
private theorem exists_140 (hm : 140 % 3 = 2) (hp : (2 * 140 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 140 ^ 2 < p ∧ p < (140 + 1) ^ 2 :=
  ⟨19603, by norm_num, by norm_num, by norm_num⟩
private theorem exists_141 (hm : 141 % 3 = 2) (hp : (2 * 141 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 141 ^ 2 < p ∧ p < (141 + 1) ^ 2 :=
  by omega
private theorem exists_142 (hm : 142 % 3 = 2) (hp : (2 * 142 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 142 ^ 2 < p ∧ p < (142 + 1) ^ 2 :=
  by omega
private theorem exists_143 (hm : 143 % 3 = 2) (hp : (2 * 143 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 143 ^ 2 < p ∧ p < (143 + 1) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_144 (hm : 144 % 3 = 2) (hp : (2 * 144 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 144 ^ 2 < p ∧ p < (144 + 1) ^ 2 :=
  by omega
private theorem exists_145 (hm : 145 % 3 = 2) (hp : (2 * 145 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 145 ^ 2 < p ∧ p < (145 + 1) ^ 2 :=
  by omega
private theorem exists_146 (hm : 146 % 3 = 2) (hp : (2 * 146 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 146 ^ 2 < p ∧ p < (146 + 1) ^ 2 :=
  ⟨21317, by norm_num, by norm_num, by norm_num⟩
private theorem exists_147 (hm : 147 % 3 = 2) (hp : (2 * 147 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 147 ^ 2 < p ∧ p < (147 + 1) ^ 2 :=
  by omega
private theorem exists_148 (hm : 148 % 3 = 2) (hp : (2 * 148 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 148 ^ 2 < p ∧ p < (148 + 1) ^ 2 :=
  by omega
private theorem exists_149 (hm : 149 % 3 = 2) (hp : (2 * 149 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 149 ^ 2 < p ∧ p < (149 + 1) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_150 (hm : 150 % 3 = 2) (hp : (2 * 150 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 150 ^ 2 < p ∧ p < (150 + 1) ^ 2 :=
  by omega
private theorem exists_151 (hm : 151 % 3 = 2) (hp : (2 * 151 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 151 ^ 2 < p ∧ p < (151 + 1) ^ 2 :=
  by omega
private theorem exists_152 (hm : 152 % 3 = 2) (hp : (2 * 152 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 152 ^ 2 < p ∧ p < (152 + 1) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_153 (hm : 153 % 3 = 2) (hp : (2 * 153 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 153 ^ 2 < p ∧ p < (153 + 1) ^ 2 :=
  by omega
private theorem exists_154 (hm : 154 % 3 = 2) (hp : (2 * 154 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 154 ^ 2 < p ∧ p < (154 + 1) ^ 2 :=
  by omega
private theorem exists_155 (hm : 155 % 3 = 2) (hp : (2 * 155 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 155 ^ 2 < p ∧ p < (155 + 1) ^ 2 :=
  ⟨24029, by norm_num, by norm_num, by norm_num⟩
private theorem exists_156 (hm : 156 % 3 = 2) (hp : (2 * 156 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 156 ^ 2 < p ∧ p < (156 + 1) ^ 2 :=
  by omega
private theorem exists_157 (hm : 157 % 3 = 2) (hp : (2 * 157 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 157 ^ 2 < p ∧ p < (157 + 1) ^ 2 :=
  by omega
private theorem exists_158 (hm : 158 % 3 = 2) (hp : (2 * 158 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 158 ^ 2 < p ∧ p < (158 + 1) ^ 2 :=
  ⟨24967, by norm_num, by norm_num, by norm_num⟩
private theorem exists_159 (hm : 159 % 3 = 2) (hp : (2 * 159 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 159 ^ 2 < p ∧ p < (159 + 1) ^ 2 :=
  by omega
private theorem exists_160 (hm : 160 % 3 = 2) (hp : (2 * 160 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 160 ^ 2 < p ∧ p < (160 + 1) ^ 2 :=
  by omega
private theorem exists_161 (hm : 161 % 3 = 2) (hp : (2 * 161 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 161 ^ 2 < p ∧ p < (161 + 1) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_162 (hm : 162 % 3 = 2) (hp : (2 * 162 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 162 ^ 2 < p ∧ p < (162 + 1) ^ 2 :=
  by omega
private theorem exists_163 (hm : 163 % 3 = 2) (hp : (2 * 163 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 163 ^ 2 < p ∧ p < (163 + 1) ^ 2 :=
  by omega
private theorem exists_164 (hm : 164 % 3 = 2) (hp : (2 * 164 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 164 ^ 2 < p ∧ p < (164 + 1) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_165 (hm : 165 % 3 = 2) (hp : (2 * 165 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 165 ^ 2 < p ∧ p < (165 + 1) ^ 2 :=
  by omega
private theorem exists_166 (hm : 166 % 3 = 2) (hp : (2 * 166 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 166 ^ 2 < p ∧ p < (166 + 1) ^ 2 :=
  by omega
private theorem exists_167 (hm : 167 % 3 = 2) (hp : (2 * 167 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 167 ^ 2 < p ∧ p < (167 + 1) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_168 (hm : 168 % 3 = 2) (hp : (2 * 168 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 168 ^ 2 < p ∧ p < (168 + 1) ^ 2 :=
  by omega
private theorem exists_169 (hm : 169 % 3 = 2) (hp : (2 * 169 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 169 ^ 2 < p ∧ p < (169 + 1) ^ 2 :=
  by omega
private theorem exists_170 (hm : 170 % 3 = 2) (hp : (2 * 170 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 170 ^ 2 < p ∧ p < (170 + 1) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_171 (hm : 171 % 3 = 2) (hp : (2 * 171 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 171 ^ 2 < p ∧ p < (171 + 1) ^ 2 :=
  by omega
private theorem exists_172 (hm : 172 % 3 = 2) (hp : (2 * 172 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 172 ^ 2 < p ∧ p < (172 + 1) ^ 2 :=
  by omega
private theorem exists_173 (hm : 173 % 3 = 2) (hp : (2 * 173 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 173 ^ 2 < p ∧ p < (173 + 1) ^ 2 :=
  ⟨29947, by norm_num, by norm_num, by norm_num⟩
private theorem exists_174 (hm : 174 % 3 = 2) (hp : (2 * 174 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 174 ^ 2 < p ∧ p < (174 + 1) ^ 2 :=
  by omega
private theorem exists_175 (hm : 175 % 3 = 2) (hp : (2 * 175 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 175 ^ 2 < p ∧ p < (175 + 1) ^ 2 :=
  by omega
private theorem exists_176 (hm : 176 % 3 = 2) (hp : (2 * 176 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 176 ^ 2 < p ∧ p < (176 + 1) ^ 2 :=
  ⟨30977, by norm_num, by norm_num, by norm_num⟩
private theorem exists_177 (hm : 177 % 3 = 2) (hp : (2 * 177 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 177 ^ 2 < p ∧ p < (177 + 1) ^ 2 :=
  by omega
private theorem exists_178 (hm : 178 % 3 = 2) (hp : (2 * 178 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 178 ^ 2 < p ∧ p < (178 + 1) ^ 2 :=
  by omega
private theorem exists_179 (hm : 179 % 3 = 2) (hp : (2 * 179 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 179 ^ 2 < p ∧ p < (179 + 1) ^ 2 :=
  ⟨32051, by norm_num, by norm_num, by norm_num⟩
private theorem exists_180 (hm : 180 % 3 = 2) (hp : (2 * 180 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 180 ^ 2 < p ∧ p < (180 + 1) ^ 2 :=
  by omega
private theorem exists_181 (hm : 181 % 3 = 2) (hp : (2 * 181 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 181 ^ 2 < p ∧ p < (181 + 1) ^ 2 :=
  by omega
private theorem exists_182 (hm : 182 % 3 = 2) (hp : (2 * 182 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 182 ^ 2 < p ∧ p < (182 + 1) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_183 (hm : 183 % 3 = 2) (hp : (2 * 183 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 183 ^ 2 < p ∧ p < (183 + 1) ^ 2 :=
  by omega
private theorem exists_184 (hm : 184 % 3 = 2) (hp : (2 * 184 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 184 ^ 2 < p ∧ p < (184 + 1) ^ 2 :=
  by omega
private theorem exists_185 (hm : 185 % 3 = 2) (hp : (2 * 185 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 185 ^ 2 < p ∧ p < (185 + 1) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_186 (hm : 186 % 3 = 2) (hp : (2 * 186 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 186 ^ 2 < p ∧ p < (186 + 1) ^ 2 :=
  by omega
private theorem exists_187 (hm : 187 % 3 = 2) (hp : (2 * 187 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 187 ^ 2 < p ∧ p < (187 + 1) ^ 2 :=
  by omega
private theorem exists_188 (hm : 188 % 3 = 2) (hp : (2 * 188 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 188 ^ 2 < p ∧ p < (188 + 1) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_189 (hm : 189 % 3 = 2) (hp : (2 * 189 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 189 ^ 2 < p ∧ p < (189 + 1) ^ 2 :=
  by omega
private theorem exists_190 (hm : 190 % 3 = 2) (hp : (2 * 190 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 190 ^ 2 < p ∧ p < (190 + 1) ^ 2 :=
  by omega
private theorem exists_191 (hm : 191 % 3 = 2) (hp : (2 * 191 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 191 ^ 2 < p ∧ p < (191 + 1) ^ 2 :=
  ⟨36493, by norm_num, by norm_num, by norm_num⟩
private theorem exists_192 (hm : 192 % 3 = 2) (hp : (2 * 192 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 192 ^ 2 < p ∧ p < (192 + 1) ^ 2 :=
  by omega
private theorem exists_193 (hm : 193 % 3 = 2) (hp : (2 * 193 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 193 ^ 2 < p ∧ p < (193 + 1) ^ 2 :=
  by omega
private theorem exists_194 (hm : 194 % 3 = 2) (hp : (2 * 194 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 194 ^ 2 < p ∧ p < (194 + 1) ^ 2 :=
  ⟨37643, by norm_num, by norm_num, by norm_num⟩
private theorem exists_195 (hm : 195 % 3 = 2) (hp : (2 * 195 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 195 ^ 2 < p ∧ p < (195 + 1) ^ 2 :=
  by omega
private theorem exists_196 (hm : 196 % 3 = 2) (hp : (2 * 196 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 196 ^ 2 < p ∧ p < (196 + 1) ^ 2 :=
  by omega
private theorem exists_197 (hm : 197 % 3 = 2) (hp : (2 * 197 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 197 ^ 2 < p ∧ p < (197 + 1) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_198 (hm : 198 % 3 = 2) (hp : (2 * 198 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 198 ^ 2 < p ∧ p < (198 + 1) ^ 2 :=
  by omega
private theorem exists_199 (hm : 199 % 3 = 2) (hp : (2 * 199 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 199 ^ 2 < p ∧ p < (199 + 1) ^ 2 :=
  by omega
private theorem exists_200 (hm : 200 % 3 = 2) (hp : (2 * 200 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 200 ^ 2 < p ∧ p < (200 + 1) ^ 2 :=
  ⟨40009, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_0_19 (k : ℕ) (hlo : 0 ≤ k) (hhi : k ≤ 19) (hm : k % 3 = 2) (hp : (2 * k + 1).Prime) :
    ∃ p : ℕ, p.Prime ∧ k ^ 2 < p ∧ p < (k + 1) ^ 2 := by
  interval_cases k
  · exact exists_0 hm hp
  · exact exists_1 hm hp
  · exact exists_2 hm hp
  · exact exists_3 hm hp
  · exact exists_4 hm hp
  · exact exists_5 hm hp
  · exact exists_6 hm hp
  · exact exists_7 hm hp
  · exact exists_8 hm hp
  · exact exists_9 hm hp
  · exact exists_10 hm hp
  · exact exists_11 hm hp
  · exact exists_12 hm hp
  · exact exists_13 hm hp
  · exact exists_14 hm hp
  · exact exists_15 hm hp
  · exact exists_16 hm hp
  · exact exists_17 hm hp
  · exact exists_18 hm hp
  · exact exists_19 hm hp
private theorem exists_block_20_39 (k : ℕ) (hlo : 20 ≤ k) (hhi : k ≤ 39) (hm : k % 3 = 2) (hp : (2 * k + 1).Prime) :
    ∃ p : ℕ, p.Prime ∧ k ^ 2 < p ∧ p < (k + 1) ^ 2 := by
  interval_cases k
  · exact exists_20 hm hp
  · exact exists_21 hm hp
  · exact exists_22 hm hp
  · exact exists_23 hm hp
  · exact exists_24 hm hp
  · exact exists_25 hm hp
  · exact exists_26 hm hp
  · exact exists_27 hm hp
  · exact exists_28 hm hp
  · exact exists_29 hm hp
  · exact exists_30 hm hp
  · exact exists_31 hm hp
  · exact exists_32 hm hp
  · exact exists_33 hm hp
  · exact exists_34 hm hp
  · exact exists_35 hm hp
  · exact exists_36 hm hp
  · exact exists_37 hm hp
  · exact exists_38 hm hp
  · exact exists_39 hm hp
private theorem exists_block_40_59 (k : ℕ) (hlo : 40 ≤ k) (hhi : k ≤ 59) (hm : k % 3 = 2) (hp : (2 * k + 1).Prime) :
    ∃ p : ℕ, p.Prime ∧ k ^ 2 < p ∧ p < (k + 1) ^ 2 := by
  interval_cases k
  · exact exists_40 hm hp
  · exact exists_41 hm hp
  · exact exists_42 hm hp
  · exact exists_43 hm hp
  · exact exists_44 hm hp
  · exact exists_45 hm hp
  · exact exists_46 hm hp
  · exact exists_47 hm hp
  · exact exists_48 hm hp
  · exact exists_49 hm hp
  · exact exists_50 hm hp
  · exact exists_51 hm hp
  · exact exists_52 hm hp
  · exact exists_53 hm hp
  · exact exists_54 hm hp
  · exact exists_55 hm hp
  · exact exists_56 hm hp
  · exact exists_57 hm hp
  · exact exists_58 hm hp
  · exact exists_59 hm hp
private theorem exists_block_60_79 (k : ℕ) (hlo : 60 ≤ k) (hhi : k ≤ 79) (hm : k % 3 = 2) (hp : (2 * k + 1).Prime) :
    ∃ p : ℕ, p.Prime ∧ k ^ 2 < p ∧ p < (k + 1) ^ 2 := by
  interval_cases k
  · exact exists_60 hm hp
  · exact exists_61 hm hp
  · exact exists_62 hm hp
  · exact exists_63 hm hp
  · exact exists_64 hm hp
  · exact exists_65 hm hp
  · exact exists_66 hm hp
  · exact exists_67 hm hp
  · exact exists_68 hm hp
  · exact exists_69 hm hp
  · exact exists_70 hm hp
  · exact exists_71 hm hp
  · exact exists_72 hm hp
  · exact exists_73 hm hp
  · exact exists_74 hm hp
  · exact exists_75 hm hp
  · exact exists_76 hm hp
  · exact exists_77 hm hp
  · exact exists_78 hm hp
  · exact exists_79 hm hp
private theorem exists_block_80_99 (k : ℕ) (hlo : 80 ≤ k) (hhi : k ≤ 99) (hm : k % 3 = 2) (hp : (2 * k + 1).Prime) :
    ∃ p : ℕ, p.Prime ∧ k ^ 2 < p ∧ p < (k + 1) ^ 2 := by
  interval_cases k
  · exact exists_80 hm hp
  · exact exists_81 hm hp
  · exact exists_82 hm hp
  · exact exists_83 hm hp
  · exact exists_84 hm hp
  · exact exists_85 hm hp
  · exact exists_86 hm hp
  · exact exists_87 hm hp
  · exact exists_88 hm hp
  · exact exists_89 hm hp
  · exact exists_90 hm hp
  · exact exists_91 hm hp
  · exact exists_92 hm hp
  · exact exists_93 hm hp
  · exact exists_94 hm hp
  · exact exists_95 hm hp
  · exact exists_96 hm hp
  · exact exists_97 hm hp
  · exact exists_98 hm hp
  · exact exists_99 hm hp
private theorem exists_block_100_119 (k : ℕ) (hlo : 100 ≤ k) (hhi : k ≤ 119) (hm : k % 3 = 2) (hp : (2 * k + 1).Prime) :
    ∃ p : ℕ, p.Prime ∧ k ^ 2 < p ∧ p < (k + 1) ^ 2 := by
  interval_cases k
  · exact exists_100 hm hp
  · exact exists_101 hm hp
  · exact exists_102 hm hp
  · exact exists_103 hm hp
  · exact exists_104 hm hp
  · exact exists_105 hm hp
  · exact exists_106 hm hp
  · exact exists_107 hm hp
  · exact exists_108 hm hp
  · exact exists_109 hm hp
  · exact exists_110 hm hp
  · exact exists_111 hm hp
  · exact exists_112 hm hp
  · exact exists_113 hm hp
  · exact exists_114 hm hp
  · exact exists_115 hm hp
  · exact exists_116 hm hp
  · exact exists_117 hm hp
  · exact exists_118 hm hp
  · exact exists_119 hm hp
private theorem exists_block_120_139 (k : ℕ) (hlo : 120 ≤ k) (hhi : k ≤ 139) (hm : k % 3 = 2) (hp : (2 * k + 1).Prime) :
    ∃ p : ℕ, p.Prime ∧ k ^ 2 < p ∧ p < (k + 1) ^ 2 := by
  interval_cases k
  · exact exists_120 hm hp
  · exact exists_121 hm hp
  · exact exists_122 hm hp
  · exact exists_123 hm hp
  · exact exists_124 hm hp
  · exact exists_125 hm hp
  · exact exists_126 hm hp
  · exact exists_127 hm hp
  · exact exists_128 hm hp
  · exact exists_129 hm hp
  · exact exists_130 hm hp
  · exact exists_131 hm hp
  · exact exists_132 hm hp
  · exact exists_133 hm hp
  · exact exists_134 hm hp
  · exact exists_135 hm hp
  · exact exists_136 hm hp
  · exact exists_137 hm hp
  · exact exists_138 hm hp
  · exact exists_139 hm hp
private theorem exists_block_140_159 (k : ℕ) (hlo : 140 ≤ k) (hhi : k ≤ 159) (hm : k % 3 = 2) (hp : (2 * k + 1).Prime) :
    ∃ p : ℕ, p.Prime ∧ k ^ 2 < p ∧ p < (k + 1) ^ 2 := by
  interval_cases k
  · exact exists_140 hm hp
  · exact exists_141 hm hp
  · exact exists_142 hm hp
  · exact exists_143 hm hp
  · exact exists_144 hm hp
  · exact exists_145 hm hp
  · exact exists_146 hm hp
  · exact exists_147 hm hp
  · exact exists_148 hm hp
  · exact exists_149 hm hp
  · exact exists_150 hm hp
  · exact exists_151 hm hp
  · exact exists_152 hm hp
  · exact exists_153 hm hp
  · exact exists_154 hm hp
  · exact exists_155 hm hp
  · exact exists_156 hm hp
  · exact exists_157 hm hp
  · exact exists_158 hm hp
  · exact exists_159 hm hp
private theorem exists_block_160_179 (k : ℕ) (hlo : 160 ≤ k) (hhi : k ≤ 179) (hm : k % 3 = 2) (hp : (2 * k + 1).Prime) :
    ∃ p : ℕ, p.Prime ∧ k ^ 2 < p ∧ p < (k + 1) ^ 2 := by
  interval_cases k
  · exact exists_160 hm hp
  · exact exists_161 hm hp
  · exact exists_162 hm hp
  · exact exists_163 hm hp
  · exact exists_164 hm hp
  · exact exists_165 hm hp
  · exact exists_166 hm hp
  · exact exists_167 hm hp
  · exact exists_168 hm hp
  · exact exists_169 hm hp
  · exact exists_170 hm hp
  · exact exists_171 hm hp
  · exact exists_172 hm hp
  · exact exists_173 hm hp
  · exact exists_174 hm hp
  · exact exists_175 hm hp
  · exact exists_176 hm hp
  · exact exists_177 hm hp
  · exact exists_178 hm hp
  · exact exists_179 hm hp
private theorem exists_block_180_199 (k : ℕ) (hlo : 180 ≤ k) (hhi : k ≤ 199) (hm : k % 3 = 2) (hp : (2 * k + 1).Prime) :
    ∃ p : ℕ, p.Prime ∧ k ^ 2 < p ∧ p < (k + 1) ^ 2 := by
  interval_cases k
  · exact exists_180 hm hp
  · exact exists_181 hm hp
  · exact exists_182 hm hp
  · exact exists_183 hm hp
  · exact exists_184 hm hp
  · exact exists_185 hm hp
  · exact exists_186 hm hp
  · exact exists_187 hm hp
  · exact exists_188 hm hp
  · exact exists_189 hm hp
  · exact exists_190 hm hp
  · exact exists_191 hm hp
  · exact exists_192 hm hp
  · exact exists_193 hm hp
  · exact exists_194 hm hp
  · exact exists_195 hm hp
  · exact exists_196 hm hp
  · exact exists_197 hm hp
  · exact exists_198 hm hp
  · exact exists_199 hm hp
private theorem exists_block_200_200 (k : ℕ) (hlo : 200 ≤ k) (hhi : k ≤ 200) (hm : k % 3 = 2) (hp : (2 * k + 1).Prime) :
    ∃ p : ℕ, p.Prime ∧ k ^ 2 < p ∧ p < (k + 1) ^ 2 := by
  interval_cases k
  · exact exists_200 hm hp

private theorem exists_of_range (k : ℕ) (hlo : 0 ≤ k) (hN : k ≤ 200) (hm : k % 3 = 2) (hp : (2 * k + 1).Prime) :
    ∃ p : ℕ, p.Prime ∧ k ^ 2 < p ∧ p < (k + 1) ^ 2 := by
  rcases Nat.lt_or_ge k 20 with h20 | h20
  · exact exists_block_0_19 k hlo (Nat.lt_succ_iff.mp h20) hm hp
  rcases Nat.lt_or_ge k 40 with h40 | h40
  · exact exists_block_20_39 k h20 (Nat.lt_succ_iff.mp h40) hm hp
  rcases Nat.lt_or_ge k 60 with h60 | h60
  · exact exists_block_40_59 k h40 (Nat.lt_succ_iff.mp h60) hm hp
  rcases Nat.lt_or_ge k 80 with h80 | h80
  · exact exists_block_60_79 k h60 (Nat.lt_succ_iff.mp h80) hm hp
  rcases Nat.lt_or_ge k 100 with h100 | h100
  · exact exists_block_80_99 k h80 (Nat.lt_succ_iff.mp h100) hm hp
  rcases Nat.lt_or_ge k 120 with h120 | h120
  · exact exists_block_100_119 k h100 (Nat.lt_succ_iff.mp h120) hm hp
  rcases Nat.lt_or_ge k 140 with h140 | h140
  · exact exists_block_120_139 k h120 (Nat.lt_succ_iff.mp h140) hm hp
  rcases Nat.lt_or_ge k 160 with h160 | h160
  · exact exists_block_140_159 k h140 (Nat.lt_succ_iff.mp h160) hm hp
  rcases Nat.lt_or_ge k 180 with h180 | h180
  · exact exists_block_160_179 k h160 (Nat.lt_succ_iff.mp h180) hm hp
  rcases Nat.lt_or_ge k 200 with h200 | h200
  · exact exists_block_180_199 k h180 (Nat.lt_succ_iff.mp h200) hm hp
  exact exists_block_200_200 k h200 hN hm hp

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 200 → k % 3 = 2 → (2 * k + 1).Prime → ∃ p : ℕ, p.Prime ∧ k ^ 2 < p ∧ p < (k + 1) ^ 2

def H2 : Prop :=
  ∀ k : ℕ, 200 < k → k % 3 = 2 → (2 * k + 1).Prime → ∃ p : ℕ, p.Prime ∧ k ^ 2 < p ∧ p < (k + 1) ^ 2

theorem H1_holds : H1 := by
  intro k hhi hm hp
  exact exists_of_range k (Nat.zero_le k) hhi hm hp

theorem main : H1 → H2 → OMA.R_oeis_a111252_R1.H2 := by
  intro h1 h2 k hm hp
  rcases Nat.lt_or_ge 200 k with h | h
  · exact h2 k h hm hp
  · exact h1 k h hm hp

end OMA.R_oeis_a111252_R1_H2_R1
