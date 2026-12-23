import OMAReductions.R_oeis_a072296_R1_H2_R1_H2_R1
import Mathlib

/-
  Every n with 31 ≤ n ≤ 180: if 6n + 5 is prime and 2(6n + 5) - 3 is not, some 0 < d ≤ n has 6(n ∓ d) + 5 both prime.
  The leftover is every n > 180.
-/

namespace OMA.R_oeis_a072296_R1_H2_R1_H2_R1_H2_R1

private theorem exists_31 (hp : (6 * 31 + 5).Prime) (hq : ¬ (2 * (6 * 31 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 31 ∧ (6 * (31 - d) + 5).Prime ∧ (6 * (31 + d) + 5).Prime :=
  absurd hq (by norm_num)
private theorem exists_32 (hp : (6 * 32 + 5).Prime) (hq : ¬ (2 * (6 * 32 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 32 ∧ (6 * (32 - d) + 5).Prime ∧ (6 * (32 + d) + 5).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_33 (hp : (6 * 33 + 5).Prime) (hq : ¬ (2 * (6 * 33 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 33 ∧ (6 * (33 - d) + 5).Prime ∧ (6 * (33 + d) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_34 (hp : (6 * 34 + 5).Prime) (hq : ¬ (2 * (6 * 34 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 34 ∧ (6 * (34 - d) + 5).Prime ∧ (6 * (34 + d) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_35 (hp : (6 * 35 + 5).Prime) (hq : ¬ (2 * (6 * 35 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 35 ∧ (6 * (35 - d) + 5).Prime ∧ (6 * (35 + d) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_36 (hp : (6 * 36 + 5).Prime) (hq : ¬ (2 * (6 * 36 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 36 ∧ (6 * (36 - d) + 5).Prime ∧ (6 * (36 + d) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_37 (hp : (6 * 37 + 5).Prime) (hq : ¬ (2 * (6 * 37 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 37 ∧ (6 * (37 - d) + 5).Prime ∧ (6 * (37 + d) + 5).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_38 (hp : (6 * 38 + 5).Prime) (hq : ¬ (2 * (6 * 38 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 38 ∧ (6 * (38 - d) + 5).Prime ∧ (6 * (38 + d) + 5).Prime :=
  absurd hq (by norm_num)
private theorem exists_39 (hp : (6 * 39 + 5).Prime) (hq : ¬ (2 * (6 * 39 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 39 ∧ (6 * (39 - d) + 5).Prime ∧ (6 * (39 + d) + 5).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40 (hp : (6 * 40 + 5).Prime) (hq : ¬ (2 * (6 * 40 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 40 ∧ (6 * (40 - d) + 5).Prime ∧ (6 * (40 + d) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_41 (hp : (6 * 41 + 5).Prime) (hq : ¬ (2 * (6 * 41 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 41 ∧ (6 * (41 - d) + 5).Prime ∧ (6 * (41 + d) + 5).Prime :=
  absurd hq (by norm_num)
private theorem exists_42 (hp : (6 * 42 + 5).Prime) (hq : ¬ (2 * (6 * 42 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 42 ∧ (6 * (42 - d) + 5).Prime ∧ (6 * (42 + d) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_43 (hp : (6 * 43 + 5).Prime) (hq : ¬ (2 * (6 * 43 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 43 ∧ (6 * (43 - d) + 5).Prime ∧ (6 * (43 + d) + 5).Prime :=
  absurd hq (by norm_num)
private theorem exists_44 (hp : (6 * 44 + 5).Prime) (hq : ¬ (2 * (6 * 44 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 44 ∧ (6 * (44 - d) + 5).Prime ∧ (6 * (44 + d) + 5).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_45 (hp : (6 * 45 + 5).Prime) (hq : ¬ (2 * (6 * 45 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 45 ∧ (6 * (45 - d) + 5).Prime ∧ (6 * (45 + d) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_46 (hp : (6 * 46 + 5).Prime) (hq : ¬ (2 * (6 * 46 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 46 ∧ (6 * (46 - d) + 5).Prime ∧ (6 * (46 + d) + 5).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_47 (hp : (6 * 47 + 5).Prime) (hq : ¬ (2 * (6 * 47 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 47 ∧ (6 * (47 - d) + 5).Prime ∧ (6 * (47 + d) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_48 (hp : (6 * 48 + 5).Prime) (hq : ¬ (2 * (6 * 48 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 48 ∧ (6 * (48 - d) + 5).Prime ∧ (6 * (48 + d) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_49 (hp : (6 * 49 + 5).Prime) (hq : ¬ (2 * (6 * 49 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 49 ∧ (6 * (49 - d) + 5).Prime ∧ (6 * (49 + d) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_50 (hp : (6 * 50 + 5).Prime) (hq : ¬ (2 * (6 * 50 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 50 ∧ (6 * (50 - d) + 5).Prime ∧ (6 * (50 + d) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_51 (hp : (6 * 51 + 5).Prime) (hq : ¬ (2 * (6 * 51 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 51 ∧ (6 * (51 - d) + 5).Prime ∧ (6 * (51 + d) + 5).Prime :=
  absurd hq (by norm_num)
private theorem exists_52 (hp : (6 * 52 + 5).Prime) (hq : ¬ (2 * (6 * 52 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 52 ∧ (6 * (52 - d) + 5).Prime ∧ (6 * (52 + d) + 5).Prime :=
  absurd hq (by norm_num)
private theorem exists_53 (hp : (6 * 53 + 5).Prime) (hq : ¬ (2 * (6 * 53 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 53 ∧ (6 * (53 - d) + 5).Prime ∧ (6 * (53 + d) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_54 (hp : (6 * 54 + 5).Prime) (hq : ¬ (2 * (6 * 54 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 54 ∧ (6 * (54 - d) + 5).Prime ∧ (6 * (54 + d) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_55 (hp : (6 * 55 + 5).Prime) (hq : ¬ (2 * (6 * 55 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 55 ∧ (6 * (55 - d) + 5).Prime ∧ (6 * (55 + d) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_56 (hp : (6 * 56 + 5).Prime) (hq : ¬ (2 * (6 * 56 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 56 ∧ (6 * (56 - d) + 5).Prime ∧ (6 * (56 + d) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_57 (hp : (6 * 57 + 5).Prime) (hq : ¬ (2 * (6 * 57 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 57 ∧ (6 * (57 - d) + 5).Prime ∧ (6 * (57 + d) + 5).Prime :=
  absurd hq (by norm_num)
private theorem exists_58 (hp : (6 * 58 + 5).Prime) (hq : ¬ (2 * (6 * 58 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 58 ∧ (6 * (58 - d) + 5).Prime ∧ (6 * (58 + d) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_59 (hp : (6 * 59 + 5).Prime) (hq : ¬ (2 * (6 * 59 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 59 ∧ (6 * (59 - d) + 5).Prime ∧ (6 * (59 + d) + 5).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_60 (hp : (6 * 60 + 5).Prime) (hq : ¬ (2 * (6 * 60 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 60 ∧ (6 * (60 - d) + 5).Prime ∧ (6 * (60 + d) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_61 (hp : (6 * 61 + 5).Prime) (hq : ¬ (2 * (6 * 61 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 61 ∧ (6 * (61 - d) + 5).Prime ∧ (6 * (61 + d) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_62 (hp : (6 * 62 + 5).Prime) (hq : ¬ (2 * (6 * 62 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 62 ∧ (6 * (62 - d) + 5).Prime ∧ (6 * (62 + d) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_63 (hp : (6 * 63 + 5).Prime) (hq : ¬ (2 * (6 * 63 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 63 ∧ (6 * (63 - d) + 5).Prime ∧ (6 * (63 + d) + 5).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_64 (hp : (6 * 64 + 5).Prime) (hq : ¬ (2 * (6 * 64 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 64 ∧ (6 * (64 - d) + 5).Prime ∧ (6 * (64 + d) + 5).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65 (hp : (6 * 65 + 5).Prime) (hq : ¬ (2 * (6 * 65 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 65 ∧ (6 * (65 - d) + 5).Prime ∧ (6 * (65 + d) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_66 (hp : (6 * 66 + 5).Prime) (hq : ¬ (2 * (6 * 66 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 66 ∧ (6 * (66 - d) + 5).Prime ∧ (6 * (66 + d) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_67 (hp : (6 * 67 + 5).Prime) (hq : ¬ (2 * (6 * 67 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 67 ∧ (6 * (67 - d) + 5).Prime ∧ (6 * (67 + d) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_68 (hp : (6 * 68 + 5).Prime) (hq : ¬ (2 * (6 * 68 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 68 ∧ (6 * (68 - d) + 5).Prime ∧ (6 * (68 + d) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_69 (hp : (6 * 69 + 5).Prime) (hq : ¬ (2 * (6 * 69 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 69 ∧ (6 * (69 - d) + 5).Prime ∧ (6 * (69 + d) + 5).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_70 (hp : (6 * 70 + 5).Prime) (hq : ¬ (2 * (6 * 70 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 70 ∧ (6 * (70 - d) + 5).Prime ∧ (6 * (70 + d) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_71 (hp : (6 * 71 + 5).Prime) (hq : ¬ (2 * (6 * 71 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 71 ∧ (6 * (71 - d) + 5).Prime ∧ (6 * (71 + d) + 5).Prime :=
  absurd hq (by norm_num)
private theorem exists_72 (hp : (6 * 72 + 5).Prime) (hq : ¬ (2 * (6 * 72 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 72 ∧ (6 * (72 - d) + 5).Prime ∧ (6 * (72 + d) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_73 (hp : (6 * 73 + 5).Prime) (hq : ¬ (2 * (6 * 73 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 73 ∧ (6 * (73 - d) + 5).Prime ∧ (6 * (73 + d) + 5).Prime :=
  absurd hq (by norm_num)
private theorem exists_74 (hp : (6 * 74 + 5).Prime) (hq : ¬ (2 * (6 * 74 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 74 ∧ (6 * (74 - d) + 5).Prime ∧ (6 * (74 + d) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_75 (hp : (6 * 75 + 5).Prime) (hq : ¬ (2 * (6 * 75 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 75 ∧ (6 * (75 - d) + 5).Prime ∧ (6 * (75 + d) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_76 (hp : (6 * 76 + 5).Prime) (hq : ¬ (2 * (6 * 76 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 76 ∧ (6 * (76 - d) + 5).Prime ∧ (6 * (76 + d) + 5).Prime :=
  absurd hq (by norm_num)
private theorem exists_77 (hp : (6 * 77 + 5).Prime) (hq : ¬ (2 * (6 * 77 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 77 ∧ (6 * (77 - d) + 5).Prime ∧ (6 * (77 + d) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_78 (hp : (6 * 78 + 5).Prime) (hq : ¬ (2 * (6 * 78 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 78 ∧ (6 * (78 - d) + 5).Prime ∧ (6 * (78 + d) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_79 (hp : (6 * 79 + 5).Prime) (hq : ¬ (2 * (6 * 79 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 79 ∧ (6 * (79 - d) + 5).Prime ∧ (6 * (79 + d) + 5).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80 (hp : (6 * 80 + 5).Prime) (hq : ¬ (2 * (6 * 80 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 80 ∧ (6 * (80 - d) + 5).Prime ∧ (6 * (80 + d) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_81 (hp : (6 * 81 + 5).Prime) (hq : ¬ (2 * (6 * 81 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 81 ∧ (6 * (81 - d) + 5).Prime ∧ (6 * (81 + d) + 5).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_82 (hp : (6 * 82 + 5).Prime) (hq : ¬ (2 * (6 * 82 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 82 ∧ (6 * (82 - d) + 5).Prime ∧ (6 * (82 + d) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_83 (hp : (6 * 83 + 5).Prime) (hq : ¬ (2 * (6 * 83 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 83 ∧ (6 * (83 - d) + 5).Prime ∧ (6 * (83 + d) + 5).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_84 (hp : (6 * 84 + 5).Prime) (hq : ¬ (2 * (6 * 84 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 84 ∧ (6 * (84 - d) + 5).Prime ∧ (6 * (84 + d) + 5).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_85 (hp : (6 * 85 + 5).Prime) (hq : ¬ (2 * (6 * 85 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 85 ∧ (6 * (85 - d) + 5).Prime ∧ (6 * (85 + d) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_86 (hp : (6 * 86 + 5).Prime) (hq : ¬ (2 * (6 * 86 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 86 ∧ (6 * (86 - d) + 5).Prime ∧ (6 * (86 + d) + 5).Prime :=
  absurd hq (by norm_num)
private theorem exists_87 (hp : (6 * 87 + 5).Prime) (hq : ¬ (2 * (6 * 87 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 87 ∧ (6 * (87 - d) + 5).Prime ∧ (6 * (87 + d) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_88 (hp : (6 * 88 + 5).Prime) (hq : ¬ (2 * (6 * 88 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 88 ∧ (6 * (88 - d) + 5).Prime ∧ (6 * (88 + d) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_89 (hp : (6 * 89 + 5).Prime) (hq : ¬ (2 * (6 * 89 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 89 ∧ (6 * (89 - d) + 5).Prime ∧ (6 * (89 + d) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_90 (hp : (6 * 90 + 5).Prime) (hq : ¬ (2 * (6 * 90 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 90 ∧ (6 * (90 - d) + 5).Prime ∧ (6 * (90 + d) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_91 (hp : (6 * 91 + 5).Prime) (hq : ¬ (2 * (6 * 91 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 91 ∧ (6 * (91 - d) + 5).Prime ∧ (6 * (91 + d) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_92 (hp : (6 * 92 + 5).Prime) (hq : ¬ (2 * (6 * 92 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 92 ∧ (6 * (92 - d) + 5).Prime ∧ (6 * (92 + d) + 5).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_93 (hp : (6 * 93 + 5).Prime) (hq : ¬ (2 * (6 * 93 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 93 ∧ (6 * (93 - d) + 5).Prime ∧ (6 * (93 + d) + 5).Prime :=
  absurd hq (by norm_num)
private theorem exists_94 (hp : (6 * 94 + 5).Prime) (hq : ¬ (2 * (6 * 94 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 94 ∧ (6 * (94 - d) + 5).Prime ∧ (6 * (94 + d) + 5).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_95 (hp : (6 * 95 + 5).Prime) (hq : ¬ (2 * (6 * 95 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 95 ∧ (6 * (95 - d) + 5).Prime ∧ (6 * (95 + d) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_96 (hp : (6 * 96 + 5).Prime) (hq : ¬ (2 * (6 * 96 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 96 ∧ (6 * (96 - d) + 5).Prime ∧ (6 * (96 + d) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_97 (hp : (6 * 97 + 5).Prime) (hq : ¬ (2 * (6 * 97 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 97 ∧ (6 * (97 - d) + 5).Prime ∧ (6 * (97 + d) + 5).Prime :=
  absurd hq (by norm_num)
private theorem exists_98 (hp : (6 * 98 + 5).Prime) (hq : ¬ (2 * (6 * 98 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 98 ∧ (6 * (98 - d) + 5).Prime ∧ (6 * (98 + d) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_99 (hp : (6 * 99 + 5).Prime) (hq : ¬ (2 * (6 * 99 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 99 ∧ (6 * (99 - d) + 5).Prime ∧ (6 * (99 + d) + 5).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100 (hp : (6 * 100 + 5).Prime) (hq : ¬ (2 * (6 * 100 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 100 ∧ (6 * (100 - d) + 5).Prime ∧ (6 * (100 + d) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_101 (hp : (6 * 101 + 5).Prime) (hq : ¬ (2 * (6 * 101 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 101 ∧ (6 * (101 - d) + 5).Prime ∧ (6 * (101 + d) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_102 (hp : (6 * 102 + 5).Prime) (hq : ¬ (2 * (6 * 102 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 102 ∧ (6 * (102 - d) + 5).Prime ∧ (6 * (102 + d) + 5).Prime :=
  absurd hq (by norm_num)
private theorem exists_103 (hp : (6 * 103 + 5).Prime) (hq : ¬ (2 * (6 * 103 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 103 ∧ (6 * (103 - d) + 5).Prime ∧ (6 * (103 + d) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_104 (hp : (6 * 104 + 5).Prime) (hq : ¬ (2 * (6 * 104 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 104 ∧ (6 * (104 - d) + 5).Prime ∧ (6 * (104 + d) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_105 (hp : (6 * 105 + 5).Prime) (hq : ¬ (2 * (6 * 105 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 105 ∧ (6 * (105 - d) + 5).Prime ∧ (6 * (105 + d) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_106 (hp : (6 * 106 + 5).Prime) (hq : ¬ (2 * (6 * 106 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 106 ∧ (6 * (106 - d) + 5).Prime ∧ (6 * (106 + d) + 5).Prime :=
  absurd hq (by norm_num)
private theorem exists_107 (hp : (6 * 107 + 5).Prime) (hq : ¬ (2 * (6 * 107 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 107 ∧ (6 * (107 - d) + 5).Prime ∧ (6 * (107 + d) + 5).Prime :=
  absurd hq (by norm_num)
private theorem exists_108 (hp : (6 * 108 + 5).Prime) (hq : ¬ (2 * (6 * 108 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 108 ∧ (6 * (108 - d) + 5).Prime ∧ (6 * (108 + d) + 5).Prime :=
  absurd hq (by norm_num)
private theorem exists_109 (hp : (6 * 109 + 5).Prime) (hq : ¬ (2 * (6 * 109 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 109 ∧ (6 * (109 - d) + 5).Prime ∧ (6 * (109 + d) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_110 (hp : (6 * 110 + 5).Prime) (hq : ¬ (2 * (6 * 110 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 110 ∧ (6 * (110 - d) + 5).Prime ∧ (6 * (110 + d) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_111 (hp : (6 * 111 + 5).Prime) (hq : ¬ (2 * (6 * 111 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 111 ∧ (6 * (111 - d) + 5).Prime ∧ (6 * (111 + d) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_112 (hp : (6 * 112 + 5).Prime) (hq : ¬ (2 * (6 * 112 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 112 ∧ (6 * (112 - d) + 5).Prime ∧ (6 * (112 + d) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_113 (hp : (6 * 113 + 5).Prime) (hq : ¬ (2 * (6 * 113 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 113 ∧ (6 * (113 - d) + 5).Prime ∧ (6 * (113 + d) + 5).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_114 (hp : (6 * 114 + 5).Prime) (hq : ¬ (2 * (6 * 114 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 114 ∧ (6 * (114 - d) + 5).Prime ∧ (6 * (114 + d) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_115 (hp : (6 * 115 + 5).Prime) (hq : ¬ (2 * (6 * 115 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 115 ∧ (6 * (115 - d) + 5).Prime ∧ (6 * (115 + d) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_116 (hp : (6 * 116 + 5).Prime) (hq : ¬ (2 * (6 * 116 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 116 ∧ (6 * (116 - d) + 5).Prime ∧ (6 * (116 + d) + 5).Prime :=
  absurd hq (by norm_num)
private theorem exists_117 (hp : (6 * 117 + 5).Prime) (hq : ¬ (2 * (6 * 117 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 117 ∧ (6 * (117 - d) + 5).Prime ∧ (6 * (117 + d) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_118 (hp : (6 * 118 + 5).Prime) (hq : ¬ (2 * (6 * 118 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 118 ∧ (6 * (118 - d) + 5).Prime ∧ (6 * (118 + d) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_119 (hp : (6 * 119 + 5).Prime) (hq : ¬ (2 * (6 * 119 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 119 ∧ (6 * (119 - d) + 5).Prime ∧ (6 * (119 + d) + 5).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_120 (hp : (6 * 120 + 5).Prime) (hq : ¬ (2 * (6 * 120 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 120 ∧ (6 * (120 - d) + 5).Prime ∧ (6 * (120 + d) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_121 (hp : (6 * 121 + 5).Prime) (hq : ¬ (2 * (6 * 121 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 121 ∧ (6 * (121 - d) + 5).Prime ∧ (6 * (121 + d) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_122 (hp : (6 * 122 + 5).Prime) (hq : ¬ (2 * (6 * 122 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 122 ∧ (6 * (122 - d) + 5).Prime ∧ (6 * (122 + d) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_123 (hp : (6 * 123 + 5).Prime) (hq : ¬ (2 * (6 * 123 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 123 ∧ (6 * (123 - d) + 5).Prime ∧ (6 * (123 + d) + 5).Prime :=
  absurd hq (by norm_num)
private theorem exists_124 (hp : (6 * 124 + 5).Prime) (hq : ¬ (2 * (6 * 124 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 124 ∧ (6 * (124 - d) + 5).Prime ∧ (6 * (124 + d) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_125 (hp : (6 * 125 + 5).Prime) (hq : ¬ (2 * (6 * 125 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 125 ∧ (6 * (125 - d) + 5).Prime ∧ (6 * (125 + d) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_126 (hp : (6 * 126 + 5).Prime) (hq : ¬ (2 * (6 * 126 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 126 ∧ (6 * (126 - d) + 5).Prime ∧ (6 * (126 + d) + 5).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_127 (hp : (6 * 127 + 5).Prime) (hq : ¬ (2 * (6 * 127 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 127 ∧ (6 * (127 - d) + 5).Prime ∧ (6 * (127 + d) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_128 (hp : (6 * 128 + 5).Prime) (hq : ¬ (2 * (6 * 128 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 128 ∧ (6 * (128 - d) + 5).Prime ∧ (6 * (128 + d) + 5).Prime :=
  absurd hq (by norm_num)
private theorem exists_129 (hp : (6 * 129 + 5).Prime) (hq : ¬ (2 * (6 * 129 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 129 ∧ (6 * (129 - d) + 5).Prime ∧ (6 * (129 + d) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_130 (hp : (6 * 130 + 5).Prime) (hq : ¬ (2 * (6 * 130 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 130 ∧ (6 * (130 - d) + 5).Prime ∧ (6 * (130 + d) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_131 (hp : (6 * 131 + 5).Prime) (hq : ¬ (2 * (6 * 131 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 131 ∧ (6 * (131 - d) + 5).Prime ∧ (6 * (131 + d) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_132 (hp : (6 * 132 + 5).Prime) (hq : ¬ (2 * (6 * 132 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 132 ∧ (6 * (132 - d) + 5).Prime ∧ (6 * (132 + d) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_133 (hp : (6 * 133 + 5).Prime) (hq : ¬ (2 * (6 * 133 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 133 ∧ (6 * (133 - d) + 5).Prime ∧ (6 * (133 + d) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_134 (hp : (6 * 134 + 5).Prime) (hq : ¬ (2 * (6 * 134 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 134 ∧ (6 * (134 - d) + 5).Prime ∧ (6 * (134 + d) + 5).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_135 (hp : (6 * 135 + 5).Prime) (hq : ¬ (2 * (6 * 135 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 135 ∧ (6 * (135 - d) + 5).Prime ∧ (6 * (135 + d) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_136 (hp : (6 * 136 + 5).Prime) (hq : ¬ (2 * (6 * 136 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 136 ∧ (6 * (136 - d) + 5).Prime ∧ (6 * (136 + d) + 5).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_137 (hp : (6 * 137 + 5).Prime) (hq : ¬ (2 * (6 * 137 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 137 ∧ (6 * (137 - d) + 5).Prime ∧ (6 * (137 + d) + 5).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_138 (hp : (6 * 138 + 5).Prime) (hq : ¬ (2 * (6 * 138 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 138 ∧ (6 * (138 - d) + 5).Prime ∧ (6 * (138 + d) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_139 (hp : (6 * 139 + 5).Prime) (hq : ¬ (2 * (6 * 139 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 139 ∧ (6 * (139 - d) + 5).Prime ∧ (6 * (139 + d) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_140 (hp : (6 * 140 + 5).Prime) (hq : ¬ (2 * (6 * 140 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 140 ∧ (6 * (140 - d) + 5).Prime ∧ (6 * (140 + d) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_141 (hp : (6 * 141 + 5).Prime) (hq : ¬ (2 * (6 * 141 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 141 ∧ (6 * (141 - d) + 5).Prime ∧ (6 * (141 + d) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_142 (hp : (6 * 142 + 5).Prime) (hq : ¬ (2 * (6 * 142 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 142 ∧ (6 * (142 - d) + 5).Prime ∧ (6 * (142 + d) + 5).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_143 (hp : (6 * 143 + 5).Prime) (hq : ¬ (2 * (6 * 143 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 143 ∧ (6 * (143 - d) + 5).Prime ∧ (6 * (143 + d) + 5).Prime :=
  absurd hq (by norm_num)
private theorem exists_144 (hp : (6 * 144 + 5).Prime) (hq : ¬ (2 * (6 * 144 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 144 ∧ (6 * (144 - d) + 5).Prime ∧ (6 * (144 + d) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_145 (hp : (6 * 145 + 5).Prime) (hq : ¬ (2 * (6 * 145 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 145 ∧ (6 * (145 - d) + 5).Prime ∧ (6 * (145 + d) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_146 (hp : (6 * 146 + 5).Prime) (hq : ¬ (2 * (6 * 146 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 146 ∧ (6 * (146 - d) + 5).Prime ∧ (6 * (146 + d) + 5).Prime :=
  absurd hq (by norm_num)
private theorem exists_147 (hp : (6 * 147 + 5).Prime) (hq : ¬ (2 * (6 * 147 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 147 ∧ (6 * (147 - d) + 5).Prime ∧ (6 * (147 + d) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_148 (hp : (6 * 148 + 5).Prime) (hq : ¬ (2 * (6 * 148 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 148 ∧ (6 * (148 - d) + 5).Prime ∧ (6 * (148 + d) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_149 (hp : (6 * 149 + 5).Prime) (hq : ¬ (2 * (6 * 149 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 149 ∧ (6 * (149 - d) + 5).Prime ∧ (6 * (149 + d) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_150 (hp : (6 * 150 + 5).Prime) (hq : ¬ (2 * (6 * 150 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 150 ∧ (6 * (150 - d) + 5).Prime ∧ (6 * (150 + d) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_151 (hp : (6 * 151 + 5).Prime) (hq : ¬ (2 * (6 * 151 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 151 ∧ (6 * (151 - d) + 5).Prime ∧ (6 * (151 + d) + 5).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_152 (hp : (6 * 152 + 5).Prime) (hq : ¬ (2 * (6 * 152 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 152 ∧ (6 * (152 - d) + 5).Prime ∧ (6 * (152 + d) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_153 (hp : (6 * 153 + 5).Prime) (hq : ¬ (2 * (6 * 153 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 153 ∧ (6 * (153 - d) + 5).Prime ∧ (6 * (153 + d) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_154 (hp : (6 * 154 + 5).Prime) (hq : ¬ (2 * (6 * 154 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 154 ∧ (6 * (154 - d) + 5).Prime ∧ (6 * (154 + d) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_155 (hp : (6 * 155 + 5).Prime) (hq : ¬ (2 * (6 * 155 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 155 ∧ (6 * (155 - d) + 5).Prime ∧ (6 * (155 + d) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_156 (hp : (6 * 156 + 5).Prime) (hq : ¬ (2 * (6 * 156 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 156 ∧ (6 * (156 - d) + 5).Prime ∧ (6 * (156 + d) + 5).Prime :=
  absurd hq (by norm_num)
private theorem exists_157 (hp : (6 * 157 + 5).Prime) (hq : ¬ (2 * (6 * 157 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 157 ∧ (6 * (157 - d) + 5).Prime ∧ (6 * (157 + d) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_158 (hp : (6 * 158 + 5).Prime) (hq : ¬ (2 * (6 * 158 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 158 ∧ (6 * (158 - d) + 5).Prime ∧ (6 * (158 + d) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_159 (hp : (6 * 159 + 5).Prime) (hq : ¬ (2 * (6 * 159 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 159 ∧ (6 * (159 - d) + 5).Prime ∧ (6 * (159 + d) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_160 (hp : (6 * 160 + 5).Prime) (hq : ¬ (2 * (6 * 160 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 160 ∧ (6 * (160 - d) + 5).Prime ∧ (6 * (160 + d) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_161 (hp : (6 * 161 + 5).Prime) (hq : ¬ (2 * (6 * 161 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 161 ∧ (6 * (161 - d) + 5).Prime ∧ (6 * (161 + d) + 5).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_162 (hp : (6 * 162 + 5).Prime) (hq : ¬ (2 * (6 * 162 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 162 ∧ (6 * (162 - d) + 5).Prime ∧ (6 * (162 + d) + 5).Prime :=
  absurd hq (by norm_num)
private theorem exists_163 (hp : (6 * 163 + 5).Prime) (hq : ¬ (2 * (6 * 163 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 163 ∧ (6 * (163 - d) + 5).Prime ∧ (6 * (163 + d) + 5).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_164 (hp : (6 * 164 + 5).Prime) (hq : ¬ (2 * (6 * 164 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 164 ∧ (6 * (164 - d) + 5).Prime ∧ (6 * (164 + d) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_165 (hp : (6 * 165 + 5).Prime) (hq : ¬ (2 * (6 * 165 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 165 ∧ (6 * (165 - d) + 5).Prime ∧ (6 * (165 + d) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_166 (hp : (6 * 166 + 5).Prime) (hq : ¬ (2 * (6 * 166 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 166 ∧ (6 * (166 - d) + 5).Prime ∧ (6 * (166 + d) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_167 (hp : (6 * 167 + 5).Prime) (hq : ¬ (2 * (6 * 167 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 167 ∧ (6 * (167 - d) + 5).Prime ∧ (6 * (167 + d) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_168 (hp : (6 * 168 + 5).Prime) (hq : ¬ (2 * (6 * 168 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 168 ∧ (6 * (168 - d) + 5).Prime ∧ (6 * (168 + d) + 5).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_169 (hp : (6 * 169 + 5).Prime) (hq : ¬ (2 * (6 * 169 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 169 ∧ (6 * (169 - d) + 5).Prime ∧ (6 * (169 + d) + 5).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_170 (hp : (6 * 170 + 5).Prime) (hq : ¬ (2 * (6 * 170 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 170 ∧ (6 * (170 - d) + 5).Prime ∧ (6 * (170 + d) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_171 (hp : (6 * 171 + 5).Prime) (hq : ¬ (2 * (6 * 171 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 171 ∧ (6 * (171 - d) + 5).Prime ∧ (6 * (171 + d) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_172 (hp : (6 * 172 + 5).Prime) (hq : ¬ (2 * (6 * 172 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 172 ∧ (6 * (172 - d) + 5).Prime ∧ (6 * (172 + d) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_173 (hp : (6 * 173 + 5).Prime) (hq : ¬ (2 * (6 * 173 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 173 ∧ (6 * (173 - d) + 5).Prime ∧ (6 * (173 + d) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_174 (hp : (6 * 174 + 5).Prime) (hq : ¬ (2 * (6 * 174 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 174 ∧ (6 * (174 - d) + 5).Prime ∧ (6 * (174 + d) + 5).Prime :=
  ⟨17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_175 (hp : (6 * 175 + 5).Prime) (hq : ¬ (2 * (6 * 175 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 175 ∧ (6 * (175 - d) + 5).Prime ∧ (6 * (175 + d) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_176 (hp : (6 * 176 + 5).Prime) (hq : ¬ (2 * (6 * 176 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 176 ∧ (6 * (176 - d) + 5).Prime ∧ (6 * (176 + d) + 5).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_177 (hp : (6 * 177 + 5).Prime) (hq : ¬ (2 * (6 * 177 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 177 ∧ (6 * (177 - d) + 5).Prime ∧ (6 * (177 + d) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_178 (hp : (6 * 178 + 5).Prime) (hq : ¬ (2 * (6 * 178 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 178 ∧ (6 * (178 - d) + 5).Prime ∧ (6 * (178 + d) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_179 (hp : (6 * 179 + 5).Prime) (hq : ¬ (2 * (6 * 179 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 179 ∧ (6 * (179 - d) + 5).Prime ∧ (6 * (179 + d) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_180 (hp : (6 * 180 + 5).Prime) (hq : ¬ (2 * (6 * 180 + 5) - 3).Prime) : ∃ d : ℕ, 0 < d ∧ d ≤ 180 ∧ (6 * (180 - d) + 5).Prime ∧ (6 * (180 + d) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_block_31_50 (n : ℕ) (hlo : 31 ≤ n) (hhi : n ≤ 50) (hp : (6 * n + 5).Prime) (hq : ¬ (2 * (6 * n + 5) - 3).Prime) :
    ∃ d : ℕ, 0 < d ∧ d ≤ n ∧ (6 * (n - d) + 5).Prime ∧ (6 * (n + d) + 5).Prime := by
  interval_cases n
  · exact exists_31 hp hq
  · exact exists_32 hp hq
  · exact exists_33 hp hq
  · exact exists_34 hp hq
  · exact exists_35 hp hq
  · exact exists_36 hp hq
  · exact exists_37 hp hq
  · exact exists_38 hp hq
  · exact exists_39 hp hq
  · exact exists_40 hp hq
  · exact exists_41 hp hq
  · exact exists_42 hp hq
  · exact exists_43 hp hq
  · exact exists_44 hp hq
  · exact exists_45 hp hq
  · exact exists_46 hp hq
  · exact exists_47 hp hq
  · exact exists_48 hp hq
  · exact exists_49 hp hq
  · exact exists_50 hp hq
private theorem exists_block_51_70 (n : ℕ) (hlo : 51 ≤ n) (hhi : n ≤ 70) (hp : (6 * n + 5).Prime) (hq : ¬ (2 * (6 * n + 5) - 3).Prime) :
    ∃ d : ℕ, 0 < d ∧ d ≤ n ∧ (6 * (n - d) + 5).Prime ∧ (6 * (n + d) + 5).Prime := by
  interval_cases n
  · exact exists_51 hp hq
  · exact exists_52 hp hq
  · exact exists_53 hp hq
  · exact exists_54 hp hq
  · exact exists_55 hp hq
  · exact exists_56 hp hq
  · exact exists_57 hp hq
  · exact exists_58 hp hq
  · exact exists_59 hp hq
  · exact exists_60 hp hq
  · exact exists_61 hp hq
  · exact exists_62 hp hq
  · exact exists_63 hp hq
  · exact exists_64 hp hq
  · exact exists_65 hp hq
  · exact exists_66 hp hq
  · exact exists_67 hp hq
  · exact exists_68 hp hq
  · exact exists_69 hp hq
  · exact exists_70 hp hq
private theorem exists_block_71_90 (n : ℕ) (hlo : 71 ≤ n) (hhi : n ≤ 90) (hp : (6 * n + 5).Prime) (hq : ¬ (2 * (6 * n + 5) - 3).Prime) :
    ∃ d : ℕ, 0 < d ∧ d ≤ n ∧ (6 * (n - d) + 5).Prime ∧ (6 * (n + d) + 5).Prime := by
  interval_cases n
  · exact exists_71 hp hq
  · exact exists_72 hp hq
  · exact exists_73 hp hq
  · exact exists_74 hp hq
  · exact exists_75 hp hq
  · exact exists_76 hp hq
  · exact exists_77 hp hq
  · exact exists_78 hp hq
  · exact exists_79 hp hq
  · exact exists_80 hp hq
  · exact exists_81 hp hq
  · exact exists_82 hp hq
  · exact exists_83 hp hq
  · exact exists_84 hp hq
  · exact exists_85 hp hq
  · exact exists_86 hp hq
  · exact exists_87 hp hq
  · exact exists_88 hp hq
  · exact exists_89 hp hq
  · exact exists_90 hp hq
private theorem exists_block_91_110 (n : ℕ) (hlo : 91 ≤ n) (hhi : n ≤ 110) (hp : (6 * n + 5).Prime) (hq : ¬ (2 * (6 * n + 5) - 3).Prime) :
    ∃ d : ℕ, 0 < d ∧ d ≤ n ∧ (6 * (n - d) + 5).Prime ∧ (6 * (n + d) + 5).Prime := by
  interval_cases n
  · exact exists_91 hp hq
  · exact exists_92 hp hq
  · exact exists_93 hp hq
  · exact exists_94 hp hq
  · exact exists_95 hp hq
  · exact exists_96 hp hq
  · exact exists_97 hp hq
  · exact exists_98 hp hq
  · exact exists_99 hp hq
  · exact exists_100 hp hq
  · exact exists_101 hp hq
  · exact exists_102 hp hq
  · exact exists_103 hp hq
  · exact exists_104 hp hq
  · exact exists_105 hp hq
  · exact exists_106 hp hq
  · exact exists_107 hp hq
  · exact exists_108 hp hq
  · exact exists_109 hp hq
  · exact exists_110 hp hq
private theorem exists_block_111_130 (n : ℕ) (hlo : 111 ≤ n) (hhi : n ≤ 130) (hp : (6 * n + 5).Prime) (hq : ¬ (2 * (6 * n + 5) - 3).Prime) :
    ∃ d : ℕ, 0 < d ∧ d ≤ n ∧ (6 * (n - d) + 5).Prime ∧ (6 * (n + d) + 5).Prime := by
  interval_cases n
  · exact exists_111 hp hq
  · exact exists_112 hp hq
  · exact exists_113 hp hq
  · exact exists_114 hp hq
  · exact exists_115 hp hq
  · exact exists_116 hp hq
  · exact exists_117 hp hq
  · exact exists_118 hp hq
  · exact exists_119 hp hq
  · exact exists_120 hp hq
  · exact exists_121 hp hq
  · exact exists_122 hp hq
  · exact exists_123 hp hq
  · exact exists_124 hp hq
  · exact exists_125 hp hq
  · exact exists_126 hp hq
  · exact exists_127 hp hq
  · exact exists_128 hp hq
  · exact exists_129 hp hq
  · exact exists_130 hp hq
private theorem exists_block_131_150 (n : ℕ) (hlo : 131 ≤ n) (hhi : n ≤ 150) (hp : (6 * n + 5).Prime) (hq : ¬ (2 * (6 * n + 5) - 3).Prime) :
    ∃ d : ℕ, 0 < d ∧ d ≤ n ∧ (6 * (n - d) + 5).Prime ∧ (6 * (n + d) + 5).Prime := by
  interval_cases n
  · exact exists_131 hp hq
  · exact exists_132 hp hq
  · exact exists_133 hp hq
  · exact exists_134 hp hq
  · exact exists_135 hp hq
  · exact exists_136 hp hq
  · exact exists_137 hp hq
  · exact exists_138 hp hq
  · exact exists_139 hp hq
  · exact exists_140 hp hq
  · exact exists_141 hp hq
  · exact exists_142 hp hq
  · exact exists_143 hp hq
  · exact exists_144 hp hq
  · exact exists_145 hp hq
  · exact exists_146 hp hq
  · exact exists_147 hp hq
  · exact exists_148 hp hq
  · exact exists_149 hp hq
  · exact exists_150 hp hq
private theorem exists_block_151_170 (n : ℕ) (hlo : 151 ≤ n) (hhi : n ≤ 170) (hp : (6 * n + 5).Prime) (hq : ¬ (2 * (6 * n + 5) - 3).Prime) :
    ∃ d : ℕ, 0 < d ∧ d ≤ n ∧ (6 * (n - d) + 5).Prime ∧ (6 * (n + d) + 5).Prime := by
  interval_cases n
  · exact exists_151 hp hq
  · exact exists_152 hp hq
  · exact exists_153 hp hq
  · exact exists_154 hp hq
  · exact exists_155 hp hq
  · exact exists_156 hp hq
  · exact exists_157 hp hq
  · exact exists_158 hp hq
  · exact exists_159 hp hq
  · exact exists_160 hp hq
  · exact exists_161 hp hq
  · exact exists_162 hp hq
  · exact exists_163 hp hq
  · exact exists_164 hp hq
  · exact exists_165 hp hq
  · exact exists_166 hp hq
  · exact exists_167 hp hq
  · exact exists_168 hp hq
  · exact exists_169 hp hq
  · exact exists_170 hp hq
private theorem exists_block_171_180 (n : ℕ) (hlo : 171 ≤ n) (hhi : n ≤ 180) (hp : (6 * n + 5).Prime) (hq : ¬ (2 * (6 * n + 5) - 3).Prime) :
    ∃ d : ℕ, 0 < d ∧ d ≤ n ∧ (6 * (n - d) + 5).Prime ∧ (6 * (n + d) + 5).Prime := by
  interval_cases n
  · exact exists_171 hp hq
  · exact exists_172 hp hq
  · exact exists_173 hp hq
  · exact exists_174 hp hq
  · exact exists_175 hp hq
  · exact exists_176 hp hq
  · exact exists_177 hp hq
  · exact exists_178 hp hq
  · exact exists_179 hp hq
  · exact exists_180 hp hq

private theorem exists_of_range (n : ℕ) (hn : 30 < n) (hN : n ≤ 180) (hp : (6 * n + 5).Prime) (hq : ¬ (2 * (6 * n + 5) - 3).Prime) :
    ∃ d : ℕ, 0 < d ∧ d ≤ n ∧ (6 * (n - d) + 5).Prime ∧ (6 * (n + d) + 5).Prime := by
  rcases Nat.lt_or_ge n 51 with h51 | h51
  · exact exists_block_31_50 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h51) hp hq
  rcases Nat.lt_or_ge n 71 with h71 | h71
  · exact exists_block_51_70 n h51 (Nat.lt_succ_iff.mp h71) hp hq
  rcases Nat.lt_or_ge n 91 with h91 | h91
  · exact exists_block_71_90 n h71 (Nat.lt_succ_iff.mp h91) hp hq
  rcases Nat.lt_or_ge n 111 with h111 | h111
  · exact exists_block_91_110 n h91 (Nat.lt_succ_iff.mp h111) hp hq
  rcases Nat.lt_or_ge n 131 with h131 | h131
  · exact exists_block_111_130 n h111 (Nat.lt_succ_iff.mp h131) hp hq
  rcases Nat.lt_or_ge n 151 with h151 | h151
  · exact exists_block_131_150 n h131 (Nat.lt_succ_iff.mp h151) hp hq
  rcases Nat.lt_or_ge n 171 with h171 | h171
  · exact exists_block_151_170 n h151 (Nat.lt_succ_iff.mp h171) hp hq
  exact exists_block_171_180 n h171 hN hp hq

def H1 : Prop :=
  ∀ n : ℕ, 30 < n → n ≤ 180 → (6 * n + 5).Prime → ¬ (2 * (6 * n + 5) - 3).Prime → ∃ d : ℕ, 0 < d ∧ d ≤ n ∧ (6 * (n - d) + 5).Prime ∧ (6 * (n + d) + 5).Prime

def H2 : Prop :=
  ∀ n : ℕ, 180 < n → (6 * n + 5).Prime → ¬ (2 * (6 * n + 5) - 3).Prime → ∃ d : ℕ, 0 < d ∧ d ≤ n ∧ (6 * (n - d) + 5).Prime ∧ (6 * (n + d) + 5).Prime

theorem H1_holds : H1 := by
  intro n hn hN hp hq
  exact exists_of_range n hn hN hp hq

theorem main : H1 → H2 → OMA.R_oeis_a072296_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hl hp hq
  rcases Nat.lt_or_ge 180 n with h | h
  · exact h2 n h hp hq
  · exact h1 n hl h hp hq

end OMA.R_oeis_a072296_R1_H2_R1_H2_R1_H2_R1
