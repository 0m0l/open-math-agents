import OMAReductions.R_OeisA234809_conjecture_R1_H2_R2
import Mathlib

/-
  Every m with 4 ≤ m ≤ 200 satisfies OeisA234809 H2.
  The leftover is every m > 200.
-/

namespace OMA.R_OeisA234809_conjecture_R1_H2_R2_H2_R1

private theorem exists_4 (hp : (4 * 4 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 4 ∧ r * s < max 4001 (4 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_5 (_ : (4 * 5 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 5 ∧ r * s < max 4001 (5 ^ 2 / 2) :=
  ⟨3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6 (_ : (4 * 6 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 6 ∧ r * s < max 4001 (6 ^ 2 / 2) :=
  ⟨5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_7 (hp : (4 * 7 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 7 ∧ r * s < max 4001 (7 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_8 (_ : (4 * 8 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 8 ∧ r * s < max 4001 (8 ^ 2 / 2) :=
  ⟨3, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9 (hp : (4 * 9 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 9 ∧ r * s < max 4001 (9 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_10 (hp : (4 * 10 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 10 ∧ r * s < max 4001 (10 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_11 (_ : (4 * 11 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 11 ∧ r * s < max 4001 (11 ^ 2 / 2) :=
  ⟨3, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_12 (_ : (4 * 12 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 12 ∧ r * s < max 4001 (12 ^ 2 / 2) :=
  ⟨5, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_13 (hp : (4 * 13 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 13 ∧ r * s < max 4001 (13 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_14 (hp : (4 * 14 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 14 ∧ r * s < max 4001 (14 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_15 (_ : (4 * 15 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 15 ∧ r * s < max 4001 (15 ^ 2 / 2) :=
  ⟨7, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16 (hp : (4 * 16 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 16 ∧ r * s < max 4001 (16 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_17 (_ : (4 * 17 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 17 ∧ r * s < max 4001 (17 ^ 2 / 2) :=
  ⟨3, 31, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18 (_ : (4 * 18 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 18 ∧ r * s < max 4001 (18 ^ 2 / 2) :=
  ⟨5, 31, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_19 (hp : (4 * 19 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 19 ∧ r * s < max 4001 (19 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_20 (_ : (4 * 20 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 20 ∧ r * s < max 4001 (20 ^ 2 / 2) :=
  ⟨3, 37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_21 (_ : (4 * 21 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 21 ∧ r * s < max 4001 (21 ^ 2 / 2) :=
  ⟨5, 37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_22 (hp : (4 * 22 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 22 ∧ r * s < max 4001 (22 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_23 (hp : (4 * 23 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 23 ∧ r * s < max 4001 (23 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_24 (hp : (4 * 24 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 24 ∧ r * s < max 4001 (24 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_25 (hp : (4 * 25 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 25 ∧ r * s < max 4001 (25 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_26 (_ : (4 * 26 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 26 ∧ r * s < max 4001 (26 ^ 2 / 2) :=
  ⟨5, 47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_27 (_ : (4 * 27 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 27 ∧ r * s < max 4001 (27 ^ 2 / 2) :=
  ⟨7, 47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_28 (hp : (4 * 28 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 28 ∧ r * s < max 4001 (28 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_29 (hp : (4 * 29 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 29 ∧ r * s < max 4001 (29 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_30 (hp : (4 * 30 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 30 ∧ r * s < max 4001 (30 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_31 (hp : (4 * 31 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 31 ∧ r * s < max 4001 (31 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_32 (_ : (4 * 32 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 32 ∧ r * s < max 4001 (32 ^ 2 / 2) :=
  ⟨3, 61, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_33 (_ : (4 * 33 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 33 ∧ r * s < max 4001 (33 ^ 2 / 2) :=
  ⟨5, 61, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_34 (hp : (4 * 34 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 34 ∧ r * s < max 4001 (34 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_35 (_ : (4 * 35 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 35 ∧ r * s < max 4001 (35 ^ 2 / 2) :=
  ⟨3, 67, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_36 (hp : (4 * 36 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 36 ∧ r * s < max 4001 (36 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_37 (hp : (4 * 37 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 37 ∧ r * s < max 4001 (37 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_38 (_ : (4 * 38 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 38 ∧ r * s < max 4001 (38 ^ 2 / 2) :=
  ⟨3, 73, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_39 (hp : (4 * 39 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 39 ∧ r * s < max 4001 (39 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_40 (hp : (4 * 40 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 40 ∧ r * s < max 4001 (40 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_41 (_ : (4 * 41 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 41 ∧ r * s < max 4001 (41 ^ 2 / 2) :=
  ⟨3, 79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_42 (_ : (4 * 42 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 42 ∧ r * s < max 4001 (42 ^ 2 / 2) :=
  ⟨5, 79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_43 (hp : (4 * 43 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 43 ∧ r * s < max 4001 (43 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_44 (hp : (4 * 44 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 44 ∧ r * s < max 4001 (44 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_45 (_ : (4 * 45 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 45 ∧ r * s < max 4001 (45 ^ 2 / 2) :=
  ⟨7, 83, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_46 (hp : (4 * 46 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 46 ∧ r * s < max 4001 (46 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_47 (hp : (4 * 47 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 47 ∧ r * s < max 4001 (47 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_48 (_ : (4 * 48 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 48 ∧ r * s < max 4001 (48 ^ 2 / 2) :=
  ⟨7, 89, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_49 (hp : (4 * 49 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 49 ∧ r * s < max 4001 (49 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_50 (_ : (4 * 50 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 50 ∧ r * s < max 4001 (50 ^ 2 / 2) :=
  ⟨3, 97, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_51 (hp : (4 * 51 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 51 ∧ r * s < max 4001 (51 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_52 (hp : (4 * 52 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 52 ∧ r * s < max 4001 (52 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_53 (_ : (4 * 53 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 53 ∧ r * s < max 4001 (53 ^ 2 / 2) :=
  ⟨3, 103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_54 (hp : (4 * 54 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 54 ∧ r * s < max 4001 (54 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_55 (hp : (4 * 55 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 55 ∧ r * s < max 4001 (55 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_56 (_ : (4 * 56 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 56 ∧ r * s < max 4001 (56 ^ 2 / 2) :=
  ⟨3, 109, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_57 (_ : (4 * 57 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 57 ∧ r * s < max 4001 (57 ^ 2 / 2) :=
  ⟨5, 109, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_58 (hp : (4 * 58 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 58 ∧ r * s < max 4001 (58 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_59 (hp : (4 * 59 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 59 ∧ r * s < max 4001 (59 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_60 (_ : (4 * 60 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 60 ∧ r * s < max 4001 (60 ^ 2 / 2) :=
  ⟨7, 113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_61 (hp : (4 * 61 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 61 ∧ r * s < max 4001 (61 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_62 (hp : (4 * 62 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 62 ∧ r * s < max 4001 (62 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_63 (_ : (4 * 63 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 63 ∧ r * s < max 4001 (63 ^ 2 / 2) :=
  ⟨13, 113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_64 (hp : (4 * 64 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 64 ∧ r * s < max 4001 (64 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_65 (hp : (4 * 65 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 65 ∧ r * s < max 4001 (65 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_66 (_ : (4 * 66 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 66 ∧ r * s < max 4001 (66 ^ 2 / 2) :=
  ⟨5, 127, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_67 (hp : (4 * 67 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 67 ∧ r * s < max 4001 (67 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_68 (_ : (4 * 68 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 68 ∧ r * s < max 4001 (68 ^ 2 / 2) :=
  ⟨5, 131, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_69 (hp : (4 * 69 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 69 ∧ r * s < max 4001 (69 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_70 (hp : (4 * 70 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 70 ∧ r * s < max 4001 (70 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_71 (_ : (4 * 71 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 71 ∧ r * s < max 4001 (71 ^ 2 / 2) :=
  ⟨3, 139, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_72 (hp : (4 * 72 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 72 ∧ r * s < max 4001 (72 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_73 (hp : (4 * 73 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 73 ∧ r * s < max 4001 (73 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_74 (hp : (4 * 74 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 74 ∧ r * s < max 4001 (74 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_75 (hp : (4 * 75 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 75 ∧ r * s < max 4001 (75 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_76 (hp : (4 * 76 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 76 ∧ r * s < max 4001 (76 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_77 (_ : (4 * 77 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 77 ∧ r * s < max 4001 (77 ^ 2 / 2) :=
  ⟨3, 151, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_78 (_ : (4 * 78 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 78 ∧ r * s < max 4001 (78 ^ 2 / 2) :=
  ⟨5, 151, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_79 (hp : (4 * 79 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 79 ∧ r * s < max 4001 (79 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_80 (hp : (4 * 80 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 80 ∧ r * s < max 4001 (80 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_81 (hp : (4 * 81 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 81 ∧ r * s < max 4001 (81 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_82 (hp : (4 * 82 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 82 ∧ r * s < max 4001 (82 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_83 (_ : (4 * 83 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 83 ∧ r * s < max 4001 (83 ^ 2 / 2) :=
  ⟨3, 163, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_84 (hp : (4 * 84 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 84 ∧ r * s < max 4001 (84 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_85 (hp : (4 * 85 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 85 ∧ r * s < max 4001 (85 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_86 (hp : (4 * 86 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 86 ∧ r * s < max 4001 (86 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_87 (_ : (4 * 87 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 87 ∧ r * s < max 4001 (87 ^ 2 / 2) :=
  ⟨7, 167, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_88 (hp : (4 * 88 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 88 ∧ r * s < max 4001 (88 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_89 (hp : (4 * 89 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 89 ∧ r * s < max 4001 (89 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_90 (_ : (4 * 90 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 90 ∧ r * s < max 4001 (90 ^ 2 / 2) :=
  ⟨7, 173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_91 (hp : (4 * 91 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 91 ∧ r * s < max 4001 (91 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_92 (_ : (4 * 92 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 92 ∧ r * s < max 4001 (92 ^ 2 / 2) :=
  ⟨3, 181, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_93 (hp : (4 * 93 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 93 ∧ r * s < max 4001 (93 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_94 (hp : (4 * 94 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 94 ∧ r * s < max 4001 (94 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_95 (_ : (4 * 95 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 95 ∧ r * s < max 4001 (95 ^ 2 / 2) :=
  ⟨11, 179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_96 (_ : (4 * 96 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 96 ∧ r * s < max 4001 (96 ^ 2 / 2) :=
  ⟨11, 181, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_97 (hp : (4 * 97 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 97 ∧ r * s < max 4001 (97 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_98 (hp : (4 * 98 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 98 ∧ r * s < max 4001 (98 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_99 (hp : (4 * 99 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 99 ∧ r * s < max 4001 (99 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_100 (hp : (4 * 100 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 100 ∧ r * s < max 4001 (100 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_101 (hp : (4 * 101 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 101 ∧ r * s < max 4001 (101 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_102 (hp : (4 * 102 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 102 ∧ r * s < max 4001 (102 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_103 (hp : (4 * 103 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 103 ∧ r * s < max 4001 (103 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_104 (hp : (4 * 104 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 104 ∧ r * s < max 4001 (104 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_105 (_ : (4 * 105 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 105 ∧ r * s < max 4001 (105 ^ 2 / 2) :=
  ⟨11, 199, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_106 (hp : (4 * 106 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 106 ∧ r * s < max 4001 (106 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_107 (hp : (4 * 107 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 107 ∧ r * s < max 4001 (107 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_108 (_ : (4 * 108 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 108 ∧ r * s < max 4001 (108 ^ 2 / 2) :=
  ⟨5, 211, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_109 (hp : (4 * 109 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 109 ∧ r * s < max 4001 (109 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_110 (_ : (4 * 110 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 110 ∧ r * s < max 4001 (110 ^ 2 / 2) :=
  ⟨23, 197, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_111 (_ : (4 * 111 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 111 ∧ r * s < max 4001 (111 ^ 2 / 2) :=
  ⟨11, 211, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_112 (hp : (4 * 112 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 112 ∧ r * s < max 4001 (112 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_113 (hp : (4 * 113 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 113 ∧ r * s < max 4001 (113 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_114 (hp : (4 * 114 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 114 ∧ r * s < max 4001 (114 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_115 (hp : (4 * 115 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 115 ∧ r * s < max 4001 (115 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_116 (_ : (4 * 116 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 116 ∧ r * s < max 4001 (116 ^ 2 / 2) :=
  ⟨3, 229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_117 (_ : (4 * 117 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 117 ∧ r * s < max 4001 (117 ^ 2 / 2) :=
  ⟨5, 229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_118 (hp : (4 * 118 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 118 ∧ r * s < max 4001 (118 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_119 (hp : (4 * 119 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 119 ∧ r * s < max 4001 (119 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_120 (_ : (4 * 120 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 120 ∧ r * s < max 4001 (120 ^ 2 / 2) :=
  ⟨7, 233, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_121 (hp : (4 * 121 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 121 ∧ r * s < max 4001 (121 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_122 (_ : (4 * 122 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 122 ∧ r * s < max 4001 (122 ^ 2 / 2) :=
  ⟨3, 241, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_123 (_ : (4 * 123 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 123 ∧ r * s < max 4001 (123 ^ 2 / 2) :=
  ⟨5, 241, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_124 (hp : (4 * 124 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 124 ∧ r * s < max 4001 (124 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_125 (_ : (4 * 125 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 125 ∧ r * s < max 4001 (125 ^ 2 / 2) :=
  ⟨11, 239, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_126 (_ : (4 * 126 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 126 ∧ r * s < max 4001 (126 ^ 2 / 2) :=
  ⟨11, 241, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_127 (hp : (4 * 127 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 127 ∧ r * s < max 4001 (127 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_128 (hp : (4 * 128 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 128 ∧ r * s < max 4001 (128 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_129 (hp : (4 * 129 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 129 ∧ r * s < max 4001 (129 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_130 (hp : (4 * 130 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 130 ∧ r * s < max 4001 (130 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_131 (_ : (4 * 131 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 131 ∧ r * s < max 4001 (131 ^ 2 / 2) :=
  ⟨5, 257, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_132 (hp : (4 * 132 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 132 ∧ r * s < max 4001 (132 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_133 (hp : (4 * 133 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 133 ∧ r * s < max 4001 (133 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_134 (hp : (4 * 134 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 134 ∧ r * s < max 4001 (134 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_135 (hp : (4 * 135 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 135 ∧ r * s < max 4001 (135 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_136 (hp : (4 * 136 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 136 ∧ r * s < max 4001 (136 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_137 (_ : (4 * 137 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 137 ∧ r * s < max 4001 (137 ^ 2 / 2) :=
  ⟨3, 271, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_138 (hp : (4 * 138 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 138 ∧ r * s < max 4001 (138 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_139 (hp : (4 * 139 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 139 ∧ r * s < max 4001 (139 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_140 (hp : (4 * 140 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 140 ∧ r * s < max 4001 (140 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_141 (_ : (4 * 141 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 141 ∧ r * s < max 4001 (141 ^ 2 / 2) :=
  ⟨5, 277, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_142 (hp : (4 * 142 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 142 ∧ r * s < max 4001 (142 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_143 (_ : (4 * 143 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 143 ∧ r * s < max 4001 (143 ^ 2 / 2) :=
  ⟨3, 283, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_144 (hp : (4 * 144 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 144 ∧ r * s < max 4001 (144 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_145 (hp : (4 * 145 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 145 ∧ r * s < max 4001 (145 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_146 (hp : (4 * 146 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 146 ∧ r * s < max 4001 (146 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_147 (_ : (4 * 147 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 147 ∧ r * s < max 4001 (147 ^ 2 / 2) :=
  ⟨11, 283, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_148 (hp : (4 * 148 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 148 ∧ r * s < max 4001 (148 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_149 (hp : (4 * 149 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 149 ∧ r * s < max 4001 (149 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_150 (_ : (4 * 150 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 150 ∧ r * s < max 4001 (150 ^ 2 / 2) :=
  ⟨7, 293, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_151 (hp : (4 * 151 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 151 ∧ r * s < max 4001 (151 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_152 (_ : (4 * 152 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 152 ∧ r * s < max 4001 (152 ^ 2 / 2) :=
  ⟨11, 293, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_153 (hp : (4 * 153 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 153 ∧ r * s < max 4001 (153 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_154 (hp : (4 * 154 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 154 ∧ r * s < max 4001 (154 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_155 (_ : (4 * 155 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 155 ∧ r * s < max 4001 (155 ^ 2 / 2) :=
  ⟨3, 307, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_156 (hp : (4 * 156 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 156 ∧ r * s < max 4001 (156 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_157 (hp : (4 * 157 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 157 ∧ r * s < max 4001 (157 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_158 (_ : (4 * 158 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 158 ∧ r * s < max 4001 (158 ^ 2 / 2) :=
  ⟨3, 313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_159 (hp : (4 * 159 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 159 ∧ r * s < max 4001 (159 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_160 (hp : (4 * 160 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 160 ∧ r * s < max 4001 (160 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_161 (_ : (4 * 161 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 161 ∧ r * s < max 4001 (161 ^ 2 / 2) :=
  ⟨5, 317, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_162 (_ : (4 * 162 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 162 ∧ r * s < max 4001 (162 ^ 2 / 2) :=
  ⟨7, 317, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_163 (hp : (4 * 163 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 163 ∧ r * s < max 4001 (163 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_164 (hp : (4 * 164 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 164 ∧ r * s < max 4001 (164 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_165 (_ : (4 * 165 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 165 ∧ r * s < max 4001 (165 ^ 2 / 2) :=
  ⟨13, 317, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_166 (hp : (4 * 166 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 166 ∧ r * s < max 4001 (166 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_167 (hp : (4 * 167 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 167 ∧ r * s < max 4001 (167 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_168 (hp : (4 * 168 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 168 ∧ r * s < max 4001 (168 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_169 (hp : (4 * 169 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 169 ∧ r * s < max 4001 (169 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_170 (hp : (4 * 170 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 170 ∧ r * s < max 4001 (170 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_171 (_ : (4 * 171 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 171 ∧ r * s < max 4001 (171 ^ 2 / 2) :=
  ⟨5, 337, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_172 (hp : (4 * 172 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 172 ∧ r * s < max 4001 (172 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_173 (_ : (4 * 173 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 173 ∧ r * s < max 4001 (173 ^ 2 / 2) :=
  ⟨29, 317, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_174 (hp : (4 * 174 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 174 ∧ r * s < max 4001 (174 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_175 (hp : (4 * 175 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 175 ∧ r * s < max 4001 (175 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_176 (hp : (4 * 176 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 176 ∧ r * s < max 4001 (176 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_177 (hp : (4 * 177 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 177 ∧ r * s < max 4001 (177 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_178 (hp : (4 * 178 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 178 ∧ r * s < max 4001 (178 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_179 (hp : (4 * 179 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 179 ∧ r * s < max 4001 (179 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_180 (_ : (4 * 180 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 180 ∧ r * s < max 4001 (180 ^ 2 / 2) :=
  ⟨7, 353, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_181 (hp : (4 * 181 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 181 ∧ r * s < max 4001 (181 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_182 (_ : (4 * 182 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 182 ∧ r * s < max 4001 (182 ^ 2 / 2) :=
  ⟨5, 359, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_183 (hp : (4 * 183 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 183 ∧ r * s < max 4001 (183 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_184 (hp : (4 * 184 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 184 ∧ r * s < max 4001 (184 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_185 (_ : (4 * 185 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 185 ∧ r * s < max 4001 (185 ^ 2 / 2) :=
  ⟨3, 367, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_186 (_ : (4 * 186 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 186 ∧ r * s < max 4001 (186 ^ 2 / 2) :=
  ⟨5, 367, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_187 (hp : (4 * 187 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 187 ∧ r * s < max 4001 (187 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_188 (_ : (4 * 188 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 188 ∧ r * s < max 4001 (188 ^ 2 / 2) :=
  ⟨3, 373, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_189 (hp : (4 * 189 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 189 ∧ r * s < max 4001 (189 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_190 (hp : (4 * 190 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 190 ∧ r * s < max 4001 (190 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_191 (hp : (4 * 191 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 191 ∧ r * s < max 4001 (191 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_192 (hp : (4 * 192 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 192 ∧ r * s < max 4001 (192 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_193 (hp : (4 * 193 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 193 ∧ r * s < max 4001 (193 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_194 (hp : (4 * 194 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 194 ∧ r * s < max 4001 (194 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_195 (hp : (4 * 195 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 195 ∧ r * s < max 4001 (195 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_196 (hp : (4 * 196 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 196 ∧ r * s < max 4001 (196 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_197 (_ : (4 * 197 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 197 ∧ r * s < max 4001 (197 ^ 2 / 2) :=
  ⟨5, 389, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_198 (hp : (4 * 198 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 198 ∧ r * s < max 4001 (198 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_199 (hp : (4 * 199 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 199 ∧ r * s < max 4001 (199 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_200 (hp : (4 * 200 - 1).Prime) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * 200 ∧ r * s < max 4001 (200 ^ 2 / 2) :=
  absurd hp (by norm_num)
private theorem exists_block_4_23 (m : ℕ) (hlo : 4 ≤ m) (hhi : m ≤ 23) (hp : (4 * m - 1).Prime) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * m ∧ r * s < max 4001 (m ^ 2 / 2) := by
  interval_cases m
  · exact exists_4 hp
  · exact exists_5 hp
  · exact exists_6 hp
  · exact exists_7 hp
  · exact exists_8 hp
  · exact exists_9 hp
  · exact exists_10 hp
  · exact exists_11 hp
  · exact exists_12 hp
  · exact exists_13 hp
  · exact exists_14 hp
  · exact exists_15 hp
  · exact exists_16 hp
  · exact exists_17 hp
  · exact exists_18 hp
  · exact exists_19 hp
  · exact exists_20 hp
  · exact exists_21 hp
  · exact exists_22 hp
  · exact exists_23 hp
private theorem exists_block_24_43 (m : ℕ) (hlo : 24 ≤ m) (hhi : m ≤ 43) (hp : (4 * m - 1).Prime) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * m ∧ r * s < max 4001 (m ^ 2 / 2) := by
  interval_cases m
  · exact exists_24 hp
  · exact exists_25 hp
  · exact exists_26 hp
  · exact exists_27 hp
  · exact exists_28 hp
  · exact exists_29 hp
  · exact exists_30 hp
  · exact exists_31 hp
  · exact exists_32 hp
  · exact exists_33 hp
  · exact exists_34 hp
  · exact exists_35 hp
  · exact exists_36 hp
  · exact exists_37 hp
  · exact exists_38 hp
  · exact exists_39 hp
  · exact exists_40 hp
  · exact exists_41 hp
  · exact exists_42 hp
  · exact exists_43 hp
private theorem exists_block_44_63 (m : ℕ) (hlo : 44 ≤ m) (hhi : m ≤ 63) (hp : (4 * m - 1).Prime) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * m ∧ r * s < max 4001 (m ^ 2 / 2) := by
  interval_cases m
  · exact exists_44 hp
  · exact exists_45 hp
  · exact exists_46 hp
  · exact exists_47 hp
  · exact exists_48 hp
  · exact exists_49 hp
  · exact exists_50 hp
  · exact exists_51 hp
  · exact exists_52 hp
  · exact exists_53 hp
  · exact exists_54 hp
  · exact exists_55 hp
  · exact exists_56 hp
  · exact exists_57 hp
  · exact exists_58 hp
  · exact exists_59 hp
  · exact exists_60 hp
  · exact exists_61 hp
  · exact exists_62 hp
  · exact exists_63 hp
private theorem exists_block_64_83 (m : ℕ) (hlo : 64 ≤ m) (hhi : m ≤ 83) (hp : (4 * m - 1).Prime) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * m ∧ r * s < max 4001 (m ^ 2 / 2) := by
  interval_cases m
  · exact exists_64 hp
  · exact exists_65 hp
  · exact exists_66 hp
  · exact exists_67 hp
  · exact exists_68 hp
  · exact exists_69 hp
  · exact exists_70 hp
  · exact exists_71 hp
  · exact exists_72 hp
  · exact exists_73 hp
  · exact exists_74 hp
  · exact exists_75 hp
  · exact exists_76 hp
  · exact exists_77 hp
  · exact exists_78 hp
  · exact exists_79 hp
  · exact exists_80 hp
  · exact exists_81 hp
  · exact exists_82 hp
  · exact exists_83 hp
private theorem exists_block_84_103 (m : ℕ) (hlo : 84 ≤ m) (hhi : m ≤ 103) (hp : (4 * m - 1).Prime) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * m ∧ r * s < max 4001 (m ^ 2 / 2) := by
  interval_cases m
  · exact exists_84 hp
  · exact exists_85 hp
  · exact exists_86 hp
  · exact exists_87 hp
  · exact exists_88 hp
  · exact exists_89 hp
  · exact exists_90 hp
  · exact exists_91 hp
  · exact exists_92 hp
  · exact exists_93 hp
  · exact exists_94 hp
  · exact exists_95 hp
  · exact exists_96 hp
  · exact exists_97 hp
  · exact exists_98 hp
  · exact exists_99 hp
  · exact exists_100 hp
  · exact exists_101 hp
  · exact exists_102 hp
  · exact exists_103 hp
private theorem exists_block_104_123 (m : ℕ) (hlo : 104 ≤ m) (hhi : m ≤ 123) (hp : (4 * m - 1).Prime) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * m ∧ r * s < max 4001 (m ^ 2 / 2) := by
  interval_cases m
  · exact exists_104 hp
  · exact exists_105 hp
  · exact exists_106 hp
  · exact exists_107 hp
  · exact exists_108 hp
  · exact exists_109 hp
  · exact exists_110 hp
  · exact exists_111 hp
  · exact exists_112 hp
  · exact exists_113 hp
  · exact exists_114 hp
  · exact exists_115 hp
  · exact exists_116 hp
  · exact exists_117 hp
  · exact exists_118 hp
  · exact exists_119 hp
  · exact exists_120 hp
  · exact exists_121 hp
  · exact exists_122 hp
  · exact exists_123 hp
private theorem exists_block_124_143 (m : ℕ) (hlo : 124 ≤ m) (hhi : m ≤ 143) (hp : (4 * m - 1).Prime) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * m ∧ r * s < max 4001 (m ^ 2 / 2) := by
  interval_cases m
  · exact exists_124 hp
  · exact exists_125 hp
  · exact exists_126 hp
  · exact exists_127 hp
  · exact exists_128 hp
  · exact exists_129 hp
  · exact exists_130 hp
  · exact exists_131 hp
  · exact exists_132 hp
  · exact exists_133 hp
  · exact exists_134 hp
  · exact exists_135 hp
  · exact exists_136 hp
  · exact exists_137 hp
  · exact exists_138 hp
  · exact exists_139 hp
  · exact exists_140 hp
  · exact exists_141 hp
  · exact exists_142 hp
  · exact exists_143 hp
private theorem exists_block_144_163 (m : ℕ) (hlo : 144 ≤ m) (hhi : m ≤ 163) (hp : (4 * m - 1).Prime) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * m ∧ r * s < max 4001 (m ^ 2 / 2) := by
  interval_cases m
  · exact exists_144 hp
  · exact exists_145 hp
  · exact exists_146 hp
  · exact exists_147 hp
  · exact exists_148 hp
  · exact exists_149 hp
  · exact exists_150 hp
  · exact exists_151 hp
  · exact exists_152 hp
  · exact exists_153 hp
  · exact exists_154 hp
  · exact exists_155 hp
  · exact exists_156 hp
  · exact exists_157 hp
  · exact exists_158 hp
  · exact exists_159 hp
  · exact exists_160 hp
  · exact exists_161 hp
  · exact exists_162 hp
  · exact exists_163 hp
private theorem exists_block_164_183 (m : ℕ) (hlo : 164 ≤ m) (hhi : m ≤ 183) (hp : (4 * m - 1).Prime) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * m ∧ r * s < max 4001 (m ^ 2 / 2) := by
  interval_cases m
  · exact exists_164 hp
  · exact exists_165 hp
  · exact exists_166 hp
  · exact exists_167 hp
  · exact exists_168 hp
  · exact exists_169 hp
  · exact exists_170 hp
  · exact exists_171 hp
  · exact exists_172 hp
  · exact exists_173 hp
  · exact exists_174 hp
  · exact exists_175 hp
  · exact exists_176 hp
  · exact exists_177 hp
  · exact exists_178 hp
  · exact exists_179 hp
  · exact exists_180 hp
  · exact exists_181 hp
  · exact exists_182 hp
  · exact exists_183 hp
private theorem exists_block_184_200 (m : ℕ) (hlo : 184 ≤ m) (hhi : m ≤ 200) (hp : (4 * m - 1).Prime) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * m ∧ r * s < max 4001 (m ^ 2 / 2) := by
  interval_cases m
  · exact exists_184 hp
  · exact exists_185 hp
  · exact exists_186 hp
  · exact exists_187 hp
  · exact exists_188 hp
  · exact exists_189 hp
  · exact exists_190 hp
  · exact exists_191 hp
  · exact exists_192 hp
  · exact exists_193 hp
  · exact exists_194 hp
  · exact exists_195 hp
  · exact exists_196 hp
  · exact exists_197 hp
  · exact exists_198 hp
  · exact exists_199 hp
  · exact exists_200 hp

private theorem exists_of_range (m : ℕ) (hn : 3 < m) (hN : m ≤ 200) (hp : (4 * m - 1).Prime) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * m ∧ r * s < max 4001 (m ^ 2 / 2) := by
  rcases Nat.lt_or_ge m 24 with h24 | h24
  · exact exists_block_4_23 m (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h24) hp
  rcases Nat.lt_or_ge m 44 with h44 | h44
  · exact exists_block_24_43 m h24 (Nat.lt_succ_iff.mp h44) hp
  rcases Nat.lt_or_ge m 64 with h64 | h64
  · exact exists_block_44_63 m h44 (Nat.lt_succ_iff.mp h64) hp
  rcases Nat.lt_or_ge m 84 with h84 | h84
  · exact exists_block_64_83 m h64 (Nat.lt_succ_iff.mp h84) hp
  rcases Nat.lt_or_ge m 104 with h104 | h104
  · exact exists_block_84_103 m h84 (Nat.lt_succ_iff.mp h104) hp
  rcases Nat.lt_or_ge m 124 with h124 | h124
  · exact exists_block_104_123 m h104 (Nat.lt_succ_iff.mp h124) hp
  rcases Nat.lt_or_ge m 144 with h144 | h144
  · exact exists_block_124_143 m h124 (Nat.lt_succ_iff.mp h144) hp
  rcases Nat.lt_or_ge m 164 with h164 | h164
  · exact exists_block_144_163 m h144 (Nat.lt_succ_iff.mp h164) hp
  rcases Nat.lt_or_ge m 184 with h184 | h184
  · exact exists_block_164_183 m h164 (Nat.lt_succ_iff.mp h184) hp
  exact exists_block_184_200 m h184 hN hp

def H1 : Prop :=
  ∀ m : ℕ, 4 ≤ m → m ≤ 200 → (4 * m - 1).Prime → ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * m ∧ r * s < max 4001 (m ^ 2 / 2)

def H2 : Prop :=
  ∀ m : ℕ, 200 < m → (4 * m - 1).Prime → ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * m ∧ r * s < max 4001 (m ^ 2 / 2)

theorem H1_holds : H1 := by
  intro m hm hN hp
  exact exists_of_range m (by omega) hN hp

theorem main : H1 → H2 → OMA.R_OeisA234809_conjecture_R1_H2_R2.H2 := by
  intro h1 h2 m hm hp
  rcases Nat.lt_or_ge 200 m with h | h
  · exact h2 m h hp
  · exact h1 m hm h hp

end OMA.R_OeisA234809_conjecture_R1_H2_R2_H2_R1
