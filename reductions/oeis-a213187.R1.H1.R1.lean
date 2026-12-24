import OMAReductions.R_oeis_a213187_R1
import Mathlib

/-
  Every n with 5 ≤ n ≤ 154 has a prime q > n with 2(n+1) - q prime and q < 2n - 1 whenever 4 ∣ q + 1.
  The leftover is every n > 154.
-/

namespace OMA.R_oeis_a213187_R1_H1_R1

private theorem exists_5 : ∃ q : ℕ, 5 < q ∧ q.Prime ∧ (2 * (5 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 5 - 1) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6 : ∃ q : ℕ, 6 < q ∧ q.Prime ∧ (2 * (6 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 6 - 1) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_7 : ∃ q : ℕ, 7 < q ∧ q.Prime ∧ (2 * (7 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 7 - 1) :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8 : ∃ q : ℕ, 8 < q ∧ q.Prime ∧ (2 * (8 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 8 - 1) :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9 : ∃ q : ℕ, 9 < q ∧ q.Prime ∧ (2 * (9 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 9 - 1) :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10 : ∃ q : ℕ, 10 < q ∧ q.Prime ∧ (2 * (10 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 10 - 1) :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_11 : ∃ q : ℕ, 11 < q ∧ q.Prime ∧ (2 * (11 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 11 - 1) :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_12 : ∃ q : ℕ, 12 < q ∧ q.Prime ∧ (2 * (12 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 12 - 1) :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_13 : ∃ q : ℕ, 13 < q ∧ q.Prime ∧ (2 * (13 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 13 - 1) :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_14 : ∃ q : ℕ, 14 < q ∧ q.Prime ∧ (2 * (14 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 14 - 1) :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_15 : ∃ q : ℕ, 15 < q ∧ q.Prime ∧ (2 * (15 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 15 - 1) :=
  ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16 : ∃ q : ℕ, 16 < q ∧ q.Prime ∧ (2 * (16 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 16 - 1) :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17 : ∃ q : ℕ, 17 < q ∧ q.Prime ∧ (2 * (17 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 17 - 1) :=
  ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18 : ∃ q : ℕ, 18 < q ∧ q.Prime ∧ (2 * (18 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 18 - 1) :=
  ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_19 : ∃ q : ℕ, 19 < q ∧ q.Prime ∧ (2 * (19 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 19 - 1) :=
  ⟨23, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20 : ∃ q : ℕ, 20 < q ∧ q.Prime ∧ (2 * (20 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 20 - 1) :=
  ⟨23, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_21 : ∃ q : ℕ, 21 < q ∧ q.Prime ∧ (2 * (21 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 21 - 1) :=
  ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_22 : ∃ q : ℕ, 22 < q ∧ q.Prime ∧ (2 * (22 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 22 - 1) :=
  ⟨23, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_23 : ∃ q : ℕ, 23 < q ∧ q.Prime ∧ (2 * (23 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 23 - 1) :=
  ⟨29, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_24 : ∃ q : ℕ, 24 < q ∧ q.Prime ∧ (2 * (24 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 24 - 1) :=
  ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_25 : ∃ q : ℕ, 25 < q ∧ q.Prime ∧ (2 * (25 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 25 - 1) :=
  ⟨29, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_26 : ∃ q : ℕ, 26 < q ∧ q.Prime ∧ (2 * (26 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 26 - 1) :=
  ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_27 : ∃ q : ℕ, 27 < q ∧ q.Prime ∧ (2 * (27 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 27 - 1) :=
  ⟨37, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_28 : ∃ q : ℕ, 28 < q ∧ q.Prime ∧ (2 * (28 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 28 - 1) :=
  ⟨29, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_29 : ∃ q : ℕ, 29 < q ∧ q.Prime ∧ (2 * (29 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 29 - 1) :=
  ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_30 : ∃ q : ℕ, 30 < q ∧ q.Prime ∧ (2 * (30 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 30 - 1) :=
  ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_31 : ∃ q : ℕ, 31 < q ∧ q.Prime ∧ (2 * (31 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 31 - 1) :=
  ⟨41, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_32 : ∃ q : ℕ, 32 < q ∧ q.Prime ∧ (2 * (32 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 32 - 1) :=
  ⟨37, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_33 : ∃ q : ℕ, 33 < q ∧ q.Prime ∧ (2 * (33 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 33 - 1) :=
  ⟨37, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_34 : ∃ q : ℕ, 34 < q ∧ q.Prime ∧ (2 * (34 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 34 - 1) :=
  ⟨41, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_35 : ∃ q : ℕ, 35 < q ∧ q.Prime ∧ (2 * (35 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 35 - 1) :=
  ⟨41, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_36 : ∃ q : ℕ, 36 < q ∧ q.Prime ∧ (2 * (36 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 36 - 1) :=
  ⟨37, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_37 : ∃ q : ℕ, 37 < q ∧ q.Prime ∧ (2 * (37 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 37 - 1) :=
  ⟨47, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_38 : ∃ q : ℕ, 38 < q ∧ q.Prime ∧ (2 * (38 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 38 - 1) :=
  ⟨41, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_39 : ∃ q : ℕ, 39 < q ∧ q.Prime ∧ (2 * (39 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 39 - 1) :=
  ⟨43, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40 : ∃ q : ℕ, 40 < q ∧ q.Prime ∧ (2 * (40 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 40 - 1) :=
  ⟨41, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_41 : ∃ q : ℕ, 41 < q ∧ q.Prime ∧ (2 * (41 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 41 - 1) :=
  ⟨43, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_42 : ∃ q : ℕ, 42 < q ∧ q.Prime ∧ (2 * (42 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 42 - 1) :=
  ⟨43, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_43 : ∃ q : ℕ, 43 < q ∧ q.Prime ∧ (2 * (43 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 43 - 1) :=
  ⟨47, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_44 : ∃ q : ℕ, 44 < q ∧ q.Prime ∧ (2 * (44 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 44 - 1) :=
  ⟨47, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_45 : ∃ q : ℕ, 45 < q ∧ q.Prime ∧ (2 * (45 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 45 - 1) :=
  ⟨61, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_46 : ∃ q : ℕ, 46 < q ∧ q.Prime ∧ (2 * (46 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 46 - 1) :=
  ⟨47, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_47 : ∃ q : ℕ, 47 < q ∧ q.Prime ∧ (2 * (47 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 47 - 1) :=
  ⟨53, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48 : ∃ q : ℕ, 48 < q ∧ q.Prime ∧ (2 * (48 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 48 - 1) :=
  ⟨61, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_49 : ∃ q : ℕ, 49 < q ∧ q.Prime ∧ (2 * (49 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 49 - 1) :=
  ⟨53, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50 : ∃ q : ℕ, 50 < q ∧ q.Prime ∧ (2 * (50 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 50 - 1) :=
  ⟨59, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_51 : ∃ q : ℕ, 51 < q ∧ q.Prime ∧ (2 * (51 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 51 - 1) :=
  ⟨61, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_52 : ∃ q : ℕ, 52 < q ∧ q.Prime ∧ (2 * (52 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 52 - 1) :=
  ⟨53, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_53 : ∃ q : ℕ, 53 < q ∧ q.Prime ∧ (2 * (53 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 53 - 1) :=
  ⟨61, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_54 : ∃ q : ℕ, 54 < q ∧ q.Prime ∧ (2 * (54 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 54 - 1) :=
  ⟨67, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_55 : ∃ q : ℕ, 55 < q ∧ q.Prime ∧ (2 * (55 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 55 - 1) :=
  ⟨59, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_56 : ∃ q : ℕ, 56 < q ∧ q.Prime ∧ (2 * (56 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 56 - 1) :=
  ⟨61, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_57 : ∃ q : ℕ, 57 < q ∧ q.Prime ∧ (2 * (57 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 57 - 1) :=
  ⟨73, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_58 : ∃ q : ℕ, 58 < q ∧ q.Prime ∧ (2 * (58 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 58 - 1) :=
  ⟨59, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_59 : ∃ q : ℕ, 59 < q ∧ q.Prime ∧ (2 * (59 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 59 - 1) :=
  ⟨61, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_60 : ∃ q : ℕ, 60 < q ∧ q.Prime ∧ (2 * (60 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 60 - 1) :=
  ⟨61, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_61 : ∃ q : ℕ, 61 < q ∧ q.Prime ∧ (2 * (61 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 61 - 1) :=
  ⟨71, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_62 : ∃ q : ℕ, 62 < q ∧ q.Prime ∧ (2 * (62 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 62 - 1) :=
  ⟨67, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_63 : ∃ q : ℕ, 63 < q ∧ q.Prime ∧ (2 * (63 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 63 - 1) :=
  ⟨67, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_64 : ∃ q : ℕ, 64 < q ∧ q.Prime ∧ (2 * (64 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 64 - 1) :=
  ⟨71, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65 : ∃ q : ℕ, 65 < q ∧ q.Prime ∧ (2 * (65 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 65 - 1) :=
  ⟨71, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_66 : ∃ q : ℕ, 66 < q ∧ q.Prime ∧ (2 * (66 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 66 - 1) :=
  ⟨67, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_67 : ∃ q : ℕ, 67 < q ∧ q.Prime ∧ (2 * (67 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 67 - 1) :=
  ⟨83, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_68 : ∃ q : ℕ, 68 < q ∧ q.Prime ∧ (2 * (68 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 68 - 1) :=
  ⟨71, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_69 : ∃ q : ℕ, 69 < q ∧ q.Prime ∧ (2 * (69 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 69 - 1) :=
  ⟨73, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_70 : ∃ q : ℕ, 70 < q ∧ q.Prime ∧ (2 * (70 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 70 - 1) :=
  ⟨71, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_71 : ∃ q : ℕ, 71 < q ∧ q.Prime ∧ (2 * (71 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 71 - 1) :=
  ⟨73, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_72 : ∃ q : ℕ, 72 < q ∧ q.Prime ∧ (2 * (72 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 72 - 1) :=
  ⟨73, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_73 : ∃ q : ℕ, 73 < q ∧ q.Prime ∧ (2 * (73 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 73 - 1) :=
  ⟨89, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_74 : ∃ q : ℕ, 74 < q ∧ q.Prime ∧ (2 * (74 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 74 - 1) :=
  ⟨79, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_75 : ∃ q : ℕ, 75 < q ∧ q.Prime ∧ (2 * (75 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 75 - 1) :=
  ⟨79, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_76 : ∃ q : ℕ, 76 < q ∧ q.Prime ∧ (2 * (76 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 76 - 1) :=
  ⟨83, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_77 : ∃ q : ℕ, 77 < q ∧ q.Prime ∧ (2 * (77 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 77 - 1) :=
  ⟨83, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_78 : ∃ q : ℕ, 78 < q ∧ q.Prime ∧ (2 * (78 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 78 - 1) :=
  ⟨79, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_79 : ∃ q : ℕ, 79 < q ∧ q.Prime ∧ (2 * (79 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 79 - 1) :=
  ⟨89, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80 : ∃ q : ℕ, 80 < q ∧ q.Prime ∧ (2 * (80 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 80 - 1) :=
  ⟨83, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_81 : ∃ q : ℕ, 81 < q ∧ q.Prime ∧ (2 * (81 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 81 - 1) :=
  ⟨97, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_82 : ∃ q : ℕ, 82 < q ∧ q.Prime ∧ (2 * (82 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 82 - 1) :=
  ⟨83, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_83 : ∃ q : ℕ, 83 < q ∧ q.Prime ∧ (2 * (83 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 83 - 1) :=
  ⟨89, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_84 : ∃ q : ℕ, 84 < q ∧ q.Prime ∧ (2 * (84 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 84 - 1) :=
  ⟨97, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_85 : ∃ q : ℕ, 85 < q ∧ q.Prime ∧ (2 * (85 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 85 - 1) :=
  ⟨89, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_86 : ∃ q : ℕ, 86 < q ∧ q.Prime ∧ (2 * (86 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 86 - 1) :=
  ⟨101, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_87 : ∃ q : ℕ, 87 < q ∧ q.Prime ∧ (2 * (87 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 87 - 1) :=
  ⟨97, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_88 : ∃ q : ℕ, 88 < q ∧ q.Prime ∧ (2 * (88 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 88 - 1) :=
  ⟨89, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_89 : ∃ q : ℕ, 89 < q ∧ q.Prime ∧ (2 * (89 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 89 - 1) :=
  ⟨97, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_90 : ∃ q : ℕ, 90 < q ∧ q.Prime ∧ (2 * (90 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 90 - 1) :=
  ⟨103, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_91 : ∃ q : ℕ, 91 < q ∧ q.Prime ∧ (2 * (91 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 91 - 1) :=
  ⟨101, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_92 : ∃ q : ℕ, 92 < q ∧ q.Prime ∧ (2 * (92 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 92 - 1) :=
  ⟨97, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_93 : ∃ q : ℕ, 93 < q ∧ q.Prime ∧ (2 * (93 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 93 - 1) :=
  ⟨109, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_94 : ∃ q : ℕ, 94 < q ∧ q.Prime ∧ (2 * (94 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 94 - 1) :=
  ⟨101, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_95 : ∃ q : ℕ, 95 < q ∧ q.Prime ∧ (2 * (95 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 95 - 1) :=
  ⟨103, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_96 : ∃ q : ℕ, 96 < q ∧ q.Prime ∧ (2 * (96 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 96 - 1) :=
  ⟨97, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_97 : ∃ q : ℕ, 97 < q ∧ q.Prime ∧ (2 * (97 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 97 - 1) :=
  ⟨107, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_98 : ∃ q : ℕ, 98 < q ∧ q.Prime ∧ (2 * (98 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 98 - 1) :=
  ⟨101, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_99 : ∃ q : ℕ, 99 < q ∧ q.Prime ∧ (2 * (99 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 99 - 1) :=
  ⟨103, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100 : ∃ q : ℕ, 100 < q ∧ q.Prime ∧ (2 * (100 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 100 - 1) :=
  ⟨101, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_101 : ∃ q : ℕ, 101 < q ∧ q.Prime ∧ (2 * (101 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 101 - 1) :=
  ⟨103, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_102 : ∃ q : ℕ, 102 < q ∧ q.Prime ∧ (2 * (102 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 102 - 1) :=
  ⟨103, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_103 : ∃ q : ℕ, 103 < q ∧ q.Prime ∧ (2 * (103 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 103 - 1) :=
  ⟨107, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_104 : ∃ q : ℕ, 104 < q ∧ q.Prime ∧ (2 * (104 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 104 - 1) :=
  ⟨107, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_105 : ∃ q : ℕ, 105 < q ∧ q.Prime ∧ (2 * (105 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 105 - 1) :=
  ⟨109, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_106 : ∃ q : ℕ, 106 < q ∧ q.Prime ∧ (2 * (106 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 106 - 1) :=
  ⟨107, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_107 : ∃ q : ℕ, 107 < q ∧ q.Prime ∧ (2 * (107 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 107 - 1) :=
  ⟨109, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_108 : ∃ q : ℕ, 108 < q ∧ q.Prime ∧ (2 * (108 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 108 - 1) :=
  ⟨109, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_109 : ∃ q : ℕ, 109 < q ∧ q.Prime ∧ (2 * (109 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 109 - 1) :=
  ⟨113, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_110 : ∃ q : ℕ, 110 < q ∧ q.Prime ∧ (2 * (110 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 110 - 1) :=
  ⟨113, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_111 : ∃ q : ℕ, 111 < q ∧ q.Prime ∧ (2 * (111 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 111 - 1) :=
  ⟨127, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_112 : ∃ q : ℕ, 112 < q ∧ q.Prime ∧ (2 * (112 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 112 - 1) :=
  ⟨113, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_113 : ∃ q : ℕ, 113 < q ∧ q.Prime ∧ (2 * (113 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 113 - 1) :=
  ⟨127, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_114 : ∃ q : ℕ, 114 < q ∧ q.Prime ∧ (2 * (114 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 114 - 1) :=
  ⟨127, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_115 : ∃ q : ℕ, 115 < q ∧ q.Prime ∧ (2 * (115 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 115 - 1) :=
  ⟨131, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_116 : ∃ q : ℕ, 116 < q ∧ q.Prime ∧ (2 * (116 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 116 - 1) :=
  ⟨127, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_117 : ∃ q : ℕ, 117 < q ∧ q.Prime ∧ (2 * (117 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 117 - 1) :=
  ⟨127, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_118 : ∃ q : ℕ, 118 < q ∧ q.Prime ∧ (2 * (118 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 118 - 1) :=
  ⟨131, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_119 : ∃ q : ℕ, 119 < q ∧ q.Prime ∧ (2 * (119 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 119 - 1) :=
  ⟨127, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_120 : ∃ q : ℕ, 120 < q ∧ q.Prime ∧ (2 * (120 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 120 - 1) :=
  ⟨139, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_121 : ∃ q : ℕ, 121 < q ∧ q.Prime ∧ (2 * (121 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 121 - 1) :=
  ⟨131, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_122 : ∃ q : ℕ, 122 < q ∧ q.Prime ∧ (2 * (122 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 122 - 1) :=
  ⟨137, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_123 : ∃ q : ℕ, 123 < q ∧ q.Prime ∧ (2 * (123 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 123 - 1) :=
  ⟨139, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_124 : ∃ q : ℕ, 124 < q ∧ q.Prime ∧ (2 * (124 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 124 - 1) :=
  ⟨137, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_125 : ∃ q : ℕ, 125 < q ∧ q.Prime ∧ (2 * (125 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 125 - 1) :=
  ⟨139, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_126 : ∃ q : ℕ, 126 < q ∧ q.Prime ∧ (2 * (126 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 126 - 1) :=
  ⟨127, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_127 : ∃ q : ℕ, 127 < q ∧ q.Prime ∧ (2 * (127 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 127 - 1) :=
  ⟨149, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_128 : ∃ q : ℕ, 128 < q ∧ q.Prime ∧ (2 * (128 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 128 - 1) :=
  ⟨131, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_129 : ∃ q : ℕ, 129 < q ∧ q.Prime ∧ (2 * (129 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 129 - 1) :=
  ⟨151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_130 : ∃ q : ℕ, 130 < q ∧ q.Prime ∧ (2 * (130 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 130 - 1) :=
  ⟨131, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_131 : ∃ q : ℕ, 131 < q ∧ q.Prime ∧ (2 * (131 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 131 - 1) :=
  ⟨137, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_132 : ∃ q : ℕ, 132 < q ∧ q.Prime ∧ (2 * (132 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 132 - 1) :=
  ⟨139, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_133 : ∃ q : ℕ, 133 < q ∧ q.Prime ∧ (2 * (133 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 133 - 1) :=
  ⟨137, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_134 : ∃ q : ℕ, 134 < q ∧ q.Prime ∧ (2 * (134 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 134 - 1) :=
  ⟨139, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_135 : ∃ q : ℕ, 135 < q ∧ q.Prime ∧ (2 * (135 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 135 - 1) :=
  ⟨163, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_136 : ∃ q : ℕ, 136 < q ∧ q.Prime ∧ (2 * (136 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 136 - 1) :=
  ⟨137, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_137 : ∃ q : ℕ, 137 < q ∧ q.Prime ∧ (2 * (137 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 137 - 1) :=
  ⟨139, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_138 : ∃ q : ℕ, 138 < q ∧ q.Prime ∧ (2 * (138 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 138 - 1) :=
  ⟨139, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_139 : ∃ q : ℕ, 139 < q ∧ q.Prime ∧ (2 * (139 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 139 - 1) :=
  ⟨149, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_140 : ∃ q : ℕ, 140 < q ∧ q.Prime ∧ (2 * (140 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 140 - 1) :=
  ⟨151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_141 : ∃ q : ℕ, 141 < q ∧ q.Prime ∧ (2 * (141 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 141 - 1) :=
  ⟨157, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_142 : ∃ q : ℕ, 142 < q ∧ q.Prime ∧ (2 * (142 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 142 - 1) :=
  ⟨149, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_143 : ∃ q : ℕ, 143 < q ∧ q.Prime ∧ (2 * (143 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 143 - 1) :=
  ⟨149, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_144 : ∃ q : ℕ, 144 < q ∧ q.Prime ∧ (2 * (144 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 144 - 1) :=
  ⟨151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_145 : ∃ q : ℕ, 145 < q ∧ q.Prime ∧ (2 * (145 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 145 - 1) :=
  ⟨179, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_146 : ∃ q : ℕ, 146 < q ∧ q.Prime ∧ (2 * (146 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 146 - 1) :=
  ⟨157, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_147 : ∃ q : ℕ, 147 < q ∧ q.Prime ∧ (2 * (147 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 147 - 1) :=
  ⟨157, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_148 : ∃ q : ℕ, 148 < q ∧ q.Prime ∧ (2 * (148 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 148 - 1) :=
  ⟨149, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_149 : ∃ q : ℕ, 149 < q ∧ q.Prime ∧ (2 * (149 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 149 - 1) :=
  ⟨151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_150 : ∃ q : ℕ, 150 < q ∧ q.Prime ∧ (2 * (150 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 150 - 1) :=
  ⟨151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_151 : ∃ q : ℕ, 151 < q ∧ q.Prime ∧ (2 * (151 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 151 - 1) :=
  ⟨167, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_152 : ∃ q : ℕ, 152 < q ∧ q.Prime ∧ (2 * (152 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 152 - 1) :=
  ⟨157, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_153 : ∃ q : ℕ, 153 < q ∧ q.Prime ∧ (2 * (153 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 153 - 1) :=
  ⟨157, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_154 : ∃ q : ℕ, 154 < q ∧ q.Prime ∧ (2 * (154 + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * 154 - 1) :=
  ⟨173, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_5_24 (n : ℕ) (hlo : 5 ≤ n) (hhi : n ≤ 24) :
    ∃ q : ℕ, n < q ∧ q.Prime ∧ (2 * (n + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * n - 1) := by
  interval_cases n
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
  · exact exists_22
  · exact exists_23
  · exact exists_24
private theorem exists_block_25_44 (n : ℕ) (hlo : 25 ≤ n) (hhi : n ≤ 44) :
    ∃ q : ℕ, n < q ∧ q.Prime ∧ (2 * (n + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * n - 1) := by
  interval_cases n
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
  · exact exists_42
  · exact exists_43
  · exact exists_44
private theorem exists_block_45_64 (n : ℕ) (hlo : 45 ≤ n) (hhi : n ≤ 64) :
    ∃ q : ℕ, n < q ∧ q.Prime ∧ (2 * (n + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * n - 1) := by
  interval_cases n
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
  · exact exists_62
  · exact exists_63
  · exact exists_64
private theorem exists_block_65_84 (n : ℕ) (hlo : 65 ≤ n) (hhi : n ≤ 84) :
    ∃ q : ℕ, n < q ∧ q.Prime ∧ (2 * (n + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * n - 1) := by
  interval_cases n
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
  · exact exists_82
  · exact exists_83
  · exact exists_84
private theorem exists_block_85_104 (n : ℕ) (hlo : 85 ≤ n) (hhi : n ≤ 104) :
    ∃ q : ℕ, n < q ∧ q.Prime ∧ (2 * (n + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * n - 1) := by
  interval_cases n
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
  · exact exists_102
  · exact exists_103
  · exact exists_104
private theorem exists_block_105_124 (n : ℕ) (hlo : 105 ≤ n) (hhi : n ≤ 124) :
    ∃ q : ℕ, n < q ∧ q.Prime ∧ (2 * (n + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * n - 1) := by
  interval_cases n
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
  · exact exists_122
  · exact exists_123
  · exact exists_124
private theorem exists_block_125_144 (n : ℕ) (hlo : 125 ≤ n) (hhi : n ≤ 144) :
    ∃ q : ℕ, n < q ∧ q.Prime ∧ (2 * (n + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * n - 1) := by
  interval_cases n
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
  · exact exists_142
  · exact exists_143
  · exact exists_144
private theorem exists_block_145_154 (n : ℕ) (hlo : 145 ≤ n) (hhi : n ≤ 154) :
    ∃ q : ℕ, n < q ∧ q.Prime ∧ (2 * (n + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * n - 1) := by
  interval_cases n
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

private theorem exists_of_range (n : ℕ) (hn : 4 < n) (hN : n ≤ 154) :
    ∃ q : ℕ, n < q ∧ q.Prime ∧ (2 * (n + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * n - 1) := by
  rcases Nat.lt_or_ge n 25 with h25 | h25
  · exact exists_block_5_24 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h25)
  rcases Nat.lt_or_ge n 45 with h45 | h45
  · exact exists_block_25_44 n h25 (Nat.lt_succ_iff.mp h45)
  rcases Nat.lt_or_ge n 65 with h65 | h65
  · exact exists_block_45_64 n h45 (Nat.lt_succ_iff.mp h65)
  rcases Nat.lt_or_ge n 85 with h85 | h85
  · exact exists_block_65_84 n h65 (Nat.lt_succ_iff.mp h85)
  rcases Nat.lt_or_ge n 105 with h105 | h105
  · exact exists_block_85_104 n h85 (Nat.lt_succ_iff.mp h105)
  rcases Nat.lt_or_ge n 125 with h125 | h125
  · exact exists_block_105_124 n h105 (Nat.lt_succ_iff.mp h125)
  rcases Nat.lt_or_ge n 145 with h145 | h145
  · exact exists_block_125_144 n h125 (Nat.lt_succ_iff.mp h145)
  exact exists_block_145_154 n h145 hN

def H1 : Prop :=
  ∀ n : ℕ, 5 ≤ n → n ≤ 154 → ∃ q : ℕ, n < q ∧ q.Prime ∧ (2 * (n + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * n - 1)

def H2 : Prop :=
  ∀ n : ℕ, 154 < n → ∃ q : ℕ, n < q ∧ q.Prime ∧ (2 * (n + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * n - 1)

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a213187_R1.H1 := by
  intro h1 h2 n hl
  rcases Nat.lt_or_ge 154 n with h | h
  · exact h2 n h
  · exact h1 n hl h

end OMA.R_oeis_a213187_R1_H1_R1
