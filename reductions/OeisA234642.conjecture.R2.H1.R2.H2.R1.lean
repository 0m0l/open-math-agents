import OMAReductions.R_OeisA234642_conjecture_R2_H1_R2
import Mathlib

/-
  Every prime r with 13 ≤ r ≤ 200 has a shift d with d + 3 and r - d prime.
  The leftover is every prime r > 200.
-/

namespace OMA.R_OeisA234642_conjecture_R2_H1_R2_H2_R1

private theorem exists_13 (_ : Nat.Prime 13) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 13 ∧ (d + 3).Prime ∧ (13 - d).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_14 (hr : Nat.Prime 14) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 14 ∧ (d + 3).Prime ∧ (14 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_15 (hr : Nat.Prime 15) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 15 ∧ (d + 3).Prime ∧ (15 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_16 (hr : Nat.Prime 16) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 16 ∧ (d + 3).Prime ∧ (16 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_17 (_ : Nat.Prime 17) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 17 ∧ (d + 3).Prime ∧ (17 - d).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18 (hr : Nat.Prime 18) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 18 ∧ (d + 3).Prime ∧ (18 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_19 (_ : Nat.Prime 19) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 19 ∧ (d + 3).Prime ∧ (19 - d).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20 (hr : Nat.Prime 20) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 20 ∧ (d + 3).Prime ∧ (20 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_21 (hr : Nat.Prime 21) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 21 ∧ (d + 3).Prime ∧ (21 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_22 (hr : Nat.Prime 22) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 22 ∧ (d + 3).Prime ∧ (22 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_23 (_ : Nat.Prime 23) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 23 ∧ (d + 3).Prime ∧ (23 - d).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_24 (hr : Nat.Prime 24) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 24 ∧ (d + 3).Prime ∧ (24 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_25 (hr : Nat.Prime 25) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 25 ∧ (d + 3).Prime ∧ (25 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_26 (hr : Nat.Prime 26) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 26 ∧ (d + 3).Prime ∧ (26 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_27 (hr : Nat.Prime 27) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 27 ∧ (d + 3).Prime ∧ (27 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_28 (hr : Nat.Prime 28) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 28 ∧ (d + 3).Prime ∧ (28 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_29 (_ : Nat.Prime 29) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 29 ∧ (d + 3).Prime ∧ (29 - d).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_30 (hr : Nat.Prime 30) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 30 ∧ (d + 3).Prime ∧ (30 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_31 (_ : Nat.Prime 31) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 31 ∧ (d + 3).Prime ∧ (31 - d).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_32 (hr : Nat.Prime 32) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 32 ∧ (d + 3).Prime ∧ (32 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_33 (hr : Nat.Prime 33) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 33 ∧ (d + 3).Prime ∧ (33 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_34 (hr : Nat.Prime 34) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 34 ∧ (d + 3).Prime ∧ (34 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_35 (hr : Nat.Prime 35) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 35 ∧ (d + 3).Prime ∧ (35 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_36 (hr : Nat.Prime 36) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 36 ∧ (d + 3).Prime ∧ (36 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_37 (_ : Nat.Prime 37) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 37 ∧ (d + 3).Prime ∧ (37 - d).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_38 (hr : Nat.Prime 38) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 38 ∧ (d + 3).Prime ∧ (38 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_39 (hr : Nat.Prime 39) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 39 ∧ (d + 3).Prime ∧ (39 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_40 (hr : Nat.Prime 40) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 40 ∧ (d + 3).Prime ∧ (40 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_41 (_ : Nat.Prime 41) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 41 ∧ (d + 3).Prime ∧ (41 - d).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_42 (hr : Nat.Prime 42) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 42 ∧ (d + 3).Prime ∧ (42 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_43 (_ : Nat.Prime 43) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 43 ∧ (d + 3).Prime ∧ (43 - d).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_44 (hr : Nat.Prime 44) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 44 ∧ (d + 3).Prime ∧ (44 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_45 (hr : Nat.Prime 45) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 45 ∧ (d + 3).Prime ∧ (45 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_46 (hr : Nat.Prime 46) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 46 ∧ (d + 3).Prime ∧ (46 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_47 (_ : Nat.Prime 47) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 47 ∧ (d + 3).Prime ∧ (47 - d).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48 (hr : Nat.Prime 48) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 48 ∧ (d + 3).Prime ∧ (48 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_49 (hr : Nat.Prime 49) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 49 ∧ (d + 3).Prime ∧ (49 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_50 (hr : Nat.Prime 50) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 50 ∧ (d + 3).Prime ∧ (50 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_51 (hr : Nat.Prime 51) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 51 ∧ (d + 3).Prime ∧ (51 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_52 (hr : Nat.Prime 52) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 52 ∧ (d + 3).Prime ∧ (52 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_53 (_ : Nat.Prime 53) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 53 ∧ (d + 3).Prime ∧ (53 - d).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_54 (hr : Nat.Prime 54) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 54 ∧ (d + 3).Prime ∧ (54 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_55 (hr : Nat.Prime 55) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 55 ∧ (d + 3).Prime ∧ (55 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_56 (hr : Nat.Prime 56) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 56 ∧ (d + 3).Prime ∧ (56 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_57 (hr : Nat.Prime 57) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 57 ∧ (d + 3).Prime ∧ (57 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_58 (hr : Nat.Prime 58) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 58 ∧ (d + 3).Prime ∧ (58 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_59 (_ : Nat.Prime 59) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 59 ∧ (d + 3).Prime ∧ (59 - d).Prime :=
  ⟨16, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_60 (hr : Nat.Prime 60) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 60 ∧ (d + 3).Prime ∧ (60 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_61 (_ : Nat.Prime 61) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 61 ∧ (d + 3).Prime ∧ (61 - d).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_62 (hr : Nat.Prime 62) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 62 ∧ (d + 3).Prime ∧ (62 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_63 (hr : Nat.Prime 63) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 63 ∧ (d + 3).Prime ∧ (63 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_64 (hr : Nat.Prime 64) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 64 ∧ (d + 3).Prime ∧ (64 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_65 (hr : Nat.Prime 65) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 65 ∧ (d + 3).Prime ∧ (65 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_66 (hr : Nat.Prime 66) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 66 ∧ (d + 3).Prime ∧ (66 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_67 (_ : Nat.Prime 67) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 67 ∧ (d + 3).Prime ∧ (67 - d).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_68 (hr : Nat.Prime 68) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 68 ∧ (d + 3).Prime ∧ (68 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_69 (hr : Nat.Prime 69) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 69 ∧ (d + 3).Prime ∧ (69 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_70 (hr : Nat.Prime 70) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 70 ∧ (d + 3).Prime ∧ (70 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_71 (_ : Nat.Prime 71) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 71 ∧ (d + 3).Prime ∧ (71 - d).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_72 (hr : Nat.Prime 72) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 72 ∧ (d + 3).Prime ∧ (72 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_73 (_ : Nat.Prime 73) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 73 ∧ (d + 3).Prime ∧ (73 - d).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_74 (hr : Nat.Prime 74) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 74 ∧ (d + 3).Prime ∧ (74 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_75 (hr : Nat.Prime 75) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 75 ∧ (d + 3).Prime ∧ (75 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_76 (hr : Nat.Prime 76) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 76 ∧ (d + 3).Prime ∧ (76 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_77 (hr : Nat.Prime 77) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 77 ∧ (d + 3).Prime ∧ (77 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_78 (hr : Nat.Prime 78) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 78 ∧ (d + 3).Prime ∧ (78 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_79 (_ : Nat.Prime 79) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 79 ∧ (d + 3).Prime ∧ (79 - d).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80 (hr : Nat.Prime 80) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 80 ∧ (d + 3).Prime ∧ (80 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_81 (hr : Nat.Prime 81) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 81 ∧ (d + 3).Prime ∧ (81 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_82 (hr : Nat.Prime 82) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 82 ∧ (d + 3).Prime ∧ (82 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_83 (_ : Nat.Prime 83) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 83 ∧ (d + 3).Prime ∧ (83 - d).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_84 (hr : Nat.Prime 84) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 84 ∧ (d + 3).Prime ∧ (84 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_85 (hr : Nat.Prime 85) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 85 ∧ (d + 3).Prime ∧ (85 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_86 (hr : Nat.Prime 86) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 86 ∧ (d + 3).Prime ∧ (86 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_87 (hr : Nat.Prime 87) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 87 ∧ (d + 3).Prime ∧ (87 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_88 (hr : Nat.Prime 88) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 88 ∧ (d + 3).Prime ∧ (88 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_89 (_ : Nat.Prime 89) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 89 ∧ (d + 3).Prime ∧ (89 - d).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_90 (hr : Nat.Prime 90) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 90 ∧ (d + 3).Prime ∧ (90 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_91 (hr : Nat.Prime 91) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 91 ∧ (d + 3).Prime ∧ (91 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_92 (hr : Nat.Prime 92) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 92 ∧ (d + 3).Prime ∧ (92 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_93 (hr : Nat.Prime 93) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 93 ∧ (d + 3).Prime ∧ (93 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_94 (hr : Nat.Prime 94) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 94 ∧ (d + 3).Prime ∧ (94 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_95 (hr : Nat.Prime 95) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 95 ∧ (d + 3).Prime ∧ (95 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_96 (hr : Nat.Prime 96) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 96 ∧ (d + 3).Prime ∧ (96 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_97 (_ : Nat.Prime 97) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 97 ∧ (d + 3).Prime ∧ (97 - d).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_98 (hr : Nat.Prime 98) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 98 ∧ (d + 3).Prime ∧ (98 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_99 (hr : Nat.Prime 99) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 99 ∧ (d + 3).Prime ∧ (99 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_100 (hr : Nat.Prime 100) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 100 ∧ (d + 3).Prime ∧ (100 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_101 (_ : Nat.Prime 101) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 101 ∧ (d + 3).Prime ∧ (101 - d).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_102 (hr : Nat.Prime 102) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 102 ∧ (d + 3).Prime ∧ (102 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_103 (_ : Nat.Prime 103) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 103 ∧ (d + 3).Prime ∧ (103 - d).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_104 (hr : Nat.Prime 104) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 104 ∧ (d + 3).Prime ∧ (104 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_105 (hr : Nat.Prime 105) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 105 ∧ (d + 3).Prime ∧ (105 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_106 (hr : Nat.Prime 106) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 106 ∧ (d + 3).Prime ∧ (106 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_107 (_ : Nat.Prime 107) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 107 ∧ (d + 3).Prime ∧ (107 - d).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_108 (hr : Nat.Prime 108) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 108 ∧ (d + 3).Prime ∧ (108 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_109 (_ : Nat.Prime 109) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 109 ∧ (d + 3).Prime ∧ (109 - d).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_110 (hr : Nat.Prime 110) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 110 ∧ (d + 3).Prime ∧ (110 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_111 (hr : Nat.Prime 111) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 111 ∧ (d + 3).Prime ∧ (111 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_112 (hr : Nat.Prime 112) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 112 ∧ (d + 3).Prime ∧ (112 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_113 (_ : Nat.Prime 113) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 113 ∧ (d + 3).Prime ∧ (113 - d).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_114 (hr : Nat.Prime 114) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 114 ∧ (d + 3).Prime ∧ (114 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_115 (hr : Nat.Prime 115) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 115 ∧ (d + 3).Prime ∧ (115 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_116 (hr : Nat.Prime 116) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 116 ∧ (d + 3).Prime ∧ (116 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_117 (hr : Nat.Prime 117) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 117 ∧ (d + 3).Prime ∧ (117 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_118 (hr : Nat.Prime 118) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 118 ∧ (d + 3).Prime ∧ (118 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_119 (hr : Nat.Prime 119) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 119 ∧ (d + 3).Prime ∧ (119 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_120 (hr : Nat.Prime 120) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 120 ∧ (d + 3).Prime ∧ (120 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_121 (hr : Nat.Prime 121) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 121 ∧ (d + 3).Prime ∧ (121 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_122 (hr : Nat.Prime 122) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 122 ∧ (d + 3).Prime ∧ (122 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_123 (hr : Nat.Prime 123) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 123 ∧ (d + 3).Prime ∧ (123 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_124 (hr : Nat.Prime 124) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 124 ∧ (d + 3).Prime ∧ (124 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_125 (hr : Nat.Prime 125) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 125 ∧ (d + 3).Prime ∧ (125 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_126 (hr : Nat.Prime 126) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 126 ∧ (d + 3).Prime ∧ (126 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_127 (_ : Nat.Prime 127) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 127 ∧ (d + 3).Prime ∧ (127 - d).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_128 (hr : Nat.Prime 128) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 128 ∧ (d + 3).Prime ∧ (128 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_129 (hr : Nat.Prime 129) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 129 ∧ (d + 3).Prime ∧ (129 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_130 (hr : Nat.Prime 130) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 130 ∧ (d + 3).Prime ∧ (130 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_131 (_ : Nat.Prime 131) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 131 ∧ (d + 3).Prime ∧ (131 - d).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_132 (hr : Nat.Prime 132) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 132 ∧ (d + 3).Prime ∧ (132 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_133 (hr : Nat.Prime 133) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 133 ∧ (d + 3).Prime ∧ (133 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_134 (hr : Nat.Prime 134) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 134 ∧ (d + 3).Prime ∧ (134 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_135 (hr : Nat.Prime 135) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 135 ∧ (d + 3).Prime ∧ (135 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_136 (hr : Nat.Prime 136) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 136 ∧ (d + 3).Prime ∧ (136 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_137 (_ : Nat.Prime 137) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 137 ∧ (d + 3).Prime ∧ (137 - d).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_138 (hr : Nat.Prime 138) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 138 ∧ (d + 3).Prime ∧ (138 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_139 (_ : Nat.Prime 139) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 139 ∧ (d + 3).Prime ∧ (139 - d).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_140 (hr : Nat.Prime 140) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 140 ∧ (d + 3).Prime ∧ (140 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_141 (hr : Nat.Prime 141) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 141 ∧ (d + 3).Prime ∧ (141 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_142 (hr : Nat.Prime 142) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 142 ∧ (d + 3).Prime ∧ (142 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_143 (hr : Nat.Prime 143) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 143 ∧ (d + 3).Prime ∧ (143 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_144 (hr : Nat.Prime 144) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 144 ∧ (d + 3).Prime ∧ (144 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_145 (hr : Nat.Prime 145) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 145 ∧ (d + 3).Prime ∧ (145 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_146 (hr : Nat.Prime 146) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 146 ∧ (d + 3).Prime ∧ (146 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_147 (hr : Nat.Prime 147) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 147 ∧ (d + 3).Prime ∧ (147 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_148 (hr : Nat.Prime 148) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 148 ∧ (d + 3).Prime ∧ (148 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_149 (_ : Nat.Prime 149) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 149 ∧ (d + 3).Prime ∧ (149 - d).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_150 (hr : Nat.Prime 150) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 150 ∧ (d + 3).Prime ∧ (150 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_151 (_ : Nat.Prime 151) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 151 ∧ (d + 3).Prime ∧ (151 - d).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_152 (hr : Nat.Prime 152) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 152 ∧ (d + 3).Prime ∧ (152 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_153 (hr : Nat.Prime 153) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 153 ∧ (d + 3).Prime ∧ (153 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_154 (hr : Nat.Prime 154) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 154 ∧ (d + 3).Prime ∧ (154 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_155 (hr : Nat.Prime 155) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 155 ∧ (d + 3).Prime ∧ (155 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_156 (hr : Nat.Prime 156) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 156 ∧ (d + 3).Prime ∧ (156 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_157 (_ : Nat.Prime 157) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 157 ∧ (d + 3).Prime ∧ (157 - d).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_158 (hr : Nat.Prime 158) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 158 ∧ (d + 3).Prime ∧ (158 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_159 (hr : Nat.Prime 159) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 159 ∧ (d + 3).Prime ∧ (159 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_160 (hr : Nat.Prime 160) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 160 ∧ (d + 3).Prime ∧ (160 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_161 (hr : Nat.Prime 161) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 161 ∧ (d + 3).Prime ∧ (161 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_162 (hr : Nat.Prime 162) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 162 ∧ (d + 3).Prime ∧ (162 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_163 (_ : Nat.Prime 163) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 163 ∧ (d + 3).Prime ∧ (163 - d).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_164 (hr : Nat.Prime 164) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 164 ∧ (d + 3).Prime ∧ (164 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_165 (hr : Nat.Prime 165) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 165 ∧ (d + 3).Prime ∧ (165 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_166 (hr : Nat.Prime 166) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 166 ∧ (d + 3).Prime ∧ (166 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_167 (_ : Nat.Prime 167) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 167 ∧ (d + 3).Prime ∧ (167 - d).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_168 (hr : Nat.Prime 168) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 168 ∧ (d + 3).Prime ∧ (168 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_169 (hr : Nat.Prime 169) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 169 ∧ (d + 3).Prime ∧ (169 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_170 (hr : Nat.Prime 170) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 170 ∧ (d + 3).Prime ∧ (170 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_171 (hr : Nat.Prime 171) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 171 ∧ (d + 3).Prime ∧ (171 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_172 (hr : Nat.Prime 172) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 172 ∧ (d + 3).Prime ∧ (172 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_173 (_ : Nat.Prime 173) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 173 ∧ (d + 3).Prime ∧ (173 - d).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_174 (hr : Nat.Prime 174) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 174 ∧ (d + 3).Prime ∧ (174 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_175 (hr : Nat.Prime 175) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 175 ∧ (d + 3).Prime ∧ (175 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_176 (hr : Nat.Prime 176) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 176 ∧ (d + 3).Prime ∧ (176 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_177 (hr : Nat.Prime 177) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 177 ∧ (d + 3).Prime ∧ (177 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_178 (hr : Nat.Prime 178) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 178 ∧ (d + 3).Prime ∧ (178 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_179 (_ : Nat.Prime 179) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 179 ∧ (d + 3).Prime ∧ (179 - d).Prime :=
  ⟨16, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_180 (hr : Nat.Prime 180) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 180 ∧ (d + 3).Prime ∧ (180 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_181 (_ : Nat.Prime 181) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 181 ∧ (d + 3).Prime ∧ (181 - d).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_182 (hr : Nat.Prime 182) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 182 ∧ (d + 3).Prime ∧ (182 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_183 (hr : Nat.Prime 183) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 183 ∧ (d + 3).Prime ∧ (183 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_184 (hr : Nat.Prime 184) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 184 ∧ (d + 3).Prime ∧ (184 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_185 (hr : Nat.Prime 185) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 185 ∧ (d + 3).Prime ∧ (185 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_186 (hr : Nat.Prime 186) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 186 ∧ (d + 3).Prime ∧ (186 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_187 (hr : Nat.Prime 187) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 187 ∧ (d + 3).Prime ∧ (187 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_188 (hr : Nat.Prime 188) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 188 ∧ (d + 3).Prime ∧ (188 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_189 (hr : Nat.Prime 189) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 189 ∧ (d + 3).Prime ∧ (189 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_190 (hr : Nat.Prime 190) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 190 ∧ (d + 3).Prime ∧ (190 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_191 (_ : Nat.Prime 191) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 191 ∧ (d + 3).Prime ∧ (191 - d).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_192 (hr : Nat.Prime 192) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 192 ∧ (d + 3).Prime ∧ (192 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_193 (_ : Nat.Prime 193) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 193 ∧ (d + 3).Prime ∧ (193 - d).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_194 (hr : Nat.Prime 194) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 194 ∧ (d + 3).Prime ∧ (194 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_195 (hr : Nat.Prime 195) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 195 ∧ (d + 3).Prime ∧ (195 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_196 (hr : Nat.Prime 196) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 196 ∧ (d + 3).Prime ∧ (196 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_197 (_ : Nat.Prime 197) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 197 ∧ (d + 3).Prime ∧ (197 - d).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_198 (hr : Nat.Prime 198) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 198 ∧ (d + 3).Prime ∧ (198 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_199 (_ : Nat.Prime 199) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 199 ∧ (d + 3).Prime ∧ (199 - d).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_200 (hr : Nat.Prime 200) : ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ 200 ∧ (d + 3).Prime ∧ (200 - d).Prime :=
  absurd hr (by norm_num)
private theorem exists_block_13_32 (r : ℕ) (hlo : 13 ≤ r) (hhi : r ≤ 32) (hr : r.Prime) :
    ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ r ∧ (d + 3).Prime ∧ (r - d).Prime := by
  interval_cases r
  · exact exists_13 hr
  · exact exists_14 hr
  · exact exists_15 hr
  · exact exists_16 hr
  · exact exists_17 hr
  · exact exists_18 hr
  · exact exists_19 hr
  · exact exists_20 hr
  · exact exists_21 hr
  · exact exists_22 hr
  · exact exists_23 hr
  · exact exists_24 hr
  · exact exists_25 hr
  · exact exists_26 hr
  · exact exists_27 hr
  · exact exists_28 hr
  · exact exists_29 hr
  · exact exists_30 hr
  · exact exists_31 hr
  · exact exists_32 hr
private theorem exists_block_33_52 (r : ℕ) (hlo : 33 ≤ r) (hhi : r ≤ 52) (hr : r.Prime) :
    ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ r ∧ (d + 3).Prime ∧ (r - d).Prime := by
  interval_cases r
  · exact exists_33 hr
  · exact exists_34 hr
  · exact exists_35 hr
  · exact exists_36 hr
  · exact exists_37 hr
  · exact exists_38 hr
  · exact exists_39 hr
  · exact exists_40 hr
  · exact exists_41 hr
  · exact exists_42 hr
  · exact exists_43 hr
  · exact exists_44 hr
  · exact exists_45 hr
  · exact exists_46 hr
  · exact exists_47 hr
  · exact exists_48 hr
  · exact exists_49 hr
  · exact exists_50 hr
  · exact exists_51 hr
  · exact exists_52 hr
private theorem exists_block_53_72 (r : ℕ) (hlo : 53 ≤ r) (hhi : r ≤ 72) (hr : r.Prime) :
    ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ r ∧ (d + 3).Prime ∧ (r - d).Prime := by
  interval_cases r
  · exact exists_53 hr
  · exact exists_54 hr
  · exact exists_55 hr
  · exact exists_56 hr
  · exact exists_57 hr
  · exact exists_58 hr
  · exact exists_59 hr
  · exact exists_60 hr
  · exact exists_61 hr
  · exact exists_62 hr
  · exact exists_63 hr
  · exact exists_64 hr
  · exact exists_65 hr
  · exact exists_66 hr
  · exact exists_67 hr
  · exact exists_68 hr
  · exact exists_69 hr
  · exact exists_70 hr
  · exact exists_71 hr
  · exact exists_72 hr
private theorem exists_block_73_92 (r : ℕ) (hlo : 73 ≤ r) (hhi : r ≤ 92) (hr : r.Prime) :
    ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ r ∧ (d + 3).Prime ∧ (r - d).Prime := by
  interval_cases r
  · exact exists_73 hr
  · exact exists_74 hr
  · exact exists_75 hr
  · exact exists_76 hr
  · exact exists_77 hr
  · exact exists_78 hr
  · exact exists_79 hr
  · exact exists_80 hr
  · exact exists_81 hr
  · exact exists_82 hr
  · exact exists_83 hr
  · exact exists_84 hr
  · exact exists_85 hr
  · exact exists_86 hr
  · exact exists_87 hr
  · exact exists_88 hr
  · exact exists_89 hr
  · exact exists_90 hr
  · exact exists_91 hr
  · exact exists_92 hr
private theorem exists_block_93_112 (r : ℕ) (hlo : 93 ≤ r) (hhi : r ≤ 112) (hr : r.Prime) :
    ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ r ∧ (d + 3).Prime ∧ (r - d).Prime := by
  interval_cases r
  · exact exists_93 hr
  · exact exists_94 hr
  · exact exists_95 hr
  · exact exists_96 hr
  · exact exists_97 hr
  · exact exists_98 hr
  · exact exists_99 hr
  · exact exists_100 hr
  · exact exists_101 hr
  · exact exists_102 hr
  · exact exists_103 hr
  · exact exists_104 hr
  · exact exists_105 hr
  · exact exists_106 hr
  · exact exists_107 hr
  · exact exists_108 hr
  · exact exists_109 hr
  · exact exists_110 hr
  · exact exists_111 hr
  · exact exists_112 hr
private theorem exists_block_113_132 (r : ℕ) (hlo : 113 ≤ r) (hhi : r ≤ 132) (hr : r.Prime) :
    ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ r ∧ (d + 3).Prime ∧ (r - d).Prime := by
  interval_cases r
  · exact exists_113 hr
  · exact exists_114 hr
  · exact exists_115 hr
  · exact exists_116 hr
  · exact exists_117 hr
  · exact exists_118 hr
  · exact exists_119 hr
  · exact exists_120 hr
  · exact exists_121 hr
  · exact exists_122 hr
  · exact exists_123 hr
  · exact exists_124 hr
  · exact exists_125 hr
  · exact exists_126 hr
  · exact exists_127 hr
  · exact exists_128 hr
  · exact exists_129 hr
  · exact exists_130 hr
  · exact exists_131 hr
  · exact exists_132 hr
private theorem exists_block_133_152 (r : ℕ) (hlo : 133 ≤ r) (hhi : r ≤ 152) (hr : r.Prime) :
    ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ r ∧ (d + 3).Prime ∧ (r - d).Prime := by
  interval_cases r
  · exact exists_133 hr
  · exact exists_134 hr
  · exact exists_135 hr
  · exact exists_136 hr
  · exact exists_137 hr
  · exact exists_138 hr
  · exact exists_139 hr
  · exact exists_140 hr
  · exact exists_141 hr
  · exact exists_142 hr
  · exact exists_143 hr
  · exact exists_144 hr
  · exact exists_145 hr
  · exact exists_146 hr
  · exact exists_147 hr
  · exact exists_148 hr
  · exact exists_149 hr
  · exact exists_150 hr
  · exact exists_151 hr
  · exact exists_152 hr
private theorem exists_block_153_172 (r : ℕ) (hlo : 153 ≤ r) (hhi : r ≤ 172) (hr : r.Prime) :
    ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ r ∧ (d + 3).Prime ∧ (r - d).Prime := by
  interval_cases r
  · exact exists_153 hr
  · exact exists_154 hr
  · exact exists_155 hr
  · exact exists_156 hr
  · exact exists_157 hr
  · exact exists_158 hr
  · exact exists_159 hr
  · exact exists_160 hr
  · exact exists_161 hr
  · exact exists_162 hr
  · exact exists_163 hr
  · exact exists_164 hr
  · exact exists_165 hr
  · exact exists_166 hr
  · exact exists_167 hr
  · exact exists_168 hr
  · exact exists_169 hr
  · exact exists_170 hr
  · exact exists_171 hr
  · exact exists_172 hr
private theorem exists_block_173_192 (r : ℕ) (hlo : 173 ≤ r) (hhi : r ≤ 192) (hr : r.Prime) :
    ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ r ∧ (d + 3).Prime ∧ (r - d).Prime := by
  interval_cases r
  · exact exists_173 hr
  · exact exists_174 hr
  · exact exists_175 hr
  · exact exists_176 hr
  · exact exists_177 hr
  · exact exists_178 hr
  · exact exists_179 hr
  · exact exists_180 hr
  · exact exists_181 hr
  · exact exists_182 hr
  · exact exists_183 hr
  · exact exists_184 hr
  · exact exists_185 hr
  · exact exists_186 hr
  · exact exists_187 hr
  · exact exists_188 hr
  · exact exists_189 hr
  · exact exists_190 hr
  · exact exists_191 hr
  · exact exists_192 hr
private theorem exists_block_193_200 (r : ℕ) (hlo : 193 ≤ r) (hhi : r ≤ 200) (hr : r.Prime) :
    ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ r ∧ (d + 3).Prime ∧ (r - d).Prime := by
  interval_cases r
  · exact exists_193 hr
  · exact exists_194 hr
  · exact exists_195 hr
  · exact exists_196 hr
  · exact exists_197 hr
  · exact exists_198 hr
  · exact exists_199 hr
  · exact exists_200 hr

private theorem exists_of_range (r : ℕ) (hn : 12 < r) (hN : r ≤ 200) (hr : r.Prime) :
    ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ r ∧ (d + 3).Prime ∧ (r - d).Prime := by
  rcases Nat.lt_or_ge r 33 with h33 | h33
  · exact exists_block_13_32 r (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h33) hr
  rcases Nat.lt_or_ge r 53 with h53 | h53
  · exact exists_block_33_52 r h33 (Nat.lt_succ_iff.mp h53) hr
  rcases Nat.lt_or_ge r 73 with h73 | h73
  · exact exists_block_53_72 r h53 (Nat.lt_succ_iff.mp h73) hr
  rcases Nat.lt_or_ge r 93 with h93 | h93
  · exact exists_block_73_92 r h73 (Nat.lt_succ_iff.mp h93) hr
  rcases Nat.lt_or_ge r 113 with h113 | h113
  · exact exists_block_93_112 r h93 (Nat.lt_succ_iff.mp h113) hr
  rcases Nat.lt_or_ge r 133 with h133 | h133
  · exact exists_block_113_132 r h113 (Nat.lt_succ_iff.mp h133) hr
  rcases Nat.lt_or_ge r 153 with h153 | h153
  · exact exists_block_133_152 r h133 (Nat.lt_succ_iff.mp h153) hr
  rcases Nat.lt_or_ge r 173 with h173 | h173
  · exact exists_block_153_172 r h153 (Nat.lt_succ_iff.mp h173) hr
  rcases Nat.lt_or_ge r 193 with h193 | h193
  · exact exists_block_173_192 r h173 (Nat.lt_succ_iff.mp h193) hr
  exact exists_block_193_200 r h193 hN hr

def H1 : Prop :=
  ∀ r : ℕ, 13 ≤ r → r ≤ 200 → r.Prime → ¬ ((r + 3) / 2).Prime → ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ r ∧ (d + 3).Prime ∧ (r - d).Prime

def H2 : Prop :=
  ∀ r : ℕ, 200 < r → r.Prime → ¬ ((r + 3) / 2).Prime → ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ r ∧ (d + 3).Prime ∧ (r - d).Prime

theorem H1_holds : H1 := by
  intro r hr hN hp _
  exact exists_of_range r (by omega) hN hp

theorem main : H1 → H2 → OMA.R_OeisA234642_conjecture_R2_H1_R2.H2 := by
  intro h1 h2 r hr hp hnp
  rcases Nat.lt_or_ge 200 r with h | h
  · exact h2 r h hp hnp
  · exact h1 r hr h hp hnp

end OMA.R_OeisA234642_conjecture_R2_H1_R2_H2_R1
