import OMAReductions.R_oeis_a189025_R1
import Mathlib

/-
  Every n with 2 ≤ n ≤ 151: if n is odd and composite some prime p ≤ n has (n - p)^2 < 4n.
  The leftover is every n > 151.
-/

namespace OMA.R_oeis_a189025_R1_H2_R1

private theorem exists_2 (ho : Odd 2) (hnp : ¬ Nat.Prime 2) : ∃ p : ℕ, p.Prime ∧ p ≤ 2 ∧ (2 - p) ^ 2 < 4 * 2 :=
  absurd ho (by decide)
private theorem exists_3 (ho : Odd 3) (hnp : ¬ Nat.Prime 3) : ∃ p : ℕ, p.Prime ∧ p ≤ 3 ∧ (3 - p) ^ 2 < 4 * 3 :=
  absurd hnp (by norm_num)
private theorem exists_4 (ho : Odd 4) (hnp : ¬ Nat.Prime 4) : ∃ p : ℕ, p.Prime ∧ p ≤ 4 ∧ (4 - p) ^ 2 < 4 * 4 :=
  absurd ho (by decide)
private theorem exists_5 (ho : Odd 5) (hnp : ¬ Nat.Prime 5) : ∃ p : ℕ, p.Prime ∧ p ≤ 5 ∧ (5 - p) ^ 2 < 4 * 5 :=
  absurd hnp (by norm_num)
private theorem exists_6 (ho : Odd 6) (hnp : ¬ Nat.Prime 6) : ∃ p : ℕ, p.Prime ∧ p ≤ 6 ∧ (6 - p) ^ 2 < 4 * 6 :=
  absurd ho (by decide)
private theorem exists_7 (ho : Odd 7) (hnp : ¬ Nat.Prime 7) : ∃ p : ℕ, p.Prime ∧ p ≤ 7 ∧ (7 - p) ^ 2 < 4 * 7 :=
  absurd hnp (by norm_num)
private theorem exists_8 (ho : Odd 8) (hnp : ¬ Nat.Prime 8) : ∃ p : ℕ, p.Prime ∧ p ≤ 8 ∧ (8 - p) ^ 2 < 4 * 8 :=
  absurd ho (by decide)
private theorem exists_9 (ho : Odd 9) (hnp : ¬ Nat.Prime 9) : ∃ p : ℕ, p.Prime ∧ p ≤ 9 ∧ (9 - p) ^ 2 < 4 * 9 :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10 (ho : Odd 10) (hnp : ¬ Nat.Prime 10) : ∃ p : ℕ, p.Prime ∧ p ≤ 10 ∧ (10 - p) ^ 2 < 4 * 10 :=
  absurd ho (by decide)
private theorem exists_11 (ho : Odd 11) (hnp : ¬ Nat.Prime 11) : ∃ p : ℕ, p.Prime ∧ p ≤ 11 ∧ (11 - p) ^ 2 < 4 * 11 :=
  absurd hnp (by norm_num)
private theorem exists_12 (ho : Odd 12) (hnp : ¬ Nat.Prime 12) : ∃ p : ℕ, p.Prime ∧ p ≤ 12 ∧ (12 - p) ^ 2 < 4 * 12 :=
  absurd ho (by decide)
private theorem exists_13 (ho : Odd 13) (hnp : ¬ Nat.Prime 13) : ∃ p : ℕ, p.Prime ∧ p ≤ 13 ∧ (13 - p) ^ 2 < 4 * 13 :=
  absurd hnp (by norm_num)
private theorem exists_14 (ho : Odd 14) (hnp : ¬ Nat.Prime 14) : ∃ p : ℕ, p.Prime ∧ p ≤ 14 ∧ (14 - p) ^ 2 < 4 * 14 :=
  absurd ho (by decide)
private theorem exists_15 (ho : Odd 15) (hnp : ¬ Nat.Prime 15) : ∃ p : ℕ, p.Prime ∧ p ≤ 15 ∧ (15 - p) ^ 2 < 4 * 15 :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16 (ho : Odd 16) (hnp : ¬ Nat.Prime 16) : ∃ p : ℕ, p.Prime ∧ p ≤ 16 ∧ (16 - p) ^ 2 < 4 * 16 :=
  absurd ho (by decide)
private theorem exists_17 (ho : Odd 17) (hnp : ¬ Nat.Prime 17) : ∃ p : ℕ, p.Prime ∧ p ≤ 17 ∧ (17 - p) ^ 2 < 4 * 17 :=
  absurd hnp (by norm_num)
private theorem exists_18 (ho : Odd 18) (hnp : ¬ Nat.Prime 18) : ∃ p : ℕ, p.Prime ∧ p ≤ 18 ∧ (18 - p) ^ 2 < 4 * 18 :=
  absurd ho (by decide)
private theorem exists_19 (ho : Odd 19) (hnp : ¬ Nat.Prime 19) : ∃ p : ℕ, p.Prime ∧ p ≤ 19 ∧ (19 - p) ^ 2 < 4 * 19 :=
  absurd hnp (by norm_num)
private theorem exists_20 (ho : Odd 20) (hnp : ¬ Nat.Prime 20) : ∃ p : ℕ, p.Prime ∧ p ≤ 20 ∧ (20 - p) ^ 2 < 4 * 20 :=
  absurd ho (by decide)
private theorem exists_21 (ho : Odd 21) (hnp : ¬ Nat.Prime 21) : ∃ p : ℕ, p.Prime ∧ p ≤ 21 ∧ (21 - p) ^ 2 < 4 * 21 :=
  ⟨19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_22 (ho : Odd 22) (hnp : ¬ Nat.Prime 22) : ∃ p : ℕ, p.Prime ∧ p ≤ 22 ∧ (22 - p) ^ 2 < 4 * 22 :=
  absurd ho (by decide)
private theorem exists_23 (ho : Odd 23) (hnp : ¬ Nat.Prime 23) : ∃ p : ℕ, p.Prime ∧ p ≤ 23 ∧ (23 - p) ^ 2 < 4 * 23 :=
  absurd hnp (by norm_num)
private theorem exists_24 (ho : Odd 24) (hnp : ¬ Nat.Prime 24) : ∃ p : ℕ, p.Prime ∧ p ≤ 24 ∧ (24 - p) ^ 2 < 4 * 24 :=
  absurd ho (by decide)
private theorem exists_25 (ho : Odd 25) (hnp : ¬ Nat.Prime 25) : ∃ p : ℕ, p.Prime ∧ p ≤ 25 ∧ (25 - p) ^ 2 < 4 * 25 :=
  ⟨23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_26 (ho : Odd 26) (hnp : ¬ Nat.Prime 26) : ∃ p : ℕ, p.Prime ∧ p ≤ 26 ∧ (26 - p) ^ 2 < 4 * 26 :=
  absurd ho (by decide)
private theorem exists_27 (ho : Odd 27) (hnp : ¬ Nat.Prime 27) : ∃ p : ℕ, p.Prime ∧ p ≤ 27 ∧ (27 - p) ^ 2 < 4 * 27 :=
  ⟨23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_28 (ho : Odd 28) (hnp : ¬ Nat.Prime 28) : ∃ p : ℕ, p.Prime ∧ p ≤ 28 ∧ (28 - p) ^ 2 < 4 * 28 :=
  absurd ho (by decide)
private theorem exists_29 (ho : Odd 29) (hnp : ¬ Nat.Prime 29) : ∃ p : ℕ, p.Prime ∧ p ≤ 29 ∧ (29 - p) ^ 2 < 4 * 29 :=
  absurd hnp (by norm_num)
private theorem exists_30 (ho : Odd 30) (hnp : ¬ Nat.Prime 30) : ∃ p : ℕ, p.Prime ∧ p ≤ 30 ∧ (30 - p) ^ 2 < 4 * 30 :=
  absurd ho (by decide)
private theorem exists_31 (ho : Odd 31) (hnp : ¬ Nat.Prime 31) : ∃ p : ℕ, p.Prime ∧ p ≤ 31 ∧ (31 - p) ^ 2 < 4 * 31 :=
  absurd hnp (by norm_num)
private theorem exists_32 (ho : Odd 32) (hnp : ¬ Nat.Prime 32) : ∃ p : ℕ, p.Prime ∧ p ≤ 32 ∧ (32 - p) ^ 2 < 4 * 32 :=
  absurd ho (by decide)
private theorem exists_33 (ho : Odd 33) (hnp : ¬ Nat.Prime 33) : ∃ p : ℕ, p.Prime ∧ p ≤ 33 ∧ (33 - p) ^ 2 < 4 * 33 :=
  ⟨31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_34 (ho : Odd 34) (hnp : ¬ Nat.Prime 34) : ∃ p : ℕ, p.Prime ∧ p ≤ 34 ∧ (34 - p) ^ 2 < 4 * 34 :=
  absurd ho (by decide)
private theorem exists_35 (ho : Odd 35) (hnp : ¬ Nat.Prime 35) : ∃ p : ℕ, p.Prime ∧ p ≤ 35 ∧ (35 - p) ^ 2 < 4 * 35 :=
  ⟨31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_36 (ho : Odd 36) (hnp : ¬ Nat.Prime 36) : ∃ p : ℕ, p.Prime ∧ p ≤ 36 ∧ (36 - p) ^ 2 < 4 * 36 :=
  absurd ho (by decide)
private theorem exists_37 (ho : Odd 37) (hnp : ¬ Nat.Prime 37) : ∃ p : ℕ, p.Prime ∧ p ≤ 37 ∧ (37 - p) ^ 2 < 4 * 37 :=
  absurd hnp (by norm_num)
private theorem exists_38 (ho : Odd 38) (hnp : ¬ Nat.Prime 38) : ∃ p : ℕ, p.Prime ∧ p ≤ 38 ∧ (38 - p) ^ 2 < 4 * 38 :=
  absurd ho (by decide)
private theorem exists_39 (ho : Odd 39) (hnp : ¬ Nat.Prime 39) : ∃ p : ℕ, p.Prime ∧ p ≤ 39 ∧ (39 - p) ^ 2 < 4 * 39 :=
  ⟨37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40 (ho : Odd 40) (hnp : ¬ Nat.Prime 40) : ∃ p : ℕ, p.Prime ∧ p ≤ 40 ∧ (40 - p) ^ 2 < 4 * 40 :=
  absurd ho (by decide)
private theorem exists_41 (ho : Odd 41) (hnp : ¬ Nat.Prime 41) : ∃ p : ℕ, p.Prime ∧ p ≤ 41 ∧ (41 - p) ^ 2 < 4 * 41 :=
  absurd hnp (by norm_num)
private theorem exists_42 (ho : Odd 42) (hnp : ¬ Nat.Prime 42) : ∃ p : ℕ, p.Prime ∧ p ≤ 42 ∧ (42 - p) ^ 2 < 4 * 42 :=
  absurd ho (by decide)
private theorem exists_43 (ho : Odd 43) (hnp : ¬ Nat.Prime 43) : ∃ p : ℕ, p.Prime ∧ p ≤ 43 ∧ (43 - p) ^ 2 < 4 * 43 :=
  absurd hnp (by norm_num)
private theorem exists_44 (ho : Odd 44) (hnp : ¬ Nat.Prime 44) : ∃ p : ℕ, p.Prime ∧ p ≤ 44 ∧ (44 - p) ^ 2 < 4 * 44 :=
  absurd ho (by decide)
private theorem exists_45 (ho : Odd 45) (hnp : ¬ Nat.Prime 45) : ∃ p : ℕ, p.Prime ∧ p ≤ 45 ∧ (45 - p) ^ 2 < 4 * 45 :=
  ⟨43, by norm_num, by norm_num, by norm_num⟩
private theorem exists_46 (ho : Odd 46) (hnp : ¬ Nat.Prime 46) : ∃ p : ℕ, p.Prime ∧ p ≤ 46 ∧ (46 - p) ^ 2 < 4 * 46 :=
  absurd ho (by decide)
private theorem exists_47 (ho : Odd 47) (hnp : ¬ Nat.Prime 47) : ∃ p : ℕ, p.Prime ∧ p ≤ 47 ∧ (47 - p) ^ 2 < 4 * 47 :=
  absurd hnp (by norm_num)
private theorem exists_48 (ho : Odd 48) (hnp : ¬ Nat.Prime 48) : ∃ p : ℕ, p.Prime ∧ p ≤ 48 ∧ (48 - p) ^ 2 < 4 * 48 :=
  absurd ho (by decide)
private theorem exists_49 (ho : Odd 49) (hnp : ¬ Nat.Prime 49) : ∃ p : ℕ, p.Prime ∧ p ≤ 49 ∧ (49 - p) ^ 2 < 4 * 49 :=
  ⟨47, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50 (ho : Odd 50) (hnp : ¬ Nat.Prime 50) : ∃ p : ℕ, p.Prime ∧ p ≤ 50 ∧ (50 - p) ^ 2 < 4 * 50 :=
  absurd ho (by decide)
private theorem exists_51 (ho : Odd 51) (hnp : ¬ Nat.Prime 51) : ∃ p : ℕ, p.Prime ∧ p ≤ 51 ∧ (51 - p) ^ 2 < 4 * 51 :=
  ⟨47, by norm_num, by norm_num, by norm_num⟩
private theorem exists_52 (ho : Odd 52) (hnp : ¬ Nat.Prime 52) : ∃ p : ℕ, p.Prime ∧ p ≤ 52 ∧ (52 - p) ^ 2 < 4 * 52 :=
  absurd ho (by decide)
private theorem exists_53 (ho : Odd 53) (hnp : ¬ Nat.Prime 53) : ∃ p : ℕ, p.Prime ∧ p ≤ 53 ∧ (53 - p) ^ 2 < 4 * 53 :=
  absurd hnp (by norm_num)
private theorem exists_54 (ho : Odd 54) (hnp : ¬ Nat.Prime 54) : ∃ p : ℕ, p.Prime ∧ p ≤ 54 ∧ (54 - p) ^ 2 < 4 * 54 :=
  absurd ho (by decide)
private theorem exists_55 (ho : Odd 55) (hnp : ¬ Nat.Prime 55) : ∃ p : ℕ, p.Prime ∧ p ≤ 55 ∧ (55 - p) ^ 2 < 4 * 55 :=
  ⟨53, by norm_num, by norm_num, by norm_num⟩
private theorem exists_56 (ho : Odd 56) (hnp : ¬ Nat.Prime 56) : ∃ p : ℕ, p.Prime ∧ p ≤ 56 ∧ (56 - p) ^ 2 < 4 * 56 :=
  absurd ho (by decide)
private theorem exists_57 (ho : Odd 57) (hnp : ¬ Nat.Prime 57) : ∃ p : ℕ, p.Prime ∧ p ≤ 57 ∧ (57 - p) ^ 2 < 4 * 57 :=
  ⟨53, by norm_num, by norm_num, by norm_num⟩
private theorem exists_58 (ho : Odd 58) (hnp : ¬ Nat.Prime 58) : ∃ p : ℕ, p.Prime ∧ p ≤ 58 ∧ (58 - p) ^ 2 < 4 * 58 :=
  absurd ho (by decide)
private theorem exists_59 (ho : Odd 59) (hnp : ¬ Nat.Prime 59) : ∃ p : ℕ, p.Prime ∧ p ≤ 59 ∧ (59 - p) ^ 2 < 4 * 59 :=
  absurd hnp (by norm_num)
private theorem exists_60 (ho : Odd 60) (hnp : ¬ Nat.Prime 60) : ∃ p : ℕ, p.Prime ∧ p ≤ 60 ∧ (60 - p) ^ 2 < 4 * 60 :=
  absurd ho (by decide)
private theorem exists_61 (ho : Odd 61) (hnp : ¬ Nat.Prime 61) : ∃ p : ℕ, p.Prime ∧ p ≤ 61 ∧ (61 - p) ^ 2 < 4 * 61 :=
  absurd hnp (by norm_num)
private theorem exists_62 (ho : Odd 62) (hnp : ¬ Nat.Prime 62) : ∃ p : ℕ, p.Prime ∧ p ≤ 62 ∧ (62 - p) ^ 2 < 4 * 62 :=
  absurd ho (by decide)
private theorem exists_63 (ho : Odd 63) (hnp : ¬ Nat.Prime 63) : ∃ p : ℕ, p.Prime ∧ p ≤ 63 ∧ (63 - p) ^ 2 < 4 * 63 :=
  ⟨61, by norm_num, by norm_num, by norm_num⟩
private theorem exists_64 (ho : Odd 64) (hnp : ¬ Nat.Prime 64) : ∃ p : ℕ, p.Prime ∧ p ≤ 64 ∧ (64 - p) ^ 2 < 4 * 64 :=
  absurd ho (by decide)
private theorem exists_65 (ho : Odd 65) (hnp : ¬ Nat.Prime 65) : ∃ p : ℕ, p.Prime ∧ p ≤ 65 ∧ (65 - p) ^ 2 < 4 * 65 :=
  ⟨61, by norm_num, by norm_num, by norm_num⟩
private theorem exists_66 (ho : Odd 66) (hnp : ¬ Nat.Prime 66) : ∃ p : ℕ, p.Prime ∧ p ≤ 66 ∧ (66 - p) ^ 2 < 4 * 66 :=
  absurd ho (by decide)
private theorem exists_67 (ho : Odd 67) (hnp : ¬ Nat.Prime 67) : ∃ p : ℕ, p.Prime ∧ p ≤ 67 ∧ (67 - p) ^ 2 < 4 * 67 :=
  absurd hnp (by norm_num)
private theorem exists_68 (ho : Odd 68) (hnp : ¬ Nat.Prime 68) : ∃ p : ℕ, p.Prime ∧ p ≤ 68 ∧ (68 - p) ^ 2 < 4 * 68 :=
  absurd ho (by decide)
private theorem exists_69 (ho : Odd 69) (hnp : ¬ Nat.Prime 69) : ∃ p : ℕ, p.Prime ∧ p ≤ 69 ∧ (69 - p) ^ 2 < 4 * 69 :=
  ⟨67, by norm_num, by norm_num, by norm_num⟩
private theorem exists_70 (ho : Odd 70) (hnp : ¬ Nat.Prime 70) : ∃ p : ℕ, p.Prime ∧ p ≤ 70 ∧ (70 - p) ^ 2 < 4 * 70 :=
  absurd ho (by decide)
private theorem exists_71 (ho : Odd 71) (hnp : ¬ Nat.Prime 71) : ∃ p : ℕ, p.Prime ∧ p ≤ 71 ∧ (71 - p) ^ 2 < 4 * 71 :=
  absurd hnp (by norm_num)
private theorem exists_72 (ho : Odd 72) (hnp : ¬ Nat.Prime 72) : ∃ p : ℕ, p.Prime ∧ p ≤ 72 ∧ (72 - p) ^ 2 < 4 * 72 :=
  absurd ho (by decide)
private theorem exists_73 (ho : Odd 73) (hnp : ¬ Nat.Prime 73) : ∃ p : ℕ, p.Prime ∧ p ≤ 73 ∧ (73 - p) ^ 2 < 4 * 73 :=
  absurd hnp (by norm_num)
private theorem exists_74 (ho : Odd 74) (hnp : ¬ Nat.Prime 74) : ∃ p : ℕ, p.Prime ∧ p ≤ 74 ∧ (74 - p) ^ 2 < 4 * 74 :=
  absurd ho (by decide)
private theorem exists_75 (ho : Odd 75) (hnp : ¬ Nat.Prime 75) : ∃ p : ℕ, p.Prime ∧ p ≤ 75 ∧ (75 - p) ^ 2 < 4 * 75 :=
  ⟨73, by norm_num, by norm_num, by norm_num⟩
private theorem exists_76 (ho : Odd 76) (hnp : ¬ Nat.Prime 76) : ∃ p : ℕ, p.Prime ∧ p ≤ 76 ∧ (76 - p) ^ 2 < 4 * 76 :=
  absurd ho (by decide)
private theorem exists_77 (ho : Odd 77) (hnp : ¬ Nat.Prime 77) : ∃ p : ℕ, p.Prime ∧ p ≤ 77 ∧ (77 - p) ^ 2 < 4 * 77 :=
  ⟨73, by norm_num, by norm_num, by norm_num⟩
private theorem exists_78 (ho : Odd 78) (hnp : ¬ Nat.Prime 78) : ∃ p : ℕ, p.Prime ∧ p ≤ 78 ∧ (78 - p) ^ 2 < 4 * 78 :=
  absurd ho (by decide)
private theorem exists_79 (ho : Odd 79) (hnp : ¬ Nat.Prime 79) : ∃ p : ℕ, p.Prime ∧ p ≤ 79 ∧ (79 - p) ^ 2 < 4 * 79 :=
  absurd hnp (by norm_num)
private theorem exists_80 (ho : Odd 80) (hnp : ¬ Nat.Prime 80) : ∃ p : ℕ, p.Prime ∧ p ≤ 80 ∧ (80 - p) ^ 2 < 4 * 80 :=
  absurd ho (by decide)
private theorem exists_81 (ho : Odd 81) (hnp : ¬ Nat.Prime 81) : ∃ p : ℕ, p.Prime ∧ p ≤ 81 ∧ (81 - p) ^ 2 < 4 * 81 :=
  ⟨79, by norm_num, by norm_num, by norm_num⟩
private theorem exists_82 (ho : Odd 82) (hnp : ¬ Nat.Prime 82) : ∃ p : ℕ, p.Prime ∧ p ≤ 82 ∧ (82 - p) ^ 2 < 4 * 82 :=
  absurd ho (by decide)
private theorem exists_83 (ho : Odd 83) (hnp : ¬ Nat.Prime 83) : ∃ p : ℕ, p.Prime ∧ p ≤ 83 ∧ (83 - p) ^ 2 < 4 * 83 :=
  absurd hnp (by norm_num)
private theorem exists_84 (ho : Odd 84) (hnp : ¬ Nat.Prime 84) : ∃ p : ℕ, p.Prime ∧ p ≤ 84 ∧ (84 - p) ^ 2 < 4 * 84 :=
  absurd ho (by decide)
private theorem exists_85 (ho : Odd 85) (hnp : ¬ Nat.Prime 85) : ∃ p : ℕ, p.Prime ∧ p ≤ 85 ∧ (85 - p) ^ 2 < 4 * 85 :=
  ⟨83, by norm_num, by norm_num, by norm_num⟩
private theorem exists_86 (ho : Odd 86) (hnp : ¬ Nat.Prime 86) : ∃ p : ℕ, p.Prime ∧ p ≤ 86 ∧ (86 - p) ^ 2 < 4 * 86 :=
  absurd ho (by decide)
private theorem exists_87 (ho : Odd 87) (hnp : ¬ Nat.Prime 87) : ∃ p : ℕ, p.Prime ∧ p ≤ 87 ∧ (87 - p) ^ 2 < 4 * 87 :=
  ⟨83, by norm_num, by norm_num, by norm_num⟩
private theorem exists_88 (ho : Odd 88) (hnp : ¬ Nat.Prime 88) : ∃ p : ℕ, p.Prime ∧ p ≤ 88 ∧ (88 - p) ^ 2 < 4 * 88 :=
  absurd ho (by decide)
private theorem exists_89 (ho : Odd 89) (hnp : ¬ Nat.Prime 89) : ∃ p : ℕ, p.Prime ∧ p ≤ 89 ∧ (89 - p) ^ 2 < 4 * 89 :=
  absurd hnp (by norm_num)
private theorem exists_90 (ho : Odd 90) (hnp : ¬ Nat.Prime 90) : ∃ p : ℕ, p.Prime ∧ p ≤ 90 ∧ (90 - p) ^ 2 < 4 * 90 :=
  absurd ho (by decide)
private theorem exists_91 (ho : Odd 91) (hnp : ¬ Nat.Prime 91) : ∃ p : ℕ, p.Prime ∧ p ≤ 91 ∧ (91 - p) ^ 2 < 4 * 91 :=
  ⟨89, by norm_num, by norm_num, by norm_num⟩
private theorem exists_92 (ho : Odd 92) (hnp : ¬ Nat.Prime 92) : ∃ p : ℕ, p.Prime ∧ p ≤ 92 ∧ (92 - p) ^ 2 < 4 * 92 :=
  absurd ho (by decide)
private theorem exists_93 (ho : Odd 93) (hnp : ¬ Nat.Prime 93) : ∃ p : ℕ, p.Prime ∧ p ≤ 93 ∧ (93 - p) ^ 2 < 4 * 93 :=
  ⟨89, by norm_num, by norm_num, by norm_num⟩
private theorem exists_94 (ho : Odd 94) (hnp : ¬ Nat.Prime 94) : ∃ p : ℕ, p.Prime ∧ p ≤ 94 ∧ (94 - p) ^ 2 < 4 * 94 :=
  absurd ho (by decide)
private theorem exists_95 (ho : Odd 95) (hnp : ¬ Nat.Prime 95) : ∃ p : ℕ, p.Prime ∧ p ≤ 95 ∧ (95 - p) ^ 2 < 4 * 95 :=
  ⟨89, by norm_num, by norm_num, by norm_num⟩
private theorem exists_96 (ho : Odd 96) (hnp : ¬ Nat.Prime 96) : ∃ p : ℕ, p.Prime ∧ p ≤ 96 ∧ (96 - p) ^ 2 < 4 * 96 :=
  absurd ho (by decide)
private theorem exists_97 (ho : Odd 97) (hnp : ¬ Nat.Prime 97) : ∃ p : ℕ, p.Prime ∧ p ≤ 97 ∧ (97 - p) ^ 2 < 4 * 97 :=
  absurd hnp (by norm_num)
private theorem exists_98 (ho : Odd 98) (hnp : ¬ Nat.Prime 98) : ∃ p : ℕ, p.Prime ∧ p ≤ 98 ∧ (98 - p) ^ 2 < 4 * 98 :=
  absurd ho (by decide)
private theorem exists_99 (ho : Odd 99) (hnp : ¬ Nat.Prime 99) : ∃ p : ℕ, p.Prime ∧ p ≤ 99 ∧ (99 - p) ^ 2 < 4 * 99 :=
  ⟨97, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100 (ho : Odd 100) (hnp : ¬ Nat.Prime 100) : ∃ p : ℕ, p.Prime ∧ p ≤ 100 ∧ (100 - p) ^ 2 < 4 * 100 :=
  absurd ho (by decide)
private theorem exists_101 (ho : Odd 101) (hnp : ¬ Nat.Prime 101) : ∃ p : ℕ, p.Prime ∧ p ≤ 101 ∧ (101 - p) ^ 2 < 4 * 101 :=
  absurd hnp (by norm_num)
private theorem exists_102 (ho : Odd 102) (hnp : ¬ Nat.Prime 102) : ∃ p : ℕ, p.Prime ∧ p ≤ 102 ∧ (102 - p) ^ 2 < 4 * 102 :=
  absurd ho (by decide)
private theorem exists_103 (ho : Odd 103) (hnp : ¬ Nat.Prime 103) : ∃ p : ℕ, p.Prime ∧ p ≤ 103 ∧ (103 - p) ^ 2 < 4 * 103 :=
  absurd hnp (by norm_num)
private theorem exists_104 (ho : Odd 104) (hnp : ¬ Nat.Prime 104) : ∃ p : ℕ, p.Prime ∧ p ≤ 104 ∧ (104 - p) ^ 2 < 4 * 104 :=
  absurd ho (by decide)
private theorem exists_105 (ho : Odd 105) (hnp : ¬ Nat.Prime 105) : ∃ p : ℕ, p.Prime ∧ p ≤ 105 ∧ (105 - p) ^ 2 < 4 * 105 :=
  ⟨103, by norm_num, by norm_num, by norm_num⟩
private theorem exists_106 (ho : Odd 106) (hnp : ¬ Nat.Prime 106) : ∃ p : ℕ, p.Prime ∧ p ≤ 106 ∧ (106 - p) ^ 2 < 4 * 106 :=
  absurd ho (by decide)
private theorem exists_107 (ho : Odd 107) (hnp : ¬ Nat.Prime 107) : ∃ p : ℕ, p.Prime ∧ p ≤ 107 ∧ (107 - p) ^ 2 < 4 * 107 :=
  absurd hnp (by norm_num)
private theorem exists_108 (ho : Odd 108) (hnp : ¬ Nat.Prime 108) : ∃ p : ℕ, p.Prime ∧ p ≤ 108 ∧ (108 - p) ^ 2 < 4 * 108 :=
  absurd ho (by decide)
private theorem exists_109 (ho : Odd 109) (hnp : ¬ Nat.Prime 109) : ∃ p : ℕ, p.Prime ∧ p ≤ 109 ∧ (109 - p) ^ 2 < 4 * 109 :=
  absurd hnp (by norm_num)
private theorem exists_110 (ho : Odd 110) (hnp : ¬ Nat.Prime 110) : ∃ p : ℕ, p.Prime ∧ p ≤ 110 ∧ (110 - p) ^ 2 < 4 * 110 :=
  absurd ho (by decide)
private theorem exists_111 (ho : Odd 111) (hnp : ¬ Nat.Prime 111) : ∃ p : ℕ, p.Prime ∧ p ≤ 111 ∧ (111 - p) ^ 2 < 4 * 111 :=
  ⟨109, by norm_num, by norm_num, by norm_num⟩
private theorem exists_112 (ho : Odd 112) (hnp : ¬ Nat.Prime 112) : ∃ p : ℕ, p.Prime ∧ p ≤ 112 ∧ (112 - p) ^ 2 < 4 * 112 :=
  absurd ho (by decide)
private theorem exists_113 (ho : Odd 113) (hnp : ¬ Nat.Prime 113) : ∃ p : ℕ, p.Prime ∧ p ≤ 113 ∧ (113 - p) ^ 2 < 4 * 113 :=
  absurd hnp (by norm_num)
private theorem exists_114 (ho : Odd 114) (hnp : ¬ Nat.Prime 114) : ∃ p : ℕ, p.Prime ∧ p ≤ 114 ∧ (114 - p) ^ 2 < 4 * 114 :=
  absurd ho (by decide)
private theorem exists_115 (ho : Odd 115) (hnp : ¬ Nat.Prime 115) : ∃ p : ℕ, p.Prime ∧ p ≤ 115 ∧ (115 - p) ^ 2 < 4 * 115 :=
  ⟨113, by norm_num, by norm_num, by norm_num⟩
private theorem exists_116 (ho : Odd 116) (hnp : ¬ Nat.Prime 116) : ∃ p : ℕ, p.Prime ∧ p ≤ 116 ∧ (116 - p) ^ 2 < 4 * 116 :=
  absurd ho (by decide)
private theorem exists_117 (ho : Odd 117) (hnp : ¬ Nat.Prime 117) : ∃ p : ℕ, p.Prime ∧ p ≤ 117 ∧ (117 - p) ^ 2 < 4 * 117 :=
  ⟨113, by norm_num, by norm_num, by norm_num⟩
private theorem exists_118 (ho : Odd 118) (hnp : ¬ Nat.Prime 118) : ∃ p : ℕ, p.Prime ∧ p ≤ 118 ∧ (118 - p) ^ 2 < 4 * 118 :=
  absurd ho (by decide)
private theorem exists_119 (ho : Odd 119) (hnp : ¬ Nat.Prime 119) : ∃ p : ℕ, p.Prime ∧ p ≤ 119 ∧ (119 - p) ^ 2 < 4 * 119 :=
  ⟨113, by norm_num, by norm_num, by norm_num⟩
private theorem exists_120 (ho : Odd 120) (hnp : ¬ Nat.Prime 120) : ∃ p : ℕ, p.Prime ∧ p ≤ 120 ∧ (120 - p) ^ 2 < 4 * 120 :=
  absurd ho (by decide)
private theorem exists_121 (ho : Odd 121) (hnp : ¬ Nat.Prime 121) : ∃ p : ℕ, p.Prime ∧ p ≤ 121 ∧ (121 - p) ^ 2 < 4 * 121 :=
  ⟨113, by norm_num, by norm_num, by norm_num⟩
private theorem exists_122 (ho : Odd 122) (hnp : ¬ Nat.Prime 122) : ∃ p : ℕ, p.Prime ∧ p ≤ 122 ∧ (122 - p) ^ 2 < 4 * 122 :=
  absurd ho (by decide)
private theorem exists_123 (ho : Odd 123) (hnp : ¬ Nat.Prime 123) : ∃ p : ℕ, p.Prime ∧ p ≤ 123 ∧ (123 - p) ^ 2 < 4 * 123 :=
  ⟨113, by norm_num, by norm_num, by norm_num⟩
private theorem exists_124 (ho : Odd 124) (hnp : ¬ Nat.Prime 124) : ∃ p : ℕ, p.Prime ∧ p ≤ 124 ∧ (124 - p) ^ 2 < 4 * 124 :=
  absurd ho (by decide)
private theorem exists_125 (ho : Odd 125) (hnp : ¬ Nat.Prime 125) : ∃ p : ℕ, p.Prime ∧ p ≤ 125 ∧ (125 - p) ^ 2 < 4 * 125 :=
  ⟨113, by norm_num, by norm_num, by norm_num⟩
private theorem exists_126 (ho : Odd 126) (hnp : ¬ Nat.Prime 126) : ∃ p : ℕ, p.Prime ∧ p ≤ 126 ∧ (126 - p) ^ 2 < 4 * 126 :=
  absurd ho (by decide)
private theorem exists_127 (ho : Odd 127) (hnp : ¬ Nat.Prime 127) : ∃ p : ℕ, p.Prime ∧ p ≤ 127 ∧ (127 - p) ^ 2 < 4 * 127 :=
  absurd hnp (by norm_num)
private theorem exists_128 (ho : Odd 128) (hnp : ¬ Nat.Prime 128) : ∃ p : ℕ, p.Prime ∧ p ≤ 128 ∧ (128 - p) ^ 2 < 4 * 128 :=
  absurd ho (by decide)
private theorem exists_129 (ho : Odd 129) (hnp : ¬ Nat.Prime 129) : ∃ p : ℕ, p.Prime ∧ p ≤ 129 ∧ (129 - p) ^ 2 < 4 * 129 :=
  ⟨127, by norm_num, by norm_num, by norm_num⟩
private theorem exists_130 (ho : Odd 130) (hnp : ¬ Nat.Prime 130) : ∃ p : ℕ, p.Prime ∧ p ≤ 130 ∧ (130 - p) ^ 2 < 4 * 130 :=
  absurd ho (by decide)
private theorem exists_131 (ho : Odd 131) (hnp : ¬ Nat.Prime 131) : ∃ p : ℕ, p.Prime ∧ p ≤ 131 ∧ (131 - p) ^ 2 < 4 * 131 :=
  absurd hnp (by norm_num)
private theorem exists_132 (ho : Odd 132) (hnp : ¬ Nat.Prime 132) : ∃ p : ℕ, p.Prime ∧ p ≤ 132 ∧ (132 - p) ^ 2 < 4 * 132 :=
  absurd ho (by decide)
private theorem exists_133 (ho : Odd 133) (hnp : ¬ Nat.Prime 133) : ∃ p : ℕ, p.Prime ∧ p ≤ 133 ∧ (133 - p) ^ 2 < 4 * 133 :=
  ⟨131, by norm_num, by norm_num, by norm_num⟩
private theorem exists_134 (ho : Odd 134) (hnp : ¬ Nat.Prime 134) : ∃ p : ℕ, p.Prime ∧ p ≤ 134 ∧ (134 - p) ^ 2 < 4 * 134 :=
  absurd ho (by decide)
private theorem exists_135 (ho : Odd 135) (hnp : ¬ Nat.Prime 135) : ∃ p : ℕ, p.Prime ∧ p ≤ 135 ∧ (135 - p) ^ 2 < 4 * 135 :=
  ⟨131, by norm_num, by norm_num, by norm_num⟩
private theorem exists_136 (ho : Odd 136) (hnp : ¬ Nat.Prime 136) : ∃ p : ℕ, p.Prime ∧ p ≤ 136 ∧ (136 - p) ^ 2 < 4 * 136 :=
  absurd ho (by decide)
private theorem exists_137 (ho : Odd 137) (hnp : ¬ Nat.Prime 137) : ∃ p : ℕ, p.Prime ∧ p ≤ 137 ∧ (137 - p) ^ 2 < 4 * 137 :=
  absurd hnp (by norm_num)
private theorem exists_138 (ho : Odd 138) (hnp : ¬ Nat.Prime 138) : ∃ p : ℕ, p.Prime ∧ p ≤ 138 ∧ (138 - p) ^ 2 < 4 * 138 :=
  absurd ho (by decide)
private theorem exists_139 (ho : Odd 139) (hnp : ¬ Nat.Prime 139) : ∃ p : ℕ, p.Prime ∧ p ≤ 139 ∧ (139 - p) ^ 2 < 4 * 139 :=
  absurd hnp (by norm_num)
private theorem exists_140 (ho : Odd 140) (hnp : ¬ Nat.Prime 140) : ∃ p : ℕ, p.Prime ∧ p ≤ 140 ∧ (140 - p) ^ 2 < 4 * 140 :=
  absurd ho (by decide)
private theorem exists_141 (ho : Odd 141) (hnp : ¬ Nat.Prime 141) : ∃ p : ℕ, p.Prime ∧ p ≤ 141 ∧ (141 - p) ^ 2 < 4 * 141 :=
  ⟨139, by norm_num, by norm_num, by norm_num⟩
private theorem exists_142 (ho : Odd 142) (hnp : ¬ Nat.Prime 142) : ∃ p : ℕ, p.Prime ∧ p ≤ 142 ∧ (142 - p) ^ 2 < 4 * 142 :=
  absurd ho (by decide)
private theorem exists_143 (ho : Odd 143) (hnp : ¬ Nat.Prime 143) : ∃ p : ℕ, p.Prime ∧ p ≤ 143 ∧ (143 - p) ^ 2 < 4 * 143 :=
  ⟨139, by norm_num, by norm_num, by norm_num⟩
private theorem exists_144 (ho : Odd 144) (hnp : ¬ Nat.Prime 144) : ∃ p : ℕ, p.Prime ∧ p ≤ 144 ∧ (144 - p) ^ 2 < 4 * 144 :=
  absurd ho (by decide)
private theorem exists_145 (ho : Odd 145) (hnp : ¬ Nat.Prime 145) : ∃ p : ℕ, p.Prime ∧ p ≤ 145 ∧ (145 - p) ^ 2 < 4 * 145 :=
  ⟨139, by norm_num, by norm_num, by norm_num⟩
private theorem exists_146 (ho : Odd 146) (hnp : ¬ Nat.Prime 146) : ∃ p : ℕ, p.Prime ∧ p ≤ 146 ∧ (146 - p) ^ 2 < 4 * 146 :=
  absurd ho (by decide)
private theorem exists_147 (ho : Odd 147) (hnp : ¬ Nat.Prime 147) : ∃ p : ℕ, p.Prime ∧ p ≤ 147 ∧ (147 - p) ^ 2 < 4 * 147 :=
  ⟨139, by norm_num, by norm_num, by norm_num⟩
private theorem exists_148 (ho : Odd 148) (hnp : ¬ Nat.Prime 148) : ∃ p : ℕ, p.Prime ∧ p ≤ 148 ∧ (148 - p) ^ 2 < 4 * 148 :=
  absurd ho (by decide)
private theorem exists_149 (ho : Odd 149) (hnp : ¬ Nat.Prime 149) : ∃ p : ℕ, p.Prime ∧ p ≤ 149 ∧ (149 - p) ^ 2 < 4 * 149 :=
  absurd hnp (by norm_num)
private theorem exists_150 (ho : Odd 150) (hnp : ¬ Nat.Prime 150) : ∃ p : ℕ, p.Prime ∧ p ≤ 150 ∧ (150 - p) ^ 2 < 4 * 150 :=
  absurd ho (by decide)
private theorem exists_151 (ho : Odd 151) (hnp : ¬ Nat.Prime 151) : ∃ p : ℕ, p.Prime ∧ p ≤ 151 ∧ (151 - p) ^ 2 < 4 * 151 :=
  absurd hnp (by norm_num)
private theorem exists_block_2_21 (n : ℕ) (hlo : 2 ≤ n) (hhi : n ≤ 21) (ho : Odd n) (hnp : ¬ n.Prime) :
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p) ^ 2 < 4 * n := by
  interval_cases n
  · exact exists_2 ho hnp
  · exact exists_3 ho hnp
  · exact exists_4 ho hnp
  · exact exists_5 ho hnp
  · exact exists_6 ho hnp
  · exact exists_7 ho hnp
  · exact exists_8 ho hnp
  · exact exists_9 ho hnp
  · exact exists_10 ho hnp
  · exact exists_11 ho hnp
  · exact exists_12 ho hnp
  · exact exists_13 ho hnp
  · exact exists_14 ho hnp
  · exact exists_15 ho hnp
  · exact exists_16 ho hnp
  · exact exists_17 ho hnp
  · exact exists_18 ho hnp
  · exact exists_19 ho hnp
  · exact exists_20 ho hnp
  · exact exists_21 ho hnp
private theorem exists_block_22_41 (n : ℕ) (hlo : 22 ≤ n) (hhi : n ≤ 41) (ho : Odd n) (hnp : ¬ n.Prime) :
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p) ^ 2 < 4 * n := by
  interval_cases n
  · exact exists_22 ho hnp
  · exact exists_23 ho hnp
  · exact exists_24 ho hnp
  · exact exists_25 ho hnp
  · exact exists_26 ho hnp
  · exact exists_27 ho hnp
  · exact exists_28 ho hnp
  · exact exists_29 ho hnp
  · exact exists_30 ho hnp
  · exact exists_31 ho hnp
  · exact exists_32 ho hnp
  · exact exists_33 ho hnp
  · exact exists_34 ho hnp
  · exact exists_35 ho hnp
  · exact exists_36 ho hnp
  · exact exists_37 ho hnp
  · exact exists_38 ho hnp
  · exact exists_39 ho hnp
  · exact exists_40 ho hnp
  · exact exists_41 ho hnp
private theorem exists_block_42_61 (n : ℕ) (hlo : 42 ≤ n) (hhi : n ≤ 61) (ho : Odd n) (hnp : ¬ n.Prime) :
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p) ^ 2 < 4 * n := by
  interval_cases n
  · exact exists_42 ho hnp
  · exact exists_43 ho hnp
  · exact exists_44 ho hnp
  · exact exists_45 ho hnp
  · exact exists_46 ho hnp
  · exact exists_47 ho hnp
  · exact exists_48 ho hnp
  · exact exists_49 ho hnp
  · exact exists_50 ho hnp
  · exact exists_51 ho hnp
  · exact exists_52 ho hnp
  · exact exists_53 ho hnp
  · exact exists_54 ho hnp
  · exact exists_55 ho hnp
  · exact exists_56 ho hnp
  · exact exists_57 ho hnp
  · exact exists_58 ho hnp
  · exact exists_59 ho hnp
  · exact exists_60 ho hnp
  · exact exists_61 ho hnp
private theorem exists_block_62_81 (n : ℕ) (hlo : 62 ≤ n) (hhi : n ≤ 81) (ho : Odd n) (hnp : ¬ n.Prime) :
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p) ^ 2 < 4 * n := by
  interval_cases n
  · exact exists_62 ho hnp
  · exact exists_63 ho hnp
  · exact exists_64 ho hnp
  · exact exists_65 ho hnp
  · exact exists_66 ho hnp
  · exact exists_67 ho hnp
  · exact exists_68 ho hnp
  · exact exists_69 ho hnp
  · exact exists_70 ho hnp
  · exact exists_71 ho hnp
  · exact exists_72 ho hnp
  · exact exists_73 ho hnp
  · exact exists_74 ho hnp
  · exact exists_75 ho hnp
  · exact exists_76 ho hnp
  · exact exists_77 ho hnp
  · exact exists_78 ho hnp
  · exact exists_79 ho hnp
  · exact exists_80 ho hnp
  · exact exists_81 ho hnp
private theorem exists_block_82_101 (n : ℕ) (hlo : 82 ≤ n) (hhi : n ≤ 101) (ho : Odd n) (hnp : ¬ n.Prime) :
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p) ^ 2 < 4 * n := by
  interval_cases n
  · exact exists_82 ho hnp
  · exact exists_83 ho hnp
  · exact exists_84 ho hnp
  · exact exists_85 ho hnp
  · exact exists_86 ho hnp
  · exact exists_87 ho hnp
  · exact exists_88 ho hnp
  · exact exists_89 ho hnp
  · exact exists_90 ho hnp
  · exact exists_91 ho hnp
  · exact exists_92 ho hnp
  · exact exists_93 ho hnp
  · exact exists_94 ho hnp
  · exact exists_95 ho hnp
  · exact exists_96 ho hnp
  · exact exists_97 ho hnp
  · exact exists_98 ho hnp
  · exact exists_99 ho hnp
  · exact exists_100 ho hnp
  · exact exists_101 ho hnp
private theorem exists_block_102_121 (n : ℕ) (hlo : 102 ≤ n) (hhi : n ≤ 121) (ho : Odd n) (hnp : ¬ n.Prime) :
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p) ^ 2 < 4 * n := by
  interval_cases n
  · exact exists_102 ho hnp
  · exact exists_103 ho hnp
  · exact exists_104 ho hnp
  · exact exists_105 ho hnp
  · exact exists_106 ho hnp
  · exact exists_107 ho hnp
  · exact exists_108 ho hnp
  · exact exists_109 ho hnp
  · exact exists_110 ho hnp
  · exact exists_111 ho hnp
  · exact exists_112 ho hnp
  · exact exists_113 ho hnp
  · exact exists_114 ho hnp
  · exact exists_115 ho hnp
  · exact exists_116 ho hnp
  · exact exists_117 ho hnp
  · exact exists_118 ho hnp
  · exact exists_119 ho hnp
  · exact exists_120 ho hnp
  · exact exists_121 ho hnp
private theorem exists_block_122_141 (n : ℕ) (hlo : 122 ≤ n) (hhi : n ≤ 141) (ho : Odd n) (hnp : ¬ n.Prime) :
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p) ^ 2 < 4 * n := by
  interval_cases n
  · exact exists_122 ho hnp
  · exact exists_123 ho hnp
  · exact exists_124 ho hnp
  · exact exists_125 ho hnp
  · exact exists_126 ho hnp
  · exact exists_127 ho hnp
  · exact exists_128 ho hnp
  · exact exists_129 ho hnp
  · exact exists_130 ho hnp
  · exact exists_131 ho hnp
  · exact exists_132 ho hnp
  · exact exists_133 ho hnp
  · exact exists_134 ho hnp
  · exact exists_135 ho hnp
  · exact exists_136 ho hnp
  · exact exists_137 ho hnp
  · exact exists_138 ho hnp
  · exact exists_139 ho hnp
  · exact exists_140 ho hnp
  · exact exists_141 ho hnp
private theorem exists_block_142_151 (n : ℕ) (hlo : 142 ≤ n) (hhi : n ≤ 151) (ho : Odd n) (hnp : ¬ n.Prime) :
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p) ^ 2 < 4 * n := by
  interval_cases n
  · exact exists_142 ho hnp
  · exact exists_143 ho hnp
  · exact exists_144 ho hnp
  · exact exists_145 ho hnp
  · exact exists_146 ho hnp
  · exact exists_147 ho hnp
  · exact exists_148 ho hnp
  · exact exists_149 ho hnp
  · exact exists_150 ho hnp
  · exact exists_151 ho hnp

private theorem exists_of_range (n : ℕ) (hn : 1 < n) (hN : n ≤ 151) (ho : Odd n) (hnp : ¬ n.Prime) :
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p) ^ 2 < 4 * n := by
  rcases Nat.lt_or_ge n 22 with h22 | h22
  · exact exists_block_2_21 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h22) ho hnp
  rcases Nat.lt_or_ge n 42 with h42 | h42
  · exact exists_block_22_41 n h22 (Nat.lt_succ_iff.mp h42) ho hnp
  rcases Nat.lt_or_ge n 62 with h62 | h62
  · exact exists_block_42_61 n h42 (Nat.lt_succ_iff.mp h62) ho hnp
  rcases Nat.lt_or_ge n 82 with h82 | h82
  · exact exists_block_62_81 n h62 (Nat.lt_succ_iff.mp h82) ho hnp
  rcases Nat.lt_or_ge n 102 with h102 | h102
  · exact exists_block_82_101 n h82 (Nat.lt_succ_iff.mp h102) ho hnp
  rcases Nat.lt_or_ge n 122 with h122 | h122
  · exact exists_block_102_121 n h102 (Nat.lt_succ_iff.mp h122) ho hnp
  rcases Nat.lt_or_ge n 142 with h142 | h142
  · exact exists_block_122_141 n h122 (Nat.lt_succ_iff.mp h142) ho hnp
  exact exists_block_142_151 n h142 hN ho hnp

def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n ≤ 151 → Odd n → ¬ n.Prime → ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p) ^ 2 < 4 * n

def H2 : Prop :=
  ∀ n : ℕ, 151 < n → Odd n → ¬ n.Prime → ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p) ^ 2 < 4 * n

theorem H1_holds : H1 := by
  intro n hn hN ho hnp
  exact exists_of_range n hn hN ho hnp

theorem main : H1 → H2 → OMA.R_oeis_a189025_R1.H2 := by
  intro h1 h2 n hl ho hnp
  rcases Nat.lt_or_ge 151 n with h | h
  · exact h2 n h ho hnp
  · exact h1 n hl h ho hnp

end OMA.R_oeis_a189025_R1_H2_R1
