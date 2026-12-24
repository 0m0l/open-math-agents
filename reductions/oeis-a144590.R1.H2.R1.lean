import OMAReductions.R_oeis_a144590_R1
import Mathlib

/-
  Explicit witnesses for primes p with 5 ≤ p ≤ 600 of H2 of oeis-a144590.R1.
  The leftover is the same statement for primes p > 600.
-/

namespace OMA.R_oeis_a144590_R1_H2_R1

private theorem exists_5 (hp : Nat.Prime 5) (h1 : ¬ (5 - 2).Prime) (h2 : ¬ (5 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 5 :=
  absurd (by norm_num) h1
private theorem exists_6 (hp : Nat.Prime 6) (h1 : ¬ (6 - 2).Prime) (h2 : ¬ (6 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 6 :=
  absurd hp (by norm_num)
private theorem exists_7 (hp : Nat.Prime 7) (h1 : ¬ (7 - 2).Prime) (h2 : ¬ (7 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 7 :=
  absurd (by norm_num) h1
private theorem exists_8 (hp : Nat.Prime 8) (h1 : ¬ (8 - 2).Prime) (h2 : ¬ (8 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 8 :=
  absurd hp (by norm_num)
private theorem exists_9 (hp : Nat.Prime 9) (h1 : ¬ (9 - 2).Prime) (h2 : ¬ (9 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 9 :=
  absurd hp (by norm_num)
private theorem exists_10 (hp : Nat.Prime 10) (h1 : ¬ (10 - 2).Prime) (h2 : ¬ (10 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 10 :=
  absurd hp (by norm_num)
private theorem exists_11 (hp : Nat.Prime 11) (h1 : ¬ (11 - 2).Prime) (h2 : ¬ (11 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 11 :=
  absurd (by norm_num) h2
private theorem exists_12 (hp : Nat.Prime 12) (h1 : ¬ (12 - 2).Prime) (h2 : ¬ (12 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 12 :=
  absurd hp (by norm_num)
private theorem exists_13 (hp : Nat.Prime 13) (h1 : ¬ (13 - 2).Prime) (h2 : ¬ (13 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 13 :=
  absurd (by norm_num) h1
private theorem exists_14 (hp : Nat.Prime 14) (h1 : ¬ (14 - 2).Prime) (h2 : ¬ (14 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 14 :=
  absurd hp (by norm_num)
private theorem exists_15 (hp : Nat.Prime 15) (h1 : ¬ (15 - 2).Prime) (h2 : ¬ (15 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 15 :=
  absurd hp (by norm_num)
private theorem exists_16 (hp : Nat.Prime 16) (h1 : ¬ (16 - 2).Prime) (h2 : ¬ (16 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 16 :=
  absurd hp (by norm_num)
private theorem exists_17 (hp : Nat.Prime 17) (h1 : ¬ (17 - 2).Prime) (h2 : ¬ (17 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 17 :=
  absurd (by norm_num) h2
private theorem exists_18 (hp : Nat.Prime 18) (h1 : ¬ (18 - 2).Prime) (h2 : ¬ (18 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 18 :=
  absurd hp (by norm_num)
private theorem exists_19 (hp : Nat.Prime 19) (h1 : ¬ (19 - 2).Prime) (h2 : ¬ (19 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 19 :=
  absurd (by norm_num) h1
private theorem exists_20 (hp : Nat.Prime 20) (h1 : ¬ (20 - 2).Prime) (h2 : ¬ (20 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 20 :=
  absurd hp (by norm_num)
private theorem exists_21 (hp : Nat.Prime 21) (h1 : ¬ (21 - 2).Prime) (h2 : ¬ (21 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 21 :=
  absurd hp (by norm_num)
private theorem exists_22 (hp : Nat.Prime 22) (h1 : ¬ (22 - 2).Prime) (h2 : ¬ (22 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 22 :=
  absurd hp (by norm_num)
private theorem exists_23 (hp : Nat.Prime 23) (h1 : ¬ (23 - 2).Prime) (h2 : ¬ (23 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 23 :=
  absurd (by norm_num) h2
private theorem exists_24 (hp : Nat.Prime 24) (h1 : ¬ (24 - 2).Prime) (h2 : ¬ (24 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 24 :=
  absurd hp (by norm_num)
private theorem exists_25 (hp : Nat.Prime 25) (h1 : ¬ (25 - 2).Prime) (h2 : ¬ (25 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 25 :=
  absurd hp (by norm_num)
private theorem exists_26 (hp : Nat.Prime 26) (h1 : ¬ (26 - 2).Prime) (h2 : ¬ (26 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 26 :=
  absurd hp (by norm_num)
private theorem exists_27 (hp : Nat.Prime 27) (h1 : ¬ (27 - 2).Prime) (h2 : ¬ (27 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 27 :=
  absurd hp (by norm_num)
private theorem exists_28 (hp : Nat.Prime 28) (h1 : ¬ (28 - 2).Prime) (h2 : ¬ (28 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 28 :=
  absurd hp (by norm_num)
private theorem exists_29 (hp : Nat.Prime 29) (h1 : ¬ (29 - 2).Prime) (h2 : ¬ (29 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 29 :=
  absurd (by norm_num) h2
private theorem exists_30 (hp : Nat.Prime 30) (h1 : ¬ (30 - 2).Prime) (h2 : ¬ (30 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 30 :=
  absurd hp (by norm_num)
private theorem exists_31 (hp : Nat.Prime 31) (h1 : ¬ (31 - 2).Prime) (h2 : ¬ (31 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 31 :=
  absurd (by norm_num) h1
private theorem exists_32 (hp : Nat.Prime 32) (h1 : ¬ (32 - 2).Prime) (h2 : ¬ (32 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 32 :=
  absurd hp (by norm_num)
private theorem exists_33 (hp : Nat.Prime 33) (h1 : ¬ (33 - 2).Prime) (h2 : ¬ (33 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 33 :=
  absurd hp (by norm_num)
private theorem exists_34 (hp : Nat.Prime 34) (h1 : ¬ (34 - 2).Prime) (h2 : ¬ (34 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 34 :=
  absurd hp (by norm_num)
private theorem exists_35 (hp : Nat.Prime 35) (h1 : ¬ (35 - 2).Prime) (h2 : ¬ (35 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 35 :=
  absurd hp (by norm_num)
private theorem exists_36 (hp : Nat.Prime 36) (h1 : ¬ (36 - 2).Prime) (h2 : ¬ (36 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 36 :=
  absurd hp (by norm_num)
private theorem exists_37 (hp : Nat.Prime 37) (h1 : ¬ (37 - 2).Prime) (h2 : ¬ (37 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 37 :=
  absurd (by norm_num) h2
private theorem exists_38 (hp : Nat.Prime 38) (h1 : ¬ (38 - 2).Prime) (h2 : ¬ (38 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 38 :=
  absurd hp (by norm_num)
private theorem exists_39 (hp : Nat.Prime 39) (h1 : ¬ (39 - 2).Prime) (h2 : ¬ (39 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 39 :=
  absurd hp (by norm_num)
private theorem exists_40 (hp : Nat.Prime 40) (h1 : ¬ (40 - 2).Prime) (h2 : ¬ (40 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 40 :=
  absurd hp (by norm_num)
private theorem exists_41 (hp : Nat.Prime 41) (h1 : ¬ (41 - 2).Prime) (h2 : ¬ (41 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 41 :=
  ⟨29, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_42 (hp : Nat.Prime 42) (h1 : ¬ (42 - 2).Prime) (h2 : ¬ (42 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 42 :=
  absurd hp (by norm_num)
private theorem exists_43 (hp : Nat.Prime 43) (h1 : ¬ (43 - 2).Prime) (h2 : ¬ (43 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 43 :=
  absurd (by norm_num) h1
private theorem exists_44 (hp : Nat.Prime 44) (h1 : ¬ (44 - 2).Prime) (h2 : ¬ (44 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 44 :=
  absurd hp (by norm_num)
private theorem exists_45 (hp : Nat.Prime 45) (h1 : ¬ (45 - 2).Prime) (h2 : ¬ (45 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 45 :=
  absurd hp (by norm_num)
private theorem exists_46 (hp : Nat.Prime 46) (h1 : ¬ (46 - 2).Prime) (h2 : ¬ (46 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 46 :=
  absurd hp (by norm_num)
private theorem exists_47 (hp : Nat.Prime 47) (h1 : ¬ (47 - 2).Prime) (h2 : ¬ (47 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 47 :=
  absurd (by norm_num) h2
private theorem exists_48 (hp : Nat.Prime 48) (h1 : ¬ (48 - 2).Prime) (h2 : ¬ (48 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 48 :=
  absurd hp (by norm_num)
private theorem exists_49 (hp : Nat.Prime 49) (h1 : ¬ (49 - 2).Prime) (h2 : ¬ (49 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 49 :=
  absurd hp (by norm_num)
private theorem exists_50 (hp : Nat.Prime 50) (h1 : ¬ (50 - 2).Prime) (h2 : ¬ (50 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 50 :=
  absurd hp (by norm_num)
private theorem exists_51 (hp : Nat.Prime 51) (h1 : ¬ (51 - 2).Prime) (h2 : ¬ (51 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 51 :=
  absurd hp (by norm_num)
private theorem exists_52 (hp : Nat.Prime 52) (h1 : ¬ (52 - 2).Prime) (h2 : ¬ (52 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 52 :=
  absurd hp (by norm_num)
private theorem exists_53 (hp : Nat.Prime 53) (h1 : ¬ (53 - 2).Prime) (h2 : ¬ (53 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 53 :=
  absurd (by norm_num) h2
private theorem exists_54 (hp : Nat.Prime 54) (h1 : ¬ (54 - 2).Prime) (h2 : ¬ (54 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 54 :=
  absurd hp (by norm_num)
private theorem exists_55 (hp : Nat.Prime 55) (h1 : ¬ (55 - 2).Prime) (h2 : ¬ (55 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 55 :=
  absurd hp (by norm_num)
private theorem exists_56 (hp : Nat.Prime 56) (h1 : ¬ (56 - 2).Prime) (h2 : ¬ (56 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 56 :=
  absurd hp (by norm_num)
private theorem exists_57 (hp : Nat.Prime 57) (h1 : ¬ (57 - 2).Prime) (h2 : ¬ (57 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 57 :=
  absurd hp (by norm_num)
private theorem exists_58 (hp : Nat.Prime 58) (h1 : ¬ (58 - 2).Prime) (h2 : ¬ (58 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 58 :=
  absurd hp (by norm_num)
private theorem exists_59 (hp : Nat.Prime 59) (h1 : ¬ (59 - 2).Prime) (h2 : ¬ (59 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 59 :=
  absurd (by norm_num) h2
private theorem exists_60 (hp : Nat.Prime 60) (h1 : ¬ (60 - 2).Prime) (h2 : ¬ (60 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 60 :=
  absurd hp (by norm_num)
private theorem exists_61 (hp : Nat.Prime 61) (h1 : ¬ (61 - 2).Prime) (h2 : ¬ (61 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 61 :=
  absurd (by norm_num) h1
private theorem exists_62 (hp : Nat.Prime 62) (h1 : ¬ (62 - 2).Prime) (h2 : ¬ (62 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 62 :=
  absurd hp (by norm_num)
private theorem exists_63 (hp : Nat.Prime 63) (h1 : ¬ (63 - 2).Prime) (h2 : ¬ (63 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 63 :=
  absurd hp (by norm_num)
private theorem exists_64 (hp : Nat.Prime 64) (h1 : ¬ (64 - 2).Prime) (h2 : ¬ (64 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 64 :=
  absurd hp (by norm_num)
private theorem exists_65 (hp : Nat.Prime 65) (h1 : ¬ (65 - 2).Prime) (h2 : ¬ (65 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 65 :=
  absurd hp (by norm_num)
private theorem exists_66 (hp : Nat.Prime 66) (h1 : ¬ (66 - 2).Prime) (h2 : ¬ (66 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 66 :=
  absurd hp (by norm_num)
private theorem exists_67 (hp : Nat.Prime 67) (h1 : ¬ (67 - 2).Prime) (h2 : ¬ (67 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 67 :=
  absurd (by norm_num) h2
private theorem exists_68 (hp : Nat.Prime 68) (h1 : ¬ (68 - 2).Prime) (h2 : ¬ (68 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 68 :=
  absurd hp (by norm_num)
private theorem exists_69 (hp : Nat.Prime 69) (h1 : ¬ (69 - 2).Prime) (h2 : ¬ (69 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 69 :=
  absurd hp (by norm_num)
private theorem exists_70 (hp : Nat.Prime 70) (h1 : ¬ (70 - 2).Prime) (h2 : ¬ (70 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 70 :=
  absurd hp (by norm_num)
private theorem exists_71 (hp : Nat.Prime 71) (h1 : ¬ (71 - 2).Prime) (h2 : ¬ (71 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 71 :=
  ⟨59, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_72 (hp : Nat.Prime 72) (h1 : ¬ (72 - 2).Prime) (h2 : ¬ (72 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 72 :=
  absurd hp (by norm_num)
private theorem exists_73 (hp : Nat.Prime 73) (h1 : ¬ (73 - 2).Prime) (h2 : ¬ (73 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 73 :=
  absurd (by norm_num) h1
private theorem exists_74 (hp : Nat.Prime 74) (h1 : ¬ (74 - 2).Prime) (h2 : ¬ (74 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 74 :=
  absurd hp (by norm_num)
private theorem exists_75 (hp : Nat.Prime 75) (h1 : ¬ (75 - 2).Prime) (h2 : ¬ (75 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 75 :=
  absurd hp (by norm_num)
private theorem exists_76 (hp : Nat.Prime 76) (h1 : ¬ (76 - 2).Prime) (h2 : ¬ (76 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 76 :=
  absurd hp (by norm_num)
private theorem exists_77 (hp : Nat.Prime 77) (h1 : ¬ (77 - 2).Prime) (h2 : ¬ (77 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 77 :=
  absurd hp (by norm_num)
private theorem exists_78 (hp : Nat.Prime 78) (h1 : ¬ (78 - 2).Prime) (h2 : ¬ (78 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 78 :=
  absurd hp (by norm_num)
private theorem exists_79 (hp : Nat.Prime 79) (h1 : ¬ (79 - 2).Prime) (h2 : ¬ (79 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 79 :=
  absurd (by norm_num) h2
private theorem exists_80 (hp : Nat.Prime 80) (h1 : ¬ (80 - 2).Prime) (h2 : ¬ (80 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 80 :=
  absurd hp (by norm_num)
private theorem exists_81 (hp : Nat.Prime 81) (h1 : ¬ (81 - 2).Prime) (h2 : ¬ (81 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 81 :=
  absurd hp (by norm_num)
private theorem exists_82 (hp : Nat.Prime 82) (h1 : ¬ (82 - 2).Prime) (h2 : ¬ (82 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 82 :=
  absurd hp (by norm_num)
private theorem exists_83 (hp : Nat.Prime 83) (h1 : ¬ (83 - 2).Prime) (h2 : ¬ (83 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 83 :=
  ⟨71, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_84 (hp : Nat.Prime 84) (h1 : ¬ (84 - 2).Prime) (h2 : ¬ (84 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 84 :=
  absurd hp (by norm_num)
private theorem exists_85 (hp : Nat.Prime 85) (h1 : ¬ (85 - 2).Prime) (h2 : ¬ (85 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 85 :=
  absurd hp (by norm_num)
private theorem exists_86 (hp : Nat.Prime 86) (h1 : ¬ (86 - 2).Prime) (h2 : ¬ (86 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 86 :=
  absurd hp (by norm_num)
private theorem exists_87 (hp : Nat.Prime 87) (h1 : ¬ (87 - 2).Prime) (h2 : ¬ (87 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 87 :=
  absurd hp (by norm_num)
private theorem exists_88 (hp : Nat.Prime 88) (h1 : ¬ (88 - 2).Prime) (h2 : ¬ (88 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 88 :=
  absurd hp (by norm_num)
private theorem exists_89 (hp : Nat.Prime 89) (h1 : ¬ (89 - 2).Prime) (h2 : ¬ (89 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 89 :=
  absurd (by norm_num) h2
private theorem exists_90 (hp : Nat.Prime 90) (h1 : ¬ (90 - 2).Prime) (h2 : ¬ (90 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 90 :=
  absurd hp (by norm_num)
private theorem exists_91 (hp : Nat.Prime 91) (h1 : ¬ (91 - 2).Prime) (h2 : ¬ (91 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 91 :=
  absurd hp (by norm_num)
private theorem exists_92 (hp : Nat.Prime 92) (h1 : ¬ (92 - 2).Prime) (h2 : ¬ (92 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 92 :=
  absurd hp (by norm_num)
private theorem exists_93 (hp : Nat.Prime 93) (h1 : ¬ (93 - 2).Prime) (h2 : ¬ (93 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 93 :=
  absurd hp (by norm_num)
private theorem exists_94 (hp : Nat.Prime 94) (h1 : ¬ (94 - 2).Prime) (h2 : ¬ (94 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 94 :=
  absurd hp (by norm_num)
private theorem exists_95 (hp : Nat.Prime 95) (h1 : ¬ (95 - 2).Prime) (h2 : ¬ (95 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 95 :=
  absurd hp (by norm_num)
private theorem exists_96 (hp : Nat.Prime 96) (h1 : ¬ (96 - 2).Prime) (h2 : ¬ (96 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 96 :=
  absurd hp (by norm_num)
private theorem exists_97 (hp : Nat.Prime 97) (h1 : ¬ (97 - 2).Prime) (h2 : ¬ (97 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 97 :=
  ⟨67, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_98 (hp : Nat.Prime 98) (h1 : ¬ (98 - 2).Prime) (h2 : ¬ (98 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 98 :=
  absurd hp (by norm_num)
private theorem exists_99 (hp : Nat.Prime 99) (h1 : ¬ (99 - 2).Prime) (h2 : ¬ (99 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 99 :=
  absurd hp (by norm_num)
private theorem exists_100 (hp : Nat.Prime 100) (h1 : ¬ (100 - 2).Prime) (h2 : ¬ (100 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 100 :=
  absurd hp (by norm_num)
private theorem exists_101 (hp : Nat.Prime 101) (h1 : ¬ (101 - 2).Prime) (h2 : ¬ (101 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 101 :=
  ⟨89, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_102 (hp : Nat.Prime 102) (h1 : ¬ (102 - 2).Prime) (h2 : ¬ (102 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 102 :=
  absurd hp (by norm_num)
private theorem exists_103 (hp : Nat.Prime 103) (h1 : ¬ (103 - 2).Prime) (h2 : ¬ (103 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 103 :=
  absurd (by norm_num) h1
private theorem exists_104 (hp : Nat.Prime 104) (h1 : ¬ (104 - 2).Prime) (h2 : ¬ (104 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 104 :=
  absurd hp (by norm_num)
private theorem exists_105 (hp : Nat.Prime 105) (h1 : ¬ (105 - 2).Prime) (h2 : ¬ (105 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 105 :=
  absurd hp (by norm_num)
private theorem exists_106 (hp : Nat.Prime 106) (h1 : ¬ (106 - 2).Prime) (h2 : ¬ (106 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 106 :=
  absurd hp (by norm_num)
private theorem exists_107 (hp : Nat.Prime 107) (h1 : ¬ (107 - 2).Prime) (h2 : ¬ (107 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 107 :=
  absurd (by norm_num) h2
private theorem exists_108 (hp : Nat.Prime 108) (h1 : ¬ (108 - 2).Prime) (h2 : ¬ (108 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 108 :=
  absurd hp (by norm_num)
private theorem exists_109 (hp : Nat.Prime 109) (h1 : ¬ (109 - 2).Prime) (h2 : ¬ (109 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 109 :=
  absurd (by norm_num) h1
private theorem exists_110 (hp : Nat.Prime 110) (h1 : ¬ (110 - 2).Prime) (h2 : ¬ (110 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 110 :=
  absurd hp (by norm_num)
private theorem exists_111 (hp : Nat.Prime 111) (h1 : ¬ (111 - 2).Prime) (h2 : ¬ (111 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 111 :=
  absurd hp (by norm_num)
private theorem exists_112 (hp : Nat.Prime 112) (h1 : ¬ (112 - 2).Prime) (h2 : ¬ (112 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 112 :=
  absurd hp (by norm_num)
private theorem exists_113 (hp : Nat.Prime 113) (h1 : ¬ (113 - 2).Prime) (h2 : ¬ (113 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 113 :=
  absurd (by norm_num) h2
private theorem exists_114 (hp : Nat.Prime 114) (h1 : ¬ (114 - 2).Prime) (h2 : ¬ (114 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 114 :=
  absurd hp (by norm_num)
private theorem exists_115 (hp : Nat.Prime 115) (h1 : ¬ (115 - 2).Prime) (h2 : ¬ (115 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 115 :=
  absurd hp (by norm_num)
private theorem exists_116 (hp : Nat.Prime 116) (h1 : ¬ (116 - 2).Prime) (h2 : ¬ (116 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 116 :=
  absurd hp (by norm_num)
private theorem exists_117 (hp : Nat.Prime 117) (h1 : ¬ (117 - 2).Prime) (h2 : ¬ (117 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 117 :=
  absurd hp (by norm_num)
private theorem exists_118 (hp : Nat.Prime 118) (h1 : ¬ (118 - 2).Prime) (h2 : ¬ (118 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 118 :=
  absurd hp (by norm_num)
private theorem exists_119 (hp : Nat.Prime 119) (h1 : ¬ (119 - 2).Prime) (h2 : ¬ (119 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 119 :=
  absurd hp (by norm_num)
private theorem exists_120 (hp : Nat.Prime 120) (h1 : ¬ (120 - 2).Prime) (h2 : ¬ (120 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 120 :=
  absurd hp (by norm_num)
private theorem exists_121 (hp : Nat.Prime 121) (h1 : ¬ (121 - 2).Prime) (h2 : ¬ (121 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 121 :=
  absurd hp (by norm_num)
private theorem exists_122 (hp : Nat.Prime 122) (h1 : ¬ (122 - 2).Prime) (h2 : ¬ (122 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 122 :=
  absurd hp (by norm_num)
private theorem exists_123 (hp : Nat.Prime 123) (h1 : ¬ (123 - 2).Prime) (h2 : ¬ (123 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 123 :=
  absurd hp (by norm_num)
private theorem exists_124 (hp : Nat.Prime 124) (h1 : ¬ (124 - 2).Prime) (h2 : ¬ (124 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 124 :=
  absurd hp (by norm_num)
private theorem exists_125 (hp : Nat.Prime 125) (h1 : ¬ (125 - 2).Prime) (h2 : ¬ (125 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 125 :=
  absurd hp (by norm_num)
private theorem exists_126 (hp : Nat.Prime 126) (h1 : ¬ (126 - 2).Prime) (h2 : ¬ (126 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 126 :=
  absurd hp (by norm_num)
private theorem exists_127 (hp : Nat.Prime 127) (h1 : ¬ (127 - 2).Prime) (h2 : ¬ (127 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 127 :=
  ⟨107, 4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_128 (hp : Nat.Prime 128) (h1 : ¬ (128 - 2).Prime) (h2 : ¬ (128 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 128 :=
  absurd hp (by norm_num)
private theorem exists_129 (hp : Nat.Prime 129) (h1 : ¬ (129 - 2).Prime) (h2 : ¬ (129 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 129 :=
  absurd hp (by norm_num)
private theorem exists_130 (hp : Nat.Prime 130) (h1 : ¬ (130 - 2).Prime) (h2 : ¬ (130 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 130 :=
  absurd hp (by norm_num)
private theorem exists_131 (hp : Nat.Prime 131) (h1 : ¬ (131 - 2).Prime) (h2 : ¬ (131 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 131 :=
  ⟨101, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_132 (hp : Nat.Prime 132) (h1 : ¬ (132 - 2).Prime) (h2 : ¬ (132 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 132 :=
  absurd hp (by norm_num)
private theorem exists_133 (hp : Nat.Prime 133) (h1 : ¬ (133 - 2).Prime) (h2 : ¬ (133 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 133 :=
  absurd hp (by norm_num)
private theorem exists_134 (hp : Nat.Prime 134) (h1 : ¬ (134 - 2).Prime) (h2 : ¬ (134 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 134 :=
  absurd hp (by norm_num)
private theorem exists_135 (hp : Nat.Prime 135) (h1 : ¬ (135 - 2).Prime) (h2 : ¬ (135 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 135 :=
  absurd hp (by norm_num)
private theorem exists_136 (hp : Nat.Prime 136) (h1 : ¬ (136 - 2).Prime) (h2 : ¬ (136 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 136 :=
  absurd hp (by norm_num)
private theorem exists_137 (hp : Nat.Prime 137) (h1 : ¬ (137 - 2).Prime) (h2 : ¬ (137 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 137 :=
  absurd (by norm_num) h2
private theorem exists_138 (hp : Nat.Prime 138) (h1 : ¬ (138 - 2).Prime) (h2 : ¬ (138 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 138 :=
  absurd hp (by norm_num)
private theorem exists_139 (hp : Nat.Prime 139) (h1 : ¬ (139 - 2).Prime) (h2 : ¬ (139 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 139 :=
  absurd (by norm_num) h1
private theorem exists_140 (hp : Nat.Prime 140) (h1 : ¬ (140 - 2).Prime) (h2 : ¬ (140 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 140 :=
  absurd hp (by norm_num)
private theorem exists_141 (hp : Nat.Prime 141) (h1 : ¬ (141 - 2).Prime) (h2 : ¬ (141 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 141 :=
  absurd hp (by norm_num)
private theorem exists_142 (hp : Nat.Prime 142) (h1 : ¬ (142 - 2).Prime) (h2 : ¬ (142 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 142 :=
  absurd hp (by norm_num)
private theorem exists_143 (hp : Nat.Prime 143) (h1 : ¬ (143 - 2).Prime) (h2 : ¬ (143 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 143 :=
  absurd hp (by norm_num)
private theorem exists_144 (hp : Nat.Prime 144) (h1 : ¬ (144 - 2).Prime) (h2 : ¬ (144 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 144 :=
  absurd hp (by norm_num)
private theorem exists_145 (hp : Nat.Prime 145) (h1 : ¬ (145 - 2).Prime) (h2 : ¬ (145 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 145 :=
  absurd hp (by norm_num)
private theorem exists_146 (hp : Nat.Prime 146) (h1 : ¬ (146 - 2).Prime) (h2 : ¬ (146 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 146 :=
  absurd hp (by norm_num)
private theorem exists_147 (hp : Nat.Prime 147) (h1 : ¬ (147 - 2).Prime) (h2 : ¬ (147 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 147 :=
  absurd hp (by norm_num)
private theorem exists_148 (hp : Nat.Prime 148) (h1 : ¬ (148 - 2).Prime) (h2 : ¬ (148 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 148 :=
  absurd hp (by norm_num)
private theorem exists_149 (hp : Nat.Prime 149) (h1 : ¬ (149 - 2).Prime) (h2 : ¬ (149 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 149 :=
  ⟨137, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_150 (hp : Nat.Prime 150) (h1 : ¬ (150 - 2).Prime) (h2 : ¬ (150 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 150 :=
  absurd hp (by norm_num)
private theorem exists_151 (hp : Nat.Prime 151) (h1 : ¬ (151 - 2).Prime) (h2 : ¬ (151 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 151 :=
  absurd (by norm_num) h1
private theorem exists_152 (hp : Nat.Prime 152) (h1 : ¬ (152 - 2).Prime) (h2 : ¬ (152 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 152 :=
  absurd hp (by norm_num)
private theorem exists_153 (hp : Nat.Prime 153) (h1 : ¬ (153 - 2).Prime) (h2 : ¬ (153 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 153 :=
  absurd hp (by norm_num)
private theorem exists_154 (hp : Nat.Prime 154) (h1 : ¬ (154 - 2).Prime) (h2 : ¬ (154 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 154 :=
  absurd hp (by norm_num)
private theorem exists_155 (hp : Nat.Prime 155) (h1 : ¬ (155 - 2).Prime) (h2 : ¬ (155 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 155 :=
  absurd hp (by norm_num)
private theorem exists_156 (hp : Nat.Prime 156) (h1 : ¬ (156 - 2).Prime) (h2 : ¬ (156 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 156 :=
  absurd hp (by norm_num)
private theorem exists_157 (hp : Nat.Prime 157) (h1 : ¬ (157 - 2).Prime) (h2 : ¬ (157 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 157 :=
  absurd (by norm_num) h2
private theorem exists_158 (hp : Nat.Prime 158) (h1 : ¬ (158 - 2).Prime) (h2 : ¬ (158 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 158 :=
  absurd hp (by norm_num)
private theorem exists_159 (hp : Nat.Prime 159) (h1 : ¬ (159 - 2).Prime) (h2 : ¬ (159 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 159 :=
  absurd hp (by norm_num)
private theorem exists_160 (hp : Nat.Prime 160) (h1 : ¬ (160 - 2).Prime) (h2 : ¬ (160 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 160 :=
  absurd hp (by norm_num)
private theorem exists_161 (hp : Nat.Prime 161) (h1 : ¬ (161 - 2).Prime) (h2 : ¬ (161 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 161 :=
  absurd hp (by norm_num)
private theorem exists_162 (hp : Nat.Prime 162) (h1 : ¬ (162 - 2).Prime) (h2 : ¬ (162 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 162 :=
  absurd hp (by norm_num)
private theorem exists_163 (hp : Nat.Prime 163) (h1 : ¬ (163 - 2).Prime) (h2 : ¬ (163 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 163 :=
  absurd (by norm_num) h2
private theorem exists_164 (hp : Nat.Prime 164) (h1 : ¬ (164 - 2).Prime) (h2 : ¬ (164 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 164 :=
  absurd hp (by norm_num)
private theorem exists_165 (hp : Nat.Prime 165) (h1 : ¬ (165 - 2).Prime) (h2 : ¬ (165 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 165 :=
  absurd hp (by norm_num)
private theorem exists_166 (hp : Nat.Prime 166) (h1 : ¬ (166 - 2).Prime) (h2 : ¬ (166 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 166 :=
  absurd hp (by norm_num)
private theorem exists_167 (hp : Nat.Prime 167) (h1 : ¬ (167 - 2).Prime) (h2 : ¬ (167 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 167 :=
  ⟨137, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_168 (hp : Nat.Prime 168) (h1 : ¬ (168 - 2).Prime) (h2 : ¬ (168 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 168 :=
  absurd hp (by norm_num)
private theorem exists_169 (hp : Nat.Prime 169) (h1 : ¬ (169 - 2).Prime) (h2 : ¬ (169 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 169 :=
  absurd hp (by norm_num)
private theorem exists_170 (hp : Nat.Prime 170) (h1 : ¬ (170 - 2).Prime) (h2 : ¬ (170 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 170 :=
  absurd hp (by norm_num)
private theorem exists_171 (hp : Nat.Prime 171) (h1 : ¬ (171 - 2).Prime) (h2 : ¬ (171 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 171 :=
  absurd hp (by norm_num)
private theorem exists_172 (hp : Nat.Prime 172) (h1 : ¬ (172 - 2).Prime) (h2 : ¬ (172 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 172 :=
  absurd hp (by norm_num)
private theorem exists_173 (hp : Nat.Prime 173) (h1 : ¬ (173 - 2).Prime) (h2 : ¬ (173 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 173 :=
  absurd (by norm_num) h2
private theorem exists_174 (hp : Nat.Prime 174) (h1 : ¬ (174 - 2).Prime) (h2 : ¬ (174 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 174 :=
  absurd hp (by norm_num)
private theorem exists_175 (hp : Nat.Prime 175) (h1 : ¬ (175 - 2).Prime) (h2 : ¬ (175 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 175 :=
  absurd hp (by norm_num)
private theorem exists_176 (hp : Nat.Prime 176) (h1 : ¬ (176 - 2).Prime) (h2 : ¬ (176 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 176 :=
  absurd hp (by norm_num)
private theorem exists_177 (hp : Nat.Prime 177) (h1 : ¬ (177 - 2).Prime) (h2 : ¬ (177 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 177 :=
  absurd hp (by norm_num)
private theorem exists_178 (hp : Nat.Prime 178) (h1 : ¬ (178 - 2).Prime) (h2 : ¬ (178 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 178 :=
  absurd hp (by norm_num)
private theorem exists_179 (hp : Nat.Prime 179) (h1 : ¬ (179 - 2).Prime) (h2 : ¬ (179 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 179 :=
  absurd (by norm_num) h2
private theorem exists_180 (hp : Nat.Prime 180) (h1 : ¬ (180 - 2).Prime) (h2 : ¬ (180 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 180 :=
  absurd hp (by norm_num)
private theorem exists_181 (hp : Nat.Prime 181) (h1 : ¬ (181 - 2).Prime) (h2 : ¬ (181 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 181 :=
  absurd (by norm_num) h1
private theorem exists_182 (hp : Nat.Prime 182) (h1 : ¬ (182 - 2).Prime) (h2 : ¬ (182 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 182 :=
  absurd hp (by norm_num)
private theorem exists_183 (hp : Nat.Prime 183) (h1 : ¬ (183 - 2).Prime) (h2 : ¬ (183 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 183 :=
  absurd hp (by norm_num)
private theorem exists_184 (hp : Nat.Prime 184) (h1 : ¬ (184 - 2).Prime) (h2 : ¬ (184 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 184 :=
  absurd hp (by norm_num)
private theorem exists_185 (hp : Nat.Prime 185) (h1 : ¬ (185 - 2).Prime) (h2 : ¬ (185 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 185 :=
  absurd hp (by norm_num)
private theorem exists_186 (hp : Nat.Prime 186) (h1 : ¬ (186 - 2).Prime) (h2 : ¬ (186 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 186 :=
  absurd hp (by norm_num)
private theorem exists_187 (hp : Nat.Prime 187) (h1 : ¬ (187 - 2).Prime) (h2 : ¬ (187 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 187 :=
  absurd hp (by norm_num)
private theorem exists_188 (hp : Nat.Prime 188) (h1 : ¬ (188 - 2).Prime) (h2 : ¬ (188 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 188 :=
  absurd hp (by norm_num)
private theorem exists_189 (hp : Nat.Prime 189) (h1 : ¬ (189 - 2).Prime) (h2 : ¬ (189 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 189 :=
  absurd hp (by norm_num)
private theorem exists_190 (hp : Nat.Prime 190) (h1 : ¬ (190 - 2).Prime) (h2 : ¬ (190 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 190 :=
  absurd hp (by norm_num)
private theorem exists_191 (hp : Nat.Prime 191) (h1 : ¬ (191 - 2).Prime) (h2 : ¬ (191 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 191 :=
  ⟨179, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_192 (hp : Nat.Prime 192) (h1 : ¬ (192 - 2).Prime) (h2 : ¬ (192 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 192 :=
  absurd hp (by norm_num)
private theorem exists_193 (hp : Nat.Prime 193) (h1 : ¬ (193 - 2).Prime) (h2 : ¬ (193 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 193 :=
  absurd (by norm_num) h1
private theorem exists_194 (hp : Nat.Prime 194) (h1 : ¬ (194 - 2).Prime) (h2 : ¬ (194 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 194 :=
  absurd hp (by norm_num)
private theorem exists_195 (hp : Nat.Prime 195) (h1 : ¬ (195 - 2).Prime) (h2 : ¬ (195 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 195 :=
  absurd hp (by norm_num)
private theorem exists_196 (hp : Nat.Prime 196) (h1 : ¬ (196 - 2).Prime) (h2 : ¬ (196 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 196 :=
  absurd hp (by norm_num)
private theorem exists_197 (hp : Nat.Prime 197) (h1 : ¬ (197 - 2).Prime) (h2 : ¬ (197 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 197 :=
  absurd (by norm_num) h2
private theorem exists_198 (hp : Nat.Prime 198) (h1 : ¬ (198 - 2).Prime) (h2 : ¬ (198 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 198 :=
  absurd hp (by norm_num)
private theorem exists_199 (hp : Nat.Prime 199) (h1 : ¬ (199 - 2).Prime) (h2 : ¬ (199 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 199 :=
  absurd (by norm_num) h1
private theorem exists_200 (hp : Nat.Prime 200) (h1 : ¬ (200 - 2).Prime) (h2 : ¬ (200 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 200 :=
  absurd hp (by norm_num)
private theorem exists_201 (hp : Nat.Prime 201) (h1 : ¬ (201 - 2).Prime) (h2 : ¬ (201 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 201 :=
  absurd hp (by norm_num)
private theorem exists_202 (hp : Nat.Prime 202) (h1 : ¬ (202 - 2).Prime) (h2 : ¬ (202 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 202 :=
  absurd hp (by norm_num)
private theorem exists_203 (hp : Nat.Prime 203) (h1 : ¬ (203 - 2).Prime) (h2 : ¬ (203 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 203 :=
  absurd hp (by norm_num)
private theorem exists_204 (hp : Nat.Prime 204) (h1 : ¬ (204 - 2).Prime) (h2 : ¬ (204 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 204 :=
  absurd hp (by norm_num)
private theorem exists_205 (hp : Nat.Prime 205) (h1 : ¬ (205 - 2).Prime) (h2 : ¬ (205 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 205 :=
  absurd hp (by norm_num)
private theorem exists_206 (hp : Nat.Prime 206) (h1 : ¬ (206 - 2).Prime) (h2 : ¬ (206 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 206 :=
  absurd hp (by norm_num)
private theorem exists_207 (hp : Nat.Prime 207) (h1 : ¬ (207 - 2).Prime) (h2 : ¬ (207 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 207 :=
  absurd hp (by norm_num)
private theorem exists_208 (hp : Nat.Prime 208) (h1 : ¬ (208 - 2).Prime) (h2 : ¬ (208 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 208 :=
  absurd hp (by norm_num)
private theorem exists_209 (hp : Nat.Prime 209) (h1 : ¬ (209 - 2).Prime) (h2 : ¬ (209 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 209 :=
  absurd hp (by norm_num)
private theorem exists_210 (hp : Nat.Prime 210) (h1 : ¬ (210 - 2).Prime) (h2 : ¬ (210 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 210 :=
  absurd hp (by norm_num)
private theorem exists_211 (hp : Nat.Prime 211) (h1 : ¬ (211 - 2).Prime) (h2 : ¬ (211 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 211 :=
  ⟨199, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_212 (hp : Nat.Prime 212) (h1 : ¬ (212 - 2).Prime) (h2 : ¬ (212 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 212 :=
  absurd hp (by norm_num)
private theorem exists_213 (hp : Nat.Prime 213) (h1 : ¬ (213 - 2).Prime) (h2 : ¬ (213 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 213 :=
  absurd hp (by norm_num)
private theorem exists_214 (hp : Nat.Prime 214) (h1 : ¬ (214 - 2).Prime) (h2 : ¬ (214 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 214 :=
  absurd hp (by norm_num)
private theorem exists_215 (hp : Nat.Prime 215) (h1 : ¬ (215 - 2).Prime) (h2 : ¬ (215 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 215 :=
  absurd hp (by norm_num)
private theorem exists_216 (hp : Nat.Prime 216) (h1 : ¬ (216 - 2).Prime) (h2 : ¬ (216 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 216 :=
  absurd hp (by norm_num)
private theorem exists_217 (hp : Nat.Prime 217) (h1 : ¬ (217 - 2).Prime) (h2 : ¬ (217 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 217 :=
  absurd hp (by norm_num)
private theorem exists_218 (hp : Nat.Prime 218) (h1 : ¬ (218 - 2).Prime) (h2 : ¬ (218 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 218 :=
  absurd hp (by norm_num)
private theorem exists_219 (hp : Nat.Prime 219) (h1 : ¬ (219 - 2).Prime) (h2 : ¬ (219 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 219 :=
  absurd hp (by norm_num)
private theorem exists_220 (hp : Nat.Prime 220) (h1 : ¬ (220 - 2).Prime) (h2 : ¬ (220 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 220 :=
  absurd hp (by norm_num)
private theorem exists_221 (hp : Nat.Prime 221) (h1 : ¬ (221 - 2).Prime) (h2 : ¬ (221 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 221 :=
  absurd hp (by norm_num)
private theorem exists_222 (hp : Nat.Prime 222) (h1 : ¬ (222 - 2).Prime) (h2 : ¬ (222 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 222 :=
  absurd hp (by norm_num)
private theorem exists_223 (hp : Nat.Prime 223) (h1 : ¬ (223 - 2).Prime) (h2 : ¬ (223 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 223 :=
  ⟨211, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_224 (hp : Nat.Prime 224) (h1 : ¬ (224 - 2).Prime) (h2 : ¬ (224 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 224 :=
  absurd hp (by norm_num)
private theorem exists_225 (hp : Nat.Prime 225) (h1 : ¬ (225 - 2).Prime) (h2 : ¬ (225 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 225 :=
  absurd hp (by norm_num)
private theorem exists_226 (hp : Nat.Prime 226) (h1 : ¬ (226 - 2).Prime) (h2 : ¬ (226 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 226 :=
  absurd hp (by norm_num)
private theorem exists_227 (hp : Nat.Prime 227) (h1 : ¬ (227 - 2).Prime) (h2 : ¬ (227 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 227 :=
  ⟨197, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_228 (hp : Nat.Prime 228) (h1 : ¬ (228 - 2).Prime) (h2 : ¬ (228 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 228 :=
  absurd hp (by norm_num)
private theorem exists_229 (hp : Nat.Prime 229) (h1 : ¬ (229 - 2).Prime) (h2 : ¬ (229 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 229 :=
  absurd (by norm_num) h1
private theorem exists_230 (hp : Nat.Prime 230) (h1 : ¬ (230 - 2).Prime) (h2 : ¬ (230 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 230 :=
  absurd hp (by norm_num)
private theorem exists_231 (hp : Nat.Prime 231) (h1 : ¬ (231 - 2).Prime) (h2 : ¬ (231 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 231 :=
  absurd hp (by norm_num)
private theorem exists_232 (hp : Nat.Prime 232) (h1 : ¬ (232 - 2).Prime) (h2 : ¬ (232 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 232 :=
  absurd hp (by norm_num)
private theorem exists_233 (hp : Nat.Prime 233) (h1 : ¬ (233 - 2).Prime) (h2 : ¬ (233 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 233 :=
  absurd (by norm_num) h2
private theorem exists_234 (hp : Nat.Prime 234) (h1 : ¬ (234 - 2).Prime) (h2 : ¬ (234 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 234 :=
  absurd hp (by norm_num)
private theorem exists_235 (hp : Nat.Prime 235) (h1 : ¬ (235 - 2).Prime) (h2 : ¬ (235 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 235 :=
  absurd hp (by norm_num)
private theorem exists_236 (hp : Nat.Prime 236) (h1 : ¬ (236 - 2).Prime) (h2 : ¬ (236 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 236 :=
  absurd hp (by norm_num)
private theorem exists_237 (hp : Nat.Prime 237) (h1 : ¬ (237 - 2).Prime) (h2 : ¬ (237 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 237 :=
  absurd hp (by norm_num)
private theorem exists_238 (hp : Nat.Prime 238) (h1 : ¬ (238 - 2).Prime) (h2 : ¬ (238 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 238 :=
  absurd hp (by norm_num)
private theorem exists_239 (hp : Nat.Prime 239) (h1 : ¬ (239 - 2).Prime) (h2 : ¬ (239 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 239 :=
  absurd (by norm_num) h2
private theorem exists_240 (hp : Nat.Prime 240) (h1 : ¬ (240 - 2).Prime) (h2 : ¬ (240 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 240 :=
  absurd hp (by norm_num)
private theorem exists_241 (hp : Nat.Prime 241) (h1 : ¬ (241 - 2).Prime) (h2 : ¬ (241 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 241 :=
  absurd (by norm_num) h1
private theorem exists_242 (hp : Nat.Prime 242) (h1 : ¬ (242 - 2).Prime) (h2 : ¬ (242 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 242 :=
  absurd hp (by norm_num)
private theorem exists_243 (hp : Nat.Prime 243) (h1 : ¬ (243 - 2).Prime) (h2 : ¬ (243 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 243 :=
  absurd hp (by norm_num)
private theorem exists_244 (hp : Nat.Prime 244) (h1 : ¬ (244 - 2).Prime) (h2 : ¬ (244 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 244 :=
  absurd hp (by norm_num)
private theorem exists_245 (hp : Nat.Prime 245) (h1 : ¬ (245 - 2).Prime) (h2 : ¬ (245 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 245 :=
  absurd hp (by norm_num)
private theorem exists_246 (hp : Nat.Prime 246) (h1 : ¬ (246 - 2).Prime) (h2 : ¬ (246 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 246 :=
  absurd hp (by norm_num)
private theorem exists_247 (hp : Nat.Prime 247) (h1 : ¬ (247 - 2).Prime) (h2 : ¬ (247 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 247 :=
  absurd hp (by norm_num)
private theorem exists_248 (hp : Nat.Prime 248) (h1 : ¬ (248 - 2).Prime) (h2 : ¬ (248 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 248 :=
  absurd hp (by norm_num)
private theorem exists_249 (hp : Nat.Prime 249) (h1 : ¬ (249 - 2).Prime) (h2 : ¬ (249 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 249 :=
  absurd hp (by norm_num)
private theorem exists_250 (hp : Nat.Prime 250) (h1 : ¬ (250 - 2).Prime) (h2 : ¬ (250 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 250 :=
  absurd hp (by norm_num)
private theorem exists_251 (hp : Nat.Prime 251) (h1 : ¬ (251 - 2).Prime) (h2 : ¬ (251 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 251 :=
  ⟨239, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_252 (hp : Nat.Prime 252) (h1 : ¬ (252 - 2).Prime) (h2 : ¬ (252 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 252 :=
  absurd hp (by norm_num)
private theorem exists_253 (hp : Nat.Prime 253) (h1 : ¬ (253 - 2).Prime) (h2 : ¬ (253 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 253 :=
  absurd hp (by norm_num)
private theorem exists_254 (hp : Nat.Prime 254) (h1 : ¬ (254 - 2).Prime) (h2 : ¬ (254 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 254 :=
  absurd hp (by norm_num)
private theorem exists_255 (hp : Nat.Prime 255) (h1 : ¬ (255 - 2).Prime) (h2 : ¬ (255 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 255 :=
  absurd hp (by norm_num)
private theorem exists_256 (hp : Nat.Prime 256) (h1 : ¬ (256 - 2).Prime) (h2 : ¬ (256 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 256 :=
  absurd hp (by norm_num)
private theorem exists_257 (hp : Nat.Prime 257) (h1 : ¬ (257 - 2).Prime) (h2 : ¬ (257 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 257 :=
  absurd (by norm_num) h2
private theorem exists_258 (hp : Nat.Prime 258) (h1 : ¬ (258 - 2).Prime) (h2 : ¬ (258 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 258 :=
  absurd hp (by norm_num)
private theorem exists_259 (hp : Nat.Prime 259) (h1 : ¬ (259 - 2).Prime) (h2 : ¬ (259 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 259 :=
  absurd hp (by norm_num)
private theorem exists_260 (hp : Nat.Prime 260) (h1 : ¬ (260 - 2).Prime) (h2 : ¬ (260 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 260 :=
  absurd hp (by norm_num)
private theorem exists_261 (hp : Nat.Prime 261) (h1 : ¬ (261 - 2).Prime) (h2 : ¬ (261 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 261 :=
  absurd hp (by norm_num)
private theorem exists_262 (hp : Nat.Prime 262) (h1 : ¬ (262 - 2).Prime) (h2 : ¬ (262 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 262 :=
  absurd hp (by norm_num)
private theorem exists_263 (hp : Nat.Prime 263) (h1 : ¬ (263 - 2).Prime) (h2 : ¬ (263 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 263 :=
  absurd (by norm_num) h2
private theorem exists_264 (hp : Nat.Prime 264) (h1 : ¬ (264 - 2).Prime) (h2 : ¬ (264 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 264 :=
  absurd hp (by norm_num)
private theorem exists_265 (hp : Nat.Prime 265) (h1 : ¬ (265 - 2).Prime) (h2 : ¬ (265 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 265 :=
  absurd hp (by norm_num)
private theorem exists_266 (hp : Nat.Prime 266) (h1 : ¬ (266 - 2).Prime) (h2 : ¬ (266 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 266 :=
  absurd hp (by norm_num)
private theorem exists_267 (hp : Nat.Prime 267) (h1 : ¬ (267 - 2).Prime) (h2 : ¬ (267 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 267 :=
  absurd hp (by norm_num)
private theorem exists_268 (hp : Nat.Prime 268) (h1 : ¬ (268 - 2).Prime) (h2 : ¬ (268 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 268 :=
  absurd hp (by norm_num)
private theorem exists_269 (hp : Nat.Prime 269) (h1 : ¬ (269 - 2).Prime) (h2 : ¬ (269 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 269 :=
  absurd (by norm_num) h2
private theorem exists_270 (hp : Nat.Prime 270) (h1 : ¬ (270 - 2).Prime) (h2 : ¬ (270 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 270 :=
  absurd hp (by norm_num)
private theorem exists_271 (hp : Nat.Prime 271) (h1 : ¬ (271 - 2).Prime) (h2 : ¬ (271 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 271 :=
  absurd (by norm_num) h1
private theorem exists_272 (hp : Nat.Prime 272) (h1 : ¬ (272 - 2).Prime) (h2 : ¬ (272 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 272 :=
  absurd hp (by norm_num)
private theorem exists_273 (hp : Nat.Prime 273) (h1 : ¬ (273 - 2).Prime) (h2 : ¬ (273 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 273 :=
  absurd hp (by norm_num)
private theorem exists_274 (hp : Nat.Prime 274) (h1 : ¬ (274 - 2).Prime) (h2 : ¬ (274 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 274 :=
  absurd hp (by norm_num)
private theorem exists_275 (hp : Nat.Prime 275) (h1 : ¬ (275 - 2).Prime) (h2 : ¬ (275 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 275 :=
  absurd hp (by norm_num)
private theorem exists_276 (hp : Nat.Prime 276) (h1 : ¬ (276 - 2).Prime) (h2 : ¬ (276 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 276 :=
  absurd hp (by norm_num)
private theorem exists_277 (hp : Nat.Prime 277) (h1 : ¬ (277 - 2).Prime) (h2 : ¬ (277 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 277 :=
  absurd (by norm_num) h2
private theorem exists_278 (hp : Nat.Prime 278) (h1 : ¬ (278 - 2).Prime) (h2 : ¬ (278 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 278 :=
  absurd hp (by norm_num)
private theorem exists_279 (hp : Nat.Prime 279) (h1 : ¬ (279 - 2).Prime) (h2 : ¬ (279 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 279 :=
  absurd hp (by norm_num)
private theorem exists_280 (hp : Nat.Prime 280) (h1 : ¬ (280 - 2).Prime) (h2 : ¬ (280 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 280 :=
  absurd hp (by norm_num)
private theorem exists_281 (hp : Nat.Prime 281) (h1 : ¬ (281 - 2).Prime) (h2 : ¬ (281 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 281 :=
  ⟨269, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_282 (hp : Nat.Prime 282) (h1 : ¬ (282 - 2).Prime) (h2 : ¬ (282 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 282 :=
  absurd hp (by norm_num)
private theorem exists_283 (hp : Nat.Prime 283) (h1 : ¬ (283 - 2).Prime) (h2 : ¬ (283 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 283 :=
  absurd (by norm_num) h1
private theorem exists_284 (hp : Nat.Prime 284) (h1 : ¬ (284 - 2).Prime) (h2 : ¬ (284 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 284 :=
  absurd hp (by norm_num)
private theorem exists_285 (hp : Nat.Prime 285) (h1 : ¬ (285 - 2).Prime) (h2 : ¬ (285 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 285 :=
  absurd hp (by norm_num)
private theorem exists_286 (hp : Nat.Prime 286) (h1 : ¬ (286 - 2).Prime) (h2 : ¬ (286 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 286 :=
  absurd hp (by norm_num)
private theorem exists_287 (hp : Nat.Prime 287) (h1 : ¬ (287 - 2).Prime) (h2 : ¬ (287 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 287 :=
  absurd hp (by norm_num)
private theorem exists_288 (hp : Nat.Prime 288) (h1 : ¬ (288 - 2).Prime) (h2 : ¬ (288 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 288 :=
  absurd hp (by norm_num)
private theorem exists_289 (hp : Nat.Prime 289) (h1 : ¬ (289 - 2).Prime) (h2 : ¬ (289 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 289 :=
  absurd hp (by norm_num)
private theorem exists_290 (hp : Nat.Prime 290) (h1 : ¬ (290 - 2).Prime) (h2 : ¬ (290 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 290 :=
  absurd hp (by norm_num)
private theorem exists_291 (hp : Nat.Prime 291) (h1 : ¬ (291 - 2).Prime) (h2 : ¬ (291 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 291 :=
  absurd hp (by norm_num)
private theorem exists_292 (hp : Nat.Prime 292) (h1 : ¬ (292 - 2).Prime) (h2 : ¬ (292 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 292 :=
  absurd hp (by norm_num)
private theorem exists_293 (hp : Nat.Prime 293) (h1 : ¬ (293 - 2).Prime) (h2 : ¬ (293 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 293 :=
  ⟨281, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_294 (hp : Nat.Prime 294) (h1 : ¬ (294 - 2).Prime) (h2 : ¬ (294 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 294 :=
  absurd hp (by norm_num)
private theorem exists_295 (hp : Nat.Prime 295) (h1 : ¬ (295 - 2).Prime) (h2 : ¬ (295 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 295 :=
  absurd hp (by norm_num)
private theorem exists_296 (hp : Nat.Prime 296) (h1 : ¬ (296 - 2).Prime) (h2 : ¬ (296 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 296 :=
  absurd hp (by norm_num)
private theorem exists_297 (hp : Nat.Prime 297) (h1 : ¬ (297 - 2).Prime) (h2 : ¬ (297 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 297 :=
  absurd hp (by norm_num)
private theorem exists_298 (hp : Nat.Prime 298) (h1 : ¬ (298 - 2).Prime) (h2 : ¬ (298 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 298 :=
  absurd hp (by norm_num)
private theorem exists_299 (hp : Nat.Prime 299) (h1 : ¬ (299 - 2).Prime) (h2 : ¬ (299 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 299 :=
  absurd hp (by norm_num)
private theorem exists_300 (hp : Nat.Prime 300) (h1 : ¬ (300 - 2).Prime) (h2 : ¬ (300 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 300 :=
  absurd hp (by norm_num)
private theorem exists_301 (hp : Nat.Prime 301) (h1 : ¬ (301 - 2).Prime) (h2 : ¬ (301 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 301 :=
  absurd hp (by norm_num)
private theorem exists_302 (hp : Nat.Prime 302) (h1 : ¬ (302 - 2).Prime) (h2 : ¬ (302 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 302 :=
  absurd hp (by norm_num)
private theorem exists_303 (hp : Nat.Prime 303) (h1 : ¬ (303 - 2).Prime) (h2 : ¬ (303 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 303 :=
  absurd hp (by norm_num)
private theorem exists_304 (hp : Nat.Prime 304) (h1 : ¬ (304 - 2).Prime) (h2 : ¬ (304 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 304 :=
  absurd hp (by norm_num)
private theorem exists_305 (hp : Nat.Prime 305) (h1 : ¬ (305 - 2).Prime) (h2 : ¬ (305 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 305 :=
  absurd hp (by norm_num)
private theorem exists_306 (hp : Nat.Prime 306) (h1 : ¬ (306 - 2).Prime) (h2 : ¬ (306 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 306 :=
  absurd hp (by norm_num)
private theorem exists_307 (hp : Nat.Prime 307) (h1 : ¬ (307 - 2).Prime) (h2 : ¬ (307 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 307 :=
  ⟨277, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_308 (hp : Nat.Prime 308) (h1 : ¬ (308 - 2).Prime) (h2 : ¬ (308 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 308 :=
  absurd hp (by norm_num)
private theorem exists_309 (hp : Nat.Prime 309) (h1 : ¬ (309 - 2).Prime) (h2 : ¬ (309 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 309 :=
  absurd hp (by norm_num)
private theorem exists_310 (hp : Nat.Prime 310) (h1 : ¬ (310 - 2).Prime) (h2 : ¬ (310 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 310 :=
  absurd hp (by norm_num)
private theorem exists_311 (hp : Nat.Prime 311) (h1 : ¬ (311 - 2).Prime) (h2 : ¬ (311 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 311 :=
  ⟨281, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_312 (hp : Nat.Prime 312) (h1 : ¬ (312 - 2).Prime) (h2 : ¬ (312 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 312 :=
  absurd hp (by norm_num)
private theorem exists_313 (hp : Nat.Prime 313) (h1 : ¬ (313 - 2).Prime) (h2 : ¬ (313 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 313 :=
  absurd (by norm_num) h1
private theorem exists_314 (hp : Nat.Prime 314) (h1 : ¬ (314 - 2).Prime) (h2 : ¬ (314 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 314 :=
  absurd hp (by norm_num)
private theorem exists_315 (hp : Nat.Prime 315) (h1 : ¬ (315 - 2).Prime) (h2 : ¬ (315 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 315 :=
  absurd hp (by norm_num)
private theorem exists_316 (hp : Nat.Prime 316) (h1 : ¬ (316 - 2).Prime) (h2 : ¬ (316 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 316 :=
  absurd hp (by norm_num)
private theorem exists_317 (hp : Nat.Prime 317) (h1 : ¬ (317 - 2).Prime) (h2 : ¬ (317 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 317 :=
  absurd (by norm_num) h2
private theorem exists_318 (hp : Nat.Prime 318) (h1 : ¬ (318 - 2).Prime) (h2 : ¬ (318 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 318 :=
  absurd hp (by norm_num)
private theorem exists_319 (hp : Nat.Prime 319) (h1 : ¬ (319 - 2).Prime) (h2 : ¬ (319 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 319 :=
  absurd hp (by norm_num)
private theorem exists_320 (hp : Nat.Prime 320) (h1 : ¬ (320 - 2).Prime) (h2 : ¬ (320 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 320 :=
  absurd hp (by norm_num)
private theorem exists_321 (hp : Nat.Prime 321) (h1 : ¬ (321 - 2).Prime) (h2 : ¬ (321 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 321 :=
  absurd hp (by norm_num)
private theorem exists_322 (hp : Nat.Prime 322) (h1 : ¬ (322 - 2).Prime) (h2 : ¬ (322 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 322 :=
  absurd hp (by norm_num)
private theorem exists_323 (hp : Nat.Prime 323) (h1 : ¬ (323 - 2).Prime) (h2 : ¬ (323 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 323 :=
  absurd hp (by norm_num)
private theorem exists_324 (hp : Nat.Prime 324) (h1 : ¬ (324 - 2).Prime) (h2 : ¬ (324 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 324 :=
  absurd hp (by norm_num)
private theorem exists_325 (hp : Nat.Prime 325) (h1 : ¬ (325 - 2).Prime) (h2 : ¬ (325 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 325 :=
  absurd hp (by norm_num)
private theorem exists_326 (hp : Nat.Prime 326) (h1 : ¬ (326 - 2).Prime) (h2 : ¬ (326 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 326 :=
  absurd hp (by norm_num)
private theorem exists_327 (hp : Nat.Prime 327) (h1 : ¬ (327 - 2).Prime) (h2 : ¬ (327 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 327 :=
  absurd hp (by norm_num)
private theorem exists_328 (hp : Nat.Prime 328) (h1 : ¬ (328 - 2).Prime) (h2 : ¬ (328 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 328 :=
  absurd hp (by norm_num)
private theorem exists_329 (hp : Nat.Prime 329) (h1 : ¬ (329 - 2).Prime) (h2 : ¬ (329 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 329 :=
  absurd hp (by norm_num)
private theorem exists_330 (hp : Nat.Prime 330) (h1 : ¬ (330 - 2).Prime) (h2 : ¬ (330 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 330 :=
  absurd hp (by norm_num)
private theorem exists_331 (hp : Nat.Prime 331) (h1 : ¬ (331 - 2).Prime) (h2 : ¬ (331 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 331 :=
  ⟨311, 4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_332 (hp : Nat.Prime 332) (h1 : ¬ (332 - 2).Prime) (h2 : ¬ (332 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 332 :=
  absurd hp (by norm_num)
private theorem exists_333 (hp : Nat.Prime 333) (h1 : ¬ (333 - 2).Prime) (h2 : ¬ (333 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 333 :=
  absurd hp (by norm_num)
private theorem exists_334 (hp : Nat.Prime 334) (h1 : ¬ (334 - 2).Prime) (h2 : ¬ (334 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 334 :=
  absurd hp (by norm_num)
private theorem exists_335 (hp : Nat.Prime 335) (h1 : ¬ (335 - 2).Prime) (h2 : ¬ (335 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 335 :=
  absurd hp (by norm_num)
private theorem exists_336 (hp : Nat.Prime 336) (h1 : ¬ (336 - 2).Prime) (h2 : ¬ (336 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 336 :=
  absurd hp (by norm_num)
private theorem exists_337 (hp : Nat.Prime 337) (h1 : ¬ (337 - 2).Prime) (h2 : ¬ (337 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 337 :=
  absurd (by norm_num) h2
private theorem exists_338 (hp : Nat.Prime 338) (h1 : ¬ (338 - 2).Prime) (h2 : ¬ (338 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 338 :=
  absurd hp (by norm_num)
private theorem exists_339 (hp : Nat.Prime 339) (h1 : ¬ (339 - 2).Prime) (h2 : ¬ (339 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 339 :=
  absurd hp (by norm_num)
private theorem exists_340 (hp : Nat.Prime 340) (h1 : ¬ (340 - 2).Prime) (h2 : ¬ (340 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 340 :=
  absurd hp (by norm_num)
private theorem exists_341 (hp : Nat.Prime 341) (h1 : ¬ (341 - 2).Prime) (h2 : ¬ (341 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 341 :=
  absurd hp (by norm_num)
private theorem exists_342 (hp : Nat.Prime 342) (h1 : ¬ (342 - 2).Prime) (h2 : ¬ (342 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 342 :=
  absurd hp (by norm_num)
private theorem exists_343 (hp : Nat.Prime 343) (h1 : ¬ (343 - 2).Prime) (h2 : ¬ (343 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 343 :=
  absurd hp (by norm_num)
private theorem exists_344 (hp : Nat.Prime 344) (h1 : ¬ (344 - 2).Prime) (h2 : ¬ (344 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 344 :=
  absurd hp (by norm_num)
private theorem exists_345 (hp : Nat.Prime 345) (h1 : ¬ (345 - 2).Prime) (h2 : ¬ (345 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 345 :=
  absurd hp (by norm_num)
private theorem exists_346 (hp : Nat.Prime 346) (h1 : ¬ (346 - 2).Prime) (h2 : ¬ (346 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 346 :=
  absurd hp (by norm_num)
private theorem exists_347 (hp : Nat.Prime 347) (h1 : ¬ (347 - 2).Prime) (h2 : ¬ (347 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 347 :=
  ⟨317, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_348 (hp : Nat.Prime 348) (h1 : ¬ (348 - 2).Prime) (h2 : ¬ (348 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 348 :=
  absurd hp (by norm_num)
private theorem exists_349 (hp : Nat.Prime 349) (h1 : ¬ (349 - 2).Prime) (h2 : ¬ (349 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 349 :=
  absurd (by norm_num) h1
private theorem exists_350 (hp : Nat.Prime 350) (h1 : ¬ (350 - 2).Prime) (h2 : ¬ (350 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 350 :=
  absurd hp (by norm_num)
private theorem exists_351 (hp : Nat.Prime 351) (h1 : ¬ (351 - 2).Prime) (h2 : ¬ (351 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 351 :=
  absurd hp (by norm_num)
private theorem exists_352 (hp : Nat.Prime 352) (h1 : ¬ (352 - 2).Prime) (h2 : ¬ (352 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 352 :=
  absurd hp (by norm_num)
private theorem exists_353 (hp : Nat.Prime 353) (h1 : ¬ (353 - 2).Prime) (h2 : ¬ (353 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 353 :=
  absurd (by norm_num) h2
private theorem exists_354 (hp : Nat.Prime 354) (h1 : ¬ (354 - 2).Prime) (h2 : ¬ (354 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 354 :=
  absurd hp (by norm_num)
private theorem exists_355 (hp : Nat.Prime 355) (h1 : ¬ (355 - 2).Prime) (h2 : ¬ (355 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 355 :=
  absurd hp (by norm_num)
private theorem exists_356 (hp : Nat.Prime 356) (h1 : ¬ (356 - 2).Prime) (h2 : ¬ (356 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 356 :=
  absurd hp (by norm_num)
private theorem exists_357 (hp : Nat.Prime 357) (h1 : ¬ (357 - 2).Prime) (h2 : ¬ (357 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 357 :=
  absurd hp (by norm_num)
private theorem exists_358 (hp : Nat.Prime 358) (h1 : ¬ (358 - 2).Prime) (h2 : ¬ (358 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 358 :=
  absurd hp (by norm_num)
private theorem exists_359 (hp : Nat.Prime 359) (h1 : ¬ (359 - 2).Prime) (h2 : ¬ (359 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 359 :=
  absurd (by norm_num) h2
private theorem exists_360 (hp : Nat.Prime 360) (h1 : ¬ (360 - 2).Prime) (h2 : ¬ (360 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 360 :=
  absurd hp (by norm_num)
private theorem exists_361 (hp : Nat.Prime 361) (h1 : ¬ (361 - 2).Prime) (h2 : ¬ (361 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 361 :=
  absurd hp (by norm_num)
private theorem exists_362 (hp : Nat.Prime 362) (h1 : ¬ (362 - 2).Prime) (h2 : ¬ (362 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 362 :=
  absurd hp (by norm_num)
private theorem exists_363 (hp : Nat.Prime 363) (h1 : ¬ (363 - 2).Prime) (h2 : ¬ (363 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 363 :=
  absurd hp (by norm_num)
private theorem exists_364 (hp : Nat.Prime 364) (h1 : ¬ (364 - 2).Prime) (h2 : ¬ (364 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 364 :=
  absurd hp (by norm_num)
private theorem exists_365 (hp : Nat.Prime 365) (h1 : ¬ (365 - 2).Prime) (h2 : ¬ (365 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 365 :=
  absurd hp (by norm_num)
private theorem exists_366 (hp : Nat.Prime 366) (h1 : ¬ (366 - 2).Prime) (h2 : ¬ (366 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 366 :=
  absurd hp (by norm_num)
private theorem exists_367 (hp : Nat.Prime 367) (h1 : ¬ (367 - 2).Prime) (h2 : ¬ (367 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 367 :=
  ⟨347, 4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_368 (hp : Nat.Prime 368) (h1 : ¬ (368 - 2).Prime) (h2 : ¬ (368 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 368 :=
  absurd hp (by norm_num)
private theorem exists_369 (hp : Nat.Prime 369) (h1 : ¬ (369 - 2).Prime) (h2 : ¬ (369 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 369 :=
  absurd hp (by norm_num)
private theorem exists_370 (hp : Nat.Prime 370) (h1 : ¬ (370 - 2).Prime) (h2 : ¬ (370 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 370 :=
  absurd hp (by norm_num)
private theorem exists_371 (hp : Nat.Prime 371) (h1 : ¬ (371 - 2).Prime) (h2 : ¬ (371 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 371 :=
  absurd hp (by norm_num)
private theorem exists_372 (hp : Nat.Prime 372) (h1 : ¬ (372 - 2).Prime) (h2 : ¬ (372 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 372 :=
  absurd hp (by norm_num)
private theorem exists_373 (hp : Nat.Prime 373) (h1 : ¬ (373 - 2).Prime) (h2 : ¬ (373 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 373 :=
  absurd (by norm_num) h2
private theorem exists_374 (hp : Nat.Prime 374) (h1 : ¬ (374 - 2).Prime) (h2 : ¬ (374 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 374 :=
  absurd hp (by norm_num)
private theorem exists_375 (hp : Nat.Prime 375) (h1 : ¬ (375 - 2).Prime) (h2 : ¬ (375 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 375 :=
  absurd hp (by norm_num)
private theorem exists_376 (hp : Nat.Prime 376) (h1 : ¬ (376 - 2).Prime) (h2 : ¬ (376 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 376 :=
  absurd hp (by norm_num)
private theorem exists_377 (hp : Nat.Prime 377) (h1 : ¬ (377 - 2).Prime) (h2 : ¬ (377 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 377 :=
  absurd hp (by norm_num)
private theorem exists_378 (hp : Nat.Prime 378) (h1 : ¬ (378 - 2).Prime) (h2 : ¬ (378 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 378 :=
  absurd hp (by norm_num)
private theorem exists_379 (hp : Nat.Prime 379) (h1 : ¬ (379 - 2).Prime) (h2 : ¬ (379 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 379 :=
  absurd (by norm_num) h2
private theorem exists_380 (hp : Nat.Prime 380) (h1 : ¬ (380 - 2).Prime) (h2 : ¬ (380 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 380 :=
  absurd hp (by norm_num)
private theorem exists_381 (hp : Nat.Prime 381) (h1 : ¬ (381 - 2).Prime) (h2 : ¬ (381 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 381 :=
  absurd hp (by norm_num)
private theorem exists_382 (hp : Nat.Prime 382) (h1 : ¬ (382 - 2).Prime) (h2 : ¬ (382 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 382 :=
  absurd hp (by norm_num)
private theorem exists_383 (hp : Nat.Prime 383) (h1 : ¬ (383 - 2).Prime) (h2 : ¬ (383 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 383 :=
  ⟨353, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_384 (hp : Nat.Prime 384) (h1 : ¬ (384 - 2).Prime) (h2 : ¬ (384 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 384 :=
  absurd hp (by norm_num)
private theorem exists_385 (hp : Nat.Prime 385) (h1 : ¬ (385 - 2).Prime) (h2 : ¬ (385 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 385 :=
  absurd hp (by norm_num)
private theorem exists_386 (hp : Nat.Prime 386) (h1 : ¬ (386 - 2).Prime) (h2 : ¬ (386 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 386 :=
  absurd hp (by norm_num)
private theorem exists_387 (hp : Nat.Prime 387) (h1 : ¬ (387 - 2).Prime) (h2 : ¬ (387 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 387 :=
  absurd hp (by norm_num)
private theorem exists_388 (hp : Nat.Prime 388) (h1 : ¬ (388 - 2).Prime) (h2 : ¬ (388 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 388 :=
  absurd hp (by norm_num)
private theorem exists_389 (hp : Nat.Prime 389) (h1 : ¬ (389 - 2).Prime) (h2 : ¬ (389 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 389 :=
  absurd (by norm_num) h2
private theorem exists_390 (hp : Nat.Prime 390) (h1 : ¬ (390 - 2).Prime) (h2 : ¬ (390 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 390 :=
  absurd hp (by norm_num)
private theorem exists_391 (hp : Nat.Prime 391) (h1 : ¬ (391 - 2).Prime) (h2 : ¬ (391 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 391 :=
  absurd hp (by norm_num)
private theorem exists_392 (hp : Nat.Prime 392) (h1 : ¬ (392 - 2).Prime) (h2 : ¬ (392 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 392 :=
  absurd hp (by norm_num)
private theorem exists_393 (hp : Nat.Prime 393) (h1 : ¬ (393 - 2).Prime) (h2 : ¬ (393 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 393 :=
  absurd hp (by norm_num)
private theorem exists_394 (hp : Nat.Prime 394) (h1 : ¬ (394 - 2).Prime) (h2 : ¬ (394 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 394 :=
  absurd hp (by norm_num)
private theorem exists_395 (hp : Nat.Prime 395) (h1 : ¬ (395 - 2).Prime) (h2 : ¬ (395 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 395 :=
  absurd hp (by norm_num)
private theorem exists_396 (hp : Nat.Prime 396) (h1 : ¬ (396 - 2).Prime) (h2 : ¬ (396 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 396 :=
  absurd hp (by norm_num)
private theorem exists_397 (hp : Nat.Prime 397) (h1 : ¬ (397 - 2).Prime) (h2 : ¬ (397 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 397 :=
  ⟨367, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_398 (hp : Nat.Prime 398) (h1 : ¬ (398 - 2).Prime) (h2 : ¬ (398 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 398 :=
  absurd hp (by norm_num)
private theorem exists_399 (hp : Nat.Prime 399) (h1 : ¬ (399 - 2).Prime) (h2 : ¬ (399 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 399 :=
  absurd hp (by norm_num)
private theorem exists_400 (hp : Nat.Prime 400) (h1 : ¬ (400 - 2).Prime) (h2 : ¬ (400 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 400 :=
  absurd hp (by norm_num)
private theorem exists_401 (hp : Nat.Prime 401) (h1 : ¬ (401 - 2).Prime) (h2 : ¬ (401 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 401 :=
  ⟨389, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_402 (hp : Nat.Prime 402) (h1 : ¬ (402 - 2).Prime) (h2 : ¬ (402 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 402 :=
  absurd hp (by norm_num)
private theorem exists_403 (hp : Nat.Prime 403) (h1 : ¬ (403 - 2).Prime) (h2 : ¬ (403 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 403 :=
  absurd hp (by norm_num)
private theorem exists_404 (hp : Nat.Prime 404) (h1 : ¬ (404 - 2).Prime) (h2 : ¬ (404 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 404 :=
  absurd hp (by norm_num)
private theorem exists_405 (hp : Nat.Prime 405) (h1 : ¬ (405 - 2).Prime) (h2 : ¬ (405 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 405 :=
  absurd hp (by norm_num)
private theorem exists_406 (hp : Nat.Prime 406) (h1 : ¬ (406 - 2).Prime) (h2 : ¬ (406 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 406 :=
  absurd hp (by norm_num)
private theorem exists_407 (hp : Nat.Prime 407) (h1 : ¬ (407 - 2).Prime) (h2 : ¬ (407 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 407 :=
  absurd hp (by norm_num)
private theorem exists_408 (hp : Nat.Prime 408) (h1 : ¬ (408 - 2).Prime) (h2 : ¬ (408 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 408 :=
  absurd hp (by norm_num)
private theorem exists_409 (hp : Nat.Prime 409) (h1 : ¬ (409 - 2).Prime) (h2 : ¬ (409 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 409 :=
  ⟨397, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_410 (hp : Nat.Prime 410) (h1 : ¬ (410 - 2).Prime) (h2 : ¬ (410 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 410 :=
  absurd hp (by norm_num)
private theorem exists_411 (hp : Nat.Prime 411) (h1 : ¬ (411 - 2).Prime) (h2 : ¬ (411 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 411 :=
  absurd hp (by norm_num)
private theorem exists_412 (hp : Nat.Prime 412) (h1 : ¬ (412 - 2).Prime) (h2 : ¬ (412 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 412 :=
  absurd hp (by norm_num)
private theorem exists_413 (hp : Nat.Prime 413) (h1 : ¬ (413 - 2).Prime) (h2 : ¬ (413 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 413 :=
  absurd hp (by norm_num)
private theorem exists_414 (hp : Nat.Prime 414) (h1 : ¬ (414 - 2).Prime) (h2 : ¬ (414 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 414 :=
  absurd hp (by norm_num)
private theorem exists_415 (hp : Nat.Prime 415) (h1 : ¬ (415 - 2).Prime) (h2 : ¬ (415 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 415 :=
  absurd hp (by norm_num)
private theorem exists_416 (hp : Nat.Prime 416) (h1 : ¬ (416 - 2).Prime) (h2 : ¬ (416 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 416 :=
  absurd hp (by norm_num)
private theorem exists_417 (hp : Nat.Prime 417) (h1 : ¬ (417 - 2).Prime) (h2 : ¬ (417 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 417 :=
  absurd hp (by norm_num)
private theorem exists_418 (hp : Nat.Prime 418) (h1 : ¬ (418 - 2).Prime) (h2 : ¬ (418 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 418 :=
  absurd hp (by norm_num)
private theorem exists_419 (hp : Nat.Prime 419) (h1 : ¬ (419 - 2).Prime) (h2 : ¬ (419 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 419 :=
  ⟨389, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_420 (hp : Nat.Prime 420) (h1 : ¬ (420 - 2).Prime) (h2 : ¬ (420 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 420 :=
  absurd hp (by norm_num)
private theorem exists_421 (hp : Nat.Prime 421) (h1 : ¬ (421 - 2).Prime) (h2 : ¬ (421 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 421 :=
  absurd (by norm_num) h1
private theorem exists_422 (hp : Nat.Prime 422) (h1 : ¬ (422 - 2).Prime) (h2 : ¬ (422 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 422 :=
  absurd hp (by norm_num)
private theorem exists_423 (hp : Nat.Prime 423) (h1 : ¬ (423 - 2).Prime) (h2 : ¬ (423 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 423 :=
  absurd hp (by norm_num)
private theorem exists_424 (hp : Nat.Prime 424) (h1 : ¬ (424 - 2).Prime) (h2 : ¬ (424 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 424 :=
  absurd hp (by norm_num)
private theorem exists_425 (hp : Nat.Prime 425) (h1 : ¬ (425 - 2).Prime) (h2 : ¬ (425 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 425 :=
  absurd hp (by norm_num)
private theorem exists_426 (hp : Nat.Prime 426) (h1 : ¬ (426 - 2).Prime) (h2 : ¬ (426 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 426 :=
  absurd hp (by norm_num)
private theorem exists_427 (hp : Nat.Prime 427) (h1 : ¬ (427 - 2).Prime) (h2 : ¬ (427 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 427 :=
  absurd hp (by norm_num)
private theorem exists_428 (hp : Nat.Prime 428) (h1 : ¬ (428 - 2).Prime) (h2 : ¬ (428 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 428 :=
  absurd hp (by norm_num)
private theorem exists_429 (hp : Nat.Prime 429) (h1 : ¬ (429 - 2).Prime) (h2 : ¬ (429 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 429 :=
  absurd hp (by norm_num)
private theorem exists_430 (hp : Nat.Prime 430) (h1 : ¬ (430 - 2).Prime) (h2 : ¬ (430 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 430 :=
  absurd hp (by norm_num)
private theorem exists_431 (hp : Nat.Prime 431) (h1 : ¬ (431 - 2).Prime) (h2 : ¬ (431 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 431 :=
  ⟨419, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_432 (hp : Nat.Prime 432) (h1 : ¬ (432 - 2).Prime) (h2 : ¬ (432 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 432 :=
  absurd hp (by norm_num)
private theorem exists_433 (hp : Nat.Prime 433) (h1 : ¬ (433 - 2).Prime) (h2 : ¬ (433 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 433 :=
  absurd (by norm_num) h1
private theorem exists_434 (hp : Nat.Prime 434) (h1 : ¬ (434 - 2).Prime) (h2 : ¬ (434 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 434 :=
  absurd hp (by norm_num)
private theorem exists_435 (hp : Nat.Prime 435) (h1 : ¬ (435 - 2).Prime) (h2 : ¬ (435 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 435 :=
  absurd hp (by norm_num)
private theorem exists_436 (hp : Nat.Prime 436) (h1 : ¬ (436 - 2).Prime) (h2 : ¬ (436 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 436 :=
  absurd hp (by norm_num)
private theorem exists_437 (hp : Nat.Prime 437) (h1 : ¬ (437 - 2).Prime) (h2 : ¬ (437 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 437 :=
  absurd hp (by norm_num)
private theorem exists_438 (hp : Nat.Prime 438) (h1 : ¬ (438 - 2).Prime) (h2 : ¬ (438 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 438 :=
  absurd hp (by norm_num)
private theorem exists_439 (hp : Nat.Prime 439) (h1 : ¬ (439 - 2).Prime) (h2 : ¬ (439 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 439 :=
  absurd (by norm_num) h2
private theorem exists_440 (hp : Nat.Prime 440) (h1 : ¬ (440 - 2).Prime) (h2 : ¬ (440 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 440 :=
  absurd hp (by norm_num)
private theorem exists_441 (hp : Nat.Prime 441) (h1 : ¬ (441 - 2).Prime) (h2 : ¬ (441 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 441 :=
  absurd hp (by norm_num)
private theorem exists_442 (hp : Nat.Prime 442) (h1 : ¬ (442 - 2).Prime) (h2 : ¬ (442 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 442 :=
  absurd hp (by norm_num)
private theorem exists_443 (hp : Nat.Prime 443) (h1 : ¬ (443 - 2).Prime) (h2 : ¬ (443 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 443 :=
  ⟨431, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_444 (hp : Nat.Prime 444) (h1 : ¬ (444 - 2).Prime) (h2 : ¬ (444 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 444 :=
  absurd hp (by norm_num)
private theorem exists_445 (hp : Nat.Prime 445) (h1 : ¬ (445 - 2).Prime) (h2 : ¬ (445 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 445 :=
  absurd hp (by norm_num)
private theorem exists_446 (hp : Nat.Prime 446) (h1 : ¬ (446 - 2).Prime) (h2 : ¬ (446 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 446 :=
  absurd hp (by norm_num)
private theorem exists_447 (hp : Nat.Prime 447) (h1 : ¬ (447 - 2).Prime) (h2 : ¬ (447 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 447 :=
  absurd hp (by norm_num)
private theorem exists_448 (hp : Nat.Prime 448) (h1 : ¬ (448 - 2).Prime) (h2 : ¬ (448 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 448 :=
  absurd hp (by norm_num)
private theorem exists_449 (hp : Nat.Prime 449) (h1 : ¬ (449 - 2).Prime) (h2 : ¬ (449 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 449 :=
  absurd (by norm_num) h2
private theorem exists_450 (hp : Nat.Prime 450) (h1 : ¬ (450 - 2).Prime) (h2 : ¬ (450 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 450 :=
  absurd hp (by norm_num)
private theorem exists_451 (hp : Nat.Prime 451) (h1 : ¬ (451 - 2).Prime) (h2 : ¬ (451 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 451 :=
  absurd hp (by norm_num)
private theorem exists_452 (hp : Nat.Prime 452) (h1 : ¬ (452 - 2).Prime) (h2 : ¬ (452 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 452 :=
  absurd hp (by norm_num)
private theorem exists_453 (hp : Nat.Prime 453) (h1 : ¬ (453 - 2).Prime) (h2 : ¬ (453 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 453 :=
  absurd hp (by norm_num)
private theorem exists_454 (hp : Nat.Prime 454) (h1 : ¬ (454 - 2).Prime) (h2 : ¬ (454 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 454 :=
  absurd hp (by norm_num)
private theorem exists_455 (hp : Nat.Prime 455) (h1 : ¬ (455 - 2).Prime) (h2 : ¬ (455 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 455 :=
  absurd hp (by norm_num)
private theorem exists_456 (hp : Nat.Prime 456) (h1 : ¬ (456 - 2).Prime) (h2 : ¬ (456 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 456 :=
  absurd hp (by norm_num)
private theorem exists_457 (hp : Nat.Prime 457) (h1 : ¬ (457 - 2).Prime) (h2 : ¬ (457 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 457 :=
  ⟨401, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_458 (hp : Nat.Prime 458) (h1 : ¬ (458 - 2).Prime) (h2 : ¬ (458 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 458 :=
  absurd hp (by norm_num)
private theorem exists_459 (hp : Nat.Prime 459) (h1 : ¬ (459 - 2).Prime) (h2 : ¬ (459 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 459 :=
  absurd hp (by norm_num)
private theorem exists_460 (hp : Nat.Prime 460) (h1 : ¬ (460 - 2).Prime) (h2 : ¬ (460 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 460 :=
  absurd hp (by norm_num)
private theorem exists_461 (hp : Nat.Prime 461) (h1 : ¬ (461 - 2).Prime) (h2 : ¬ (461 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 461 :=
  ⟨449, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_462 (hp : Nat.Prime 462) (h1 : ¬ (462 - 2).Prime) (h2 : ¬ (462 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 462 :=
  absurd hp (by norm_num)
private theorem exists_463 (hp : Nat.Prime 463) (h1 : ¬ (463 - 2).Prime) (h2 : ¬ (463 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 463 :=
  absurd (by norm_num) h1
private theorem exists_464 (hp : Nat.Prime 464) (h1 : ¬ (464 - 2).Prime) (h2 : ¬ (464 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 464 :=
  absurd hp (by norm_num)
private theorem exists_465 (hp : Nat.Prime 465) (h1 : ¬ (465 - 2).Prime) (h2 : ¬ (465 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 465 :=
  absurd hp (by norm_num)
private theorem exists_466 (hp : Nat.Prime 466) (h1 : ¬ (466 - 2).Prime) (h2 : ¬ (466 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 466 :=
  absurd hp (by norm_num)
private theorem exists_467 (hp : Nat.Prime 467) (h1 : ¬ (467 - 2).Prime) (h2 : ¬ (467 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 467 :=
  absurd (by norm_num) h2
private theorem exists_468 (hp : Nat.Prime 468) (h1 : ¬ (468 - 2).Prime) (h2 : ¬ (468 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 468 :=
  absurd hp (by norm_num)
private theorem exists_469 (hp : Nat.Prime 469) (h1 : ¬ (469 - 2).Prime) (h2 : ¬ (469 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 469 :=
  absurd hp (by norm_num)
private theorem exists_470 (hp : Nat.Prime 470) (h1 : ¬ (470 - 2).Prime) (h2 : ¬ (470 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 470 :=
  absurd hp (by norm_num)
private theorem exists_471 (hp : Nat.Prime 471) (h1 : ¬ (471 - 2).Prime) (h2 : ¬ (471 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 471 :=
  absurd hp (by norm_num)
private theorem exists_472 (hp : Nat.Prime 472) (h1 : ¬ (472 - 2).Prime) (h2 : ¬ (472 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 472 :=
  absurd hp (by norm_num)
private theorem exists_473 (hp : Nat.Prime 473) (h1 : ¬ (473 - 2).Prime) (h2 : ¬ (473 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 473 :=
  absurd hp (by norm_num)
private theorem exists_474 (hp : Nat.Prime 474) (h1 : ¬ (474 - 2).Prime) (h2 : ¬ (474 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 474 :=
  absurd hp (by norm_num)
private theorem exists_475 (hp : Nat.Prime 475) (h1 : ¬ (475 - 2).Prime) (h2 : ¬ (475 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 475 :=
  absurd hp (by norm_num)
private theorem exists_476 (hp : Nat.Prime 476) (h1 : ¬ (476 - 2).Prime) (h2 : ¬ (476 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 476 :=
  absurd hp (by norm_num)
private theorem exists_477 (hp : Nat.Prime 477) (h1 : ¬ (477 - 2).Prime) (h2 : ¬ (477 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 477 :=
  absurd hp (by norm_num)
private theorem exists_478 (hp : Nat.Prime 478) (h1 : ¬ (478 - 2).Prime) (h2 : ¬ (478 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 478 :=
  absurd hp (by norm_num)
private theorem exists_479 (hp : Nat.Prime 479) (h1 : ¬ (479 - 2).Prime) (h2 : ¬ (479 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 479 :=
  ⟨467, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_480 (hp : Nat.Prime 480) (h1 : ¬ (480 - 2).Prime) (h2 : ¬ (480 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 480 :=
  absurd hp (by norm_num)
private theorem exists_481 (hp : Nat.Prime 481) (h1 : ¬ (481 - 2).Prime) (h2 : ¬ (481 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 481 :=
  absurd hp (by norm_num)
private theorem exists_482 (hp : Nat.Prime 482) (h1 : ¬ (482 - 2).Prime) (h2 : ¬ (482 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 482 :=
  absurd hp (by norm_num)
private theorem exists_483 (hp : Nat.Prime 483) (h1 : ¬ (483 - 2).Prime) (h2 : ¬ (483 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 483 :=
  absurd hp (by norm_num)
private theorem exists_484 (hp : Nat.Prime 484) (h1 : ¬ (484 - 2).Prime) (h2 : ¬ (484 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 484 :=
  absurd hp (by norm_num)
private theorem exists_485 (hp : Nat.Prime 485) (h1 : ¬ (485 - 2).Prime) (h2 : ¬ (485 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 485 :=
  absurd hp (by norm_num)
private theorem exists_486 (hp : Nat.Prime 486) (h1 : ¬ (486 - 2).Prime) (h2 : ¬ (486 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 486 :=
  absurd hp (by norm_num)
private theorem exists_487 (hp : Nat.Prime 487) (h1 : ¬ (487 - 2).Prime) (h2 : ¬ (487 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 487 :=
  ⟨467, 4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_488 (hp : Nat.Prime 488) (h1 : ¬ (488 - 2).Prime) (h2 : ¬ (488 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 488 :=
  absurd hp (by norm_num)
private theorem exists_489 (hp : Nat.Prime 489) (h1 : ¬ (489 - 2).Prime) (h2 : ¬ (489 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 489 :=
  absurd hp (by norm_num)
private theorem exists_490 (hp : Nat.Prime 490) (h1 : ¬ (490 - 2).Prime) (h2 : ¬ (490 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 490 :=
  absurd hp (by norm_num)
private theorem exists_491 (hp : Nat.Prime 491) (h1 : ¬ (491 - 2).Prime) (h2 : ¬ (491 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 491 :=
  ⟨479, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_492 (hp : Nat.Prime 492) (h1 : ¬ (492 - 2).Prime) (h2 : ¬ (492 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 492 :=
  absurd hp (by norm_num)
private theorem exists_493 (hp : Nat.Prime 493) (h1 : ¬ (493 - 2).Prime) (h2 : ¬ (493 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 493 :=
  absurd hp (by norm_num)
private theorem exists_494 (hp : Nat.Prime 494) (h1 : ¬ (494 - 2).Prime) (h2 : ¬ (494 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 494 :=
  absurd hp (by norm_num)
private theorem exists_495 (hp : Nat.Prime 495) (h1 : ¬ (495 - 2).Prime) (h2 : ¬ (495 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 495 :=
  absurd hp (by norm_num)
private theorem exists_496 (hp : Nat.Prime 496) (h1 : ¬ (496 - 2).Prime) (h2 : ¬ (496 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 496 :=
  absurd hp (by norm_num)
private theorem exists_497 (hp : Nat.Prime 497) (h1 : ¬ (497 - 2).Prime) (h2 : ¬ (497 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 497 :=
  absurd hp (by norm_num)
private theorem exists_498 (hp : Nat.Prime 498) (h1 : ¬ (498 - 2).Prime) (h2 : ¬ (498 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 498 :=
  absurd hp (by norm_num)
private theorem exists_499 (hp : Nat.Prime 499) (h1 : ¬ (499 - 2).Prime) (h2 : ¬ (499 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 499 :=
  ⟨487, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500 (hp : Nat.Prime 500) (h1 : ¬ (500 - 2).Prime) (h2 : ¬ (500 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 500 :=
  absurd hp (by norm_num)
private theorem exists_501 (hp : Nat.Prime 501) (h1 : ¬ (501 - 2).Prime) (h2 : ¬ (501 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 501 :=
  absurd hp (by norm_num)
private theorem exists_502 (hp : Nat.Prime 502) (h1 : ¬ (502 - 2).Prime) (h2 : ¬ (502 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 502 :=
  absurd hp (by norm_num)
private theorem exists_503 (hp : Nat.Prime 503) (h1 : ¬ (503 - 2).Prime) (h2 : ¬ (503 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 503 :=
  ⟨491, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_504 (hp : Nat.Prime 504) (h1 : ¬ (504 - 2).Prime) (h2 : ¬ (504 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 504 :=
  absurd hp (by norm_num)
private theorem exists_505 (hp : Nat.Prime 505) (h1 : ¬ (505 - 2).Prime) (h2 : ¬ (505 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 505 :=
  absurd hp (by norm_num)
private theorem exists_506 (hp : Nat.Prime 506) (h1 : ¬ (506 - 2).Prime) (h2 : ¬ (506 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 506 :=
  absurd hp (by norm_num)
private theorem exists_507 (hp : Nat.Prime 507) (h1 : ¬ (507 - 2).Prime) (h2 : ¬ (507 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 507 :=
  absurd hp (by norm_num)
private theorem exists_508 (hp : Nat.Prime 508) (h1 : ¬ (508 - 2).Prime) (h2 : ¬ (508 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 508 :=
  absurd hp (by norm_num)
private theorem exists_509 (hp : Nat.Prime 509) (h1 : ¬ (509 - 2).Prime) (h2 : ¬ (509 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 509 :=
  absurd (by norm_num) h2
private theorem exists_510 (hp : Nat.Prime 510) (h1 : ¬ (510 - 2).Prime) (h2 : ¬ (510 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 510 :=
  absurd hp (by norm_num)
private theorem exists_511 (hp : Nat.Prime 511) (h1 : ¬ (511 - 2).Prime) (h2 : ¬ (511 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 511 :=
  absurd hp (by norm_num)
private theorem exists_512 (hp : Nat.Prime 512) (h1 : ¬ (512 - 2).Prime) (h2 : ¬ (512 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 512 :=
  absurd hp (by norm_num)
private theorem exists_513 (hp : Nat.Prime 513) (h1 : ¬ (513 - 2).Prime) (h2 : ¬ (513 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 513 :=
  absurd hp (by norm_num)
private theorem exists_514 (hp : Nat.Prime 514) (h1 : ¬ (514 - 2).Prime) (h2 : ¬ (514 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 514 :=
  absurd hp (by norm_num)
private theorem exists_515 (hp : Nat.Prime 515) (h1 : ¬ (515 - 2).Prime) (h2 : ¬ (515 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 515 :=
  absurd hp (by norm_num)
private theorem exists_516 (hp : Nat.Prime 516) (h1 : ¬ (516 - 2).Prime) (h2 : ¬ (516 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 516 :=
  absurd hp (by norm_num)
private theorem exists_517 (hp : Nat.Prime 517) (h1 : ¬ (517 - 2).Prime) (h2 : ¬ (517 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 517 :=
  absurd hp (by norm_num)
private theorem exists_518 (hp : Nat.Prime 518) (h1 : ¬ (518 - 2).Prime) (h2 : ¬ (518 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 518 :=
  absurd hp (by norm_num)
private theorem exists_519 (hp : Nat.Prime 519) (h1 : ¬ (519 - 2).Prime) (h2 : ¬ (519 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 519 :=
  absurd hp (by norm_num)
private theorem exists_520 (hp : Nat.Prime 520) (h1 : ¬ (520 - 2).Prime) (h2 : ¬ (520 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 520 :=
  absurd hp (by norm_num)
private theorem exists_521 (hp : Nat.Prime 521) (h1 : ¬ (521 - 2).Prime) (h2 : ¬ (521 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 521 :=
  ⟨509, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_522 (hp : Nat.Prime 522) (h1 : ¬ (522 - 2).Prime) (h2 : ¬ (522 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 522 :=
  absurd hp (by norm_num)
private theorem exists_523 (hp : Nat.Prime 523) (h1 : ¬ (523 - 2).Prime) (h2 : ¬ (523 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 523 :=
  absurd (by norm_num) h1
private theorem exists_524 (hp : Nat.Prime 524) (h1 : ¬ (524 - 2).Prime) (h2 : ¬ (524 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 524 :=
  absurd hp (by norm_num)
private theorem exists_525 (hp : Nat.Prime 525) (h1 : ¬ (525 - 2).Prime) (h2 : ¬ (525 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 525 :=
  absurd hp (by norm_num)
private theorem exists_526 (hp : Nat.Prime 526) (h1 : ¬ (526 - 2).Prime) (h2 : ¬ (526 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 526 :=
  absurd hp (by norm_num)
private theorem exists_527 (hp : Nat.Prime 527) (h1 : ¬ (527 - 2).Prime) (h2 : ¬ (527 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 527 :=
  absurd hp (by norm_num)
private theorem exists_528 (hp : Nat.Prime 528) (h1 : ¬ (528 - 2).Prime) (h2 : ¬ (528 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 528 :=
  absurd hp (by norm_num)
private theorem exists_529 (hp : Nat.Prime 529) (h1 : ¬ (529 - 2).Prime) (h2 : ¬ (529 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 529 :=
  absurd hp (by norm_num)
private theorem exists_530 (hp : Nat.Prime 530) (h1 : ¬ (530 - 2).Prime) (h2 : ¬ (530 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 530 :=
  absurd hp (by norm_num)
private theorem exists_531 (hp : Nat.Prime 531) (h1 : ¬ (531 - 2).Prime) (h2 : ¬ (531 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 531 :=
  absurd hp (by norm_num)
private theorem exists_532 (hp : Nat.Prime 532) (h1 : ¬ (532 - 2).Prime) (h2 : ¬ (532 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 532 :=
  absurd hp (by norm_num)
private theorem exists_533 (hp : Nat.Prime 533) (h1 : ¬ (533 - 2).Prime) (h2 : ¬ (533 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 533 :=
  absurd hp (by norm_num)
private theorem exists_534 (hp : Nat.Prime 534) (h1 : ¬ (534 - 2).Prime) (h2 : ¬ (534 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 534 :=
  absurd hp (by norm_num)
private theorem exists_535 (hp : Nat.Prime 535) (h1 : ¬ (535 - 2).Prime) (h2 : ¬ (535 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 535 :=
  absurd hp (by norm_num)
private theorem exists_536 (hp : Nat.Prime 536) (h1 : ¬ (536 - 2).Prime) (h2 : ¬ (536 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 536 :=
  absurd hp (by norm_num)
private theorem exists_537 (hp : Nat.Prime 537) (h1 : ¬ (537 - 2).Prime) (h2 : ¬ (537 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 537 :=
  absurd hp (by norm_num)
private theorem exists_538 (hp : Nat.Prime 538) (h1 : ¬ (538 - 2).Prime) (h2 : ¬ (538 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 538 :=
  absurd hp (by norm_num)
private theorem exists_539 (hp : Nat.Prime 539) (h1 : ¬ (539 - 2).Prime) (h2 : ¬ (539 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 539 :=
  absurd hp (by norm_num)
private theorem exists_540 (hp : Nat.Prime 540) (h1 : ¬ (540 - 2).Prime) (h2 : ¬ (540 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 540 :=
  absurd hp (by norm_num)
private theorem exists_541 (hp : Nat.Prime 541) (h1 : ¬ (541 - 2).Prime) (h2 : ¬ (541 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 541 :=
  ⟨521, 4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_542 (hp : Nat.Prime 542) (h1 : ¬ (542 - 2).Prime) (h2 : ¬ (542 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 542 :=
  absurd hp (by norm_num)
private theorem exists_543 (hp : Nat.Prime 543) (h1 : ¬ (543 - 2).Prime) (h2 : ¬ (543 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 543 :=
  absurd hp (by norm_num)
private theorem exists_544 (hp : Nat.Prime 544) (h1 : ¬ (544 - 2).Prime) (h2 : ¬ (544 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 544 :=
  absurd hp (by norm_num)
private theorem exists_545 (hp : Nat.Prime 545) (h1 : ¬ (545 - 2).Prime) (h2 : ¬ (545 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 545 :=
  absurd hp (by norm_num)
private theorem exists_546 (hp : Nat.Prime 546) (h1 : ¬ (546 - 2).Prime) (h2 : ¬ (546 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 546 :=
  absurd hp (by norm_num)
private theorem exists_547 (hp : Nat.Prime 547) (h1 : ¬ (547 - 2).Prime) (h2 : ¬ (547 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 547 :=
  absurd (by norm_num) h2
private theorem exists_548 (hp : Nat.Prime 548) (h1 : ¬ (548 - 2).Prime) (h2 : ¬ (548 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 548 :=
  absurd hp (by norm_num)
private theorem exists_549 (hp : Nat.Prime 549) (h1 : ¬ (549 - 2).Prime) (h2 : ¬ (549 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 549 :=
  absurd hp (by norm_num)
private theorem exists_550 (hp : Nat.Prime 550) (h1 : ¬ (550 - 2).Prime) (h2 : ¬ (550 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 550 :=
  absurd hp (by norm_num)
private theorem exists_551 (hp : Nat.Prime 551) (h1 : ¬ (551 - 2).Prime) (h2 : ¬ (551 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 551 :=
  absurd hp (by norm_num)
private theorem exists_552 (hp : Nat.Prime 552) (h1 : ¬ (552 - 2).Prime) (h2 : ¬ (552 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 552 :=
  absurd hp (by norm_num)
private theorem exists_553 (hp : Nat.Prime 553) (h1 : ¬ (553 - 2).Prime) (h2 : ¬ (553 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 553 :=
  absurd hp (by norm_num)
private theorem exists_554 (hp : Nat.Prime 554) (h1 : ¬ (554 - 2).Prime) (h2 : ¬ (554 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 554 :=
  absurd hp (by norm_num)
private theorem exists_555 (hp : Nat.Prime 555) (h1 : ¬ (555 - 2).Prime) (h2 : ¬ (555 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 555 :=
  absurd hp (by norm_num)
private theorem exists_556 (hp : Nat.Prime 556) (h1 : ¬ (556 - 2).Prime) (h2 : ¬ (556 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 556 :=
  absurd hp (by norm_num)
private theorem exists_557 (hp : Nat.Prime 557) (h1 : ¬ (557 - 2).Prime) (h2 : ¬ (557 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 557 :=
  ⟨467, 9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_558 (hp : Nat.Prime 558) (h1 : ¬ (558 - 2).Prime) (h2 : ¬ (558 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 558 :=
  absurd hp (by norm_num)
private theorem exists_559 (hp : Nat.Prime 559) (h1 : ¬ (559 - 2).Prime) (h2 : ¬ (559 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 559 :=
  absurd hp (by norm_num)
private theorem exists_560 (hp : Nat.Prime 560) (h1 : ¬ (560 - 2).Prime) (h2 : ¬ (560 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 560 :=
  absurd hp (by norm_num)
private theorem exists_561 (hp : Nat.Prime 561) (h1 : ¬ (561 - 2).Prime) (h2 : ¬ (561 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 561 :=
  absurd hp (by norm_num)
private theorem exists_562 (hp : Nat.Prime 562) (h1 : ¬ (562 - 2).Prime) (h2 : ¬ (562 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 562 :=
  absurd hp (by norm_num)
private theorem exists_563 (hp : Nat.Prime 563) (h1 : ¬ (563 - 2).Prime) (h2 : ¬ (563 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 563 :=
  absurd (by norm_num) h2
private theorem exists_564 (hp : Nat.Prime 564) (h1 : ¬ (564 - 2).Prime) (h2 : ¬ (564 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 564 :=
  absurd hp (by norm_num)
private theorem exists_565 (hp : Nat.Prime 565) (h1 : ¬ (565 - 2).Prime) (h2 : ¬ (565 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 565 :=
  absurd hp (by norm_num)
private theorem exists_566 (hp : Nat.Prime 566) (h1 : ¬ (566 - 2).Prime) (h2 : ¬ (566 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 566 :=
  absurd hp (by norm_num)
private theorem exists_567 (hp : Nat.Prime 567) (h1 : ¬ (567 - 2).Prime) (h2 : ¬ (567 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 567 :=
  absurd hp (by norm_num)
private theorem exists_568 (hp : Nat.Prime 568) (h1 : ¬ (568 - 2).Prime) (h2 : ¬ (568 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 568 :=
  absurd hp (by norm_num)
private theorem exists_569 (hp : Nat.Prime 569) (h1 : ¬ (569 - 2).Prime) (h2 : ¬ (569 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 569 :=
  absurd (by norm_num) h2
private theorem exists_570 (hp : Nat.Prime 570) (h1 : ¬ (570 - 2).Prime) (h2 : ¬ (570 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 570 :=
  absurd hp (by norm_num)
private theorem exists_571 (hp : Nat.Prime 571) (h1 : ¬ (571 - 2).Prime) (h2 : ¬ (571 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 571 :=
  absurd (by norm_num) h1
private theorem exists_572 (hp : Nat.Prime 572) (h1 : ¬ (572 - 2).Prime) (h2 : ¬ (572 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 572 :=
  absurd hp (by norm_num)
private theorem exists_573 (hp : Nat.Prime 573) (h1 : ¬ (573 - 2).Prime) (h2 : ¬ (573 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 573 :=
  absurd hp (by norm_num)
private theorem exists_574 (hp : Nat.Prime 574) (h1 : ¬ (574 - 2).Prime) (h2 : ¬ (574 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 574 :=
  absurd hp (by norm_num)
private theorem exists_575 (hp : Nat.Prime 575) (h1 : ¬ (575 - 2).Prime) (h2 : ¬ (575 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 575 :=
  absurd hp (by norm_num)
private theorem exists_576 (hp : Nat.Prime 576) (h1 : ¬ (576 - 2).Prime) (h2 : ¬ (576 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 576 :=
  absurd hp (by norm_num)
private theorem exists_577 (hp : Nat.Prime 577) (h1 : ¬ (577 - 2).Prime) (h2 : ¬ (577 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 577 :=
  absurd (by norm_num) h2
private theorem exists_578 (hp : Nat.Prime 578) (h1 : ¬ (578 - 2).Prime) (h2 : ¬ (578 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 578 :=
  absurd hp (by norm_num)
private theorem exists_579 (hp : Nat.Prime 579) (h1 : ¬ (579 - 2).Prime) (h2 : ¬ (579 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 579 :=
  absurd hp (by norm_num)
private theorem exists_580 (hp : Nat.Prime 580) (h1 : ¬ (580 - 2).Prime) (h2 : ¬ (580 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 580 :=
  absurd hp (by norm_num)
private theorem exists_581 (hp : Nat.Prime 581) (h1 : ¬ (581 - 2).Prime) (h2 : ¬ (581 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 581 :=
  absurd hp (by norm_num)
private theorem exists_582 (hp : Nat.Prime 582) (h1 : ¬ (582 - 2).Prime) (h2 : ¬ (582 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 582 :=
  absurd hp (by norm_num)
private theorem exists_583 (hp : Nat.Prime 583) (h1 : ¬ (583 - 2).Prime) (h2 : ¬ (583 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 583 :=
  absurd hp (by norm_num)
private theorem exists_584 (hp : Nat.Prime 584) (h1 : ¬ (584 - 2).Prime) (h2 : ¬ (584 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 584 :=
  absurd hp (by norm_num)
private theorem exists_585 (hp : Nat.Prime 585) (h1 : ¬ (585 - 2).Prime) (h2 : ¬ (585 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 585 :=
  absurd hp (by norm_num)
private theorem exists_586 (hp : Nat.Prime 586) (h1 : ¬ (586 - 2).Prime) (h2 : ¬ (586 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 586 :=
  absurd hp (by norm_num)
private theorem exists_587 (hp : Nat.Prime 587) (h1 : ¬ (587 - 2).Prime) (h2 : ¬ (587 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 587 :=
  ⟨557, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_588 (hp : Nat.Prime 588) (h1 : ¬ (588 - 2).Prime) (h2 : ¬ (588 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 588 :=
  absurd hp (by norm_num)
private theorem exists_589 (hp : Nat.Prime 589) (h1 : ¬ (589 - 2).Prime) (h2 : ¬ (589 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 589 :=
  absurd hp (by norm_num)
private theorem exists_590 (hp : Nat.Prime 590) (h1 : ¬ (590 - 2).Prime) (h2 : ¬ (590 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 590 :=
  absurd hp (by norm_num)
private theorem exists_591 (hp : Nat.Prime 591) (h1 : ¬ (591 - 2).Prime) (h2 : ¬ (591 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 591 :=
  absurd hp (by norm_num)
private theorem exists_592 (hp : Nat.Prime 592) (h1 : ¬ (592 - 2).Prime) (h2 : ¬ (592 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 592 :=
  absurd hp (by norm_num)
private theorem exists_593 (hp : Nat.Prime 593) (h1 : ¬ (593 - 2).Prime) (h2 : ¬ (593 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 593 :=
  absurd (by norm_num) h2
private theorem exists_594 (hp : Nat.Prime 594) (h1 : ¬ (594 - 2).Prime) (h2 : ¬ (594 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 594 :=
  absurd hp (by norm_num)
private theorem exists_595 (hp : Nat.Prime 595) (h1 : ¬ (595 - 2).Prime) (h2 : ¬ (595 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 595 :=
  absurd hp (by norm_num)
private theorem exists_596 (hp : Nat.Prime 596) (h1 : ¬ (596 - 2).Prime) (h2 : ¬ (596 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 596 :=
  absurd hp (by norm_num)
private theorem exists_597 (hp : Nat.Prime 597) (h1 : ¬ (597 - 2).Prime) (h2 : ¬ (597 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 597 :=
  absurd hp (by norm_num)
private theorem exists_598 (hp : Nat.Prime 598) (h1 : ¬ (598 - 2).Prime) (h2 : ¬ (598 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 598 :=
  absurd hp (by norm_num)
private theorem exists_599 (hp : Nat.Prime 599) (h1 : ¬ (599 - 2).Prime) (h2 : ¬ (599 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 599 :=
  absurd (by norm_num) h2
private theorem exists_600 (hp : Nat.Prime 600) (h1 : ¬ (600 - 2).Prime) (h2 : ¬ (600 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 600 :=
  absurd hp (by norm_num)
private theorem exists_block_5_24 (p : ℕ) (hlo : 5 ≤ p) (hhi : p ≤ 24) (hp : Nat.Prime p) (h1 : ¬ (p - 2).Prime) (h2 : ¬ (p - 6).Prime) :
    ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = p := by
  interval_cases p
  · exact exists_5 hp h1 h2
  · exact exists_6 hp h1 h2
  · exact exists_7 hp h1 h2
  · exact exists_8 hp h1 h2
  · exact exists_9 hp h1 h2
  · exact exists_10 hp h1 h2
  · exact exists_11 hp h1 h2
  · exact exists_12 hp h1 h2
  · exact exists_13 hp h1 h2
  · exact exists_14 hp h1 h2
  · exact exists_15 hp h1 h2
  · exact exists_16 hp h1 h2
  · exact exists_17 hp h1 h2
  · exact exists_18 hp h1 h2
  · exact exists_19 hp h1 h2
  · exact exists_20 hp h1 h2
  · exact exists_21 hp h1 h2
  · exact exists_22 hp h1 h2
  · exact exists_23 hp h1 h2
  · exact exists_24 hp h1 h2
private theorem exists_block_25_44 (p : ℕ) (hlo : 25 ≤ p) (hhi : p ≤ 44) (hp : Nat.Prime p) (h1 : ¬ (p - 2).Prime) (h2 : ¬ (p - 6).Prime) :
    ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = p := by
  interval_cases p
  · exact exists_25 hp h1 h2
  · exact exists_26 hp h1 h2
  · exact exists_27 hp h1 h2
  · exact exists_28 hp h1 h2
  · exact exists_29 hp h1 h2
  · exact exists_30 hp h1 h2
  · exact exists_31 hp h1 h2
  · exact exists_32 hp h1 h2
  · exact exists_33 hp h1 h2
  · exact exists_34 hp h1 h2
  · exact exists_35 hp h1 h2
  · exact exists_36 hp h1 h2
  · exact exists_37 hp h1 h2
  · exact exists_38 hp h1 h2
  · exact exists_39 hp h1 h2
  · exact exists_40 hp h1 h2
  · exact exists_41 hp h1 h2
  · exact exists_42 hp h1 h2
  · exact exists_43 hp h1 h2
  · exact exists_44 hp h1 h2
private theorem exists_block_45_64 (p : ℕ) (hlo : 45 ≤ p) (hhi : p ≤ 64) (hp : Nat.Prime p) (h1 : ¬ (p - 2).Prime) (h2 : ¬ (p - 6).Prime) :
    ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = p := by
  interval_cases p
  · exact exists_45 hp h1 h2
  · exact exists_46 hp h1 h2
  · exact exists_47 hp h1 h2
  · exact exists_48 hp h1 h2
  · exact exists_49 hp h1 h2
  · exact exists_50 hp h1 h2
  · exact exists_51 hp h1 h2
  · exact exists_52 hp h1 h2
  · exact exists_53 hp h1 h2
  · exact exists_54 hp h1 h2
  · exact exists_55 hp h1 h2
  · exact exists_56 hp h1 h2
  · exact exists_57 hp h1 h2
  · exact exists_58 hp h1 h2
  · exact exists_59 hp h1 h2
  · exact exists_60 hp h1 h2
  · exact exists_61 hp h1 h2
  · exact exists_62 hp h1 h2
  · exact exists_63 hp h1 h2
  · exact exists_64 hp h1 h2
private theorem exists_block_65_84 (p : ℕ) (hlo : 65 ≤ p) (hhi : p ≤ 84) (hp : Nat.Prime p) (h1 : ¬ (p - 2).Prime) (h2 : ¬ (p - 6).Prime) :
    ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = p := by
  interval_cases p
  · exact exists_65 hp h1 h2
  · exact exists_66 hp h1 h2
  · exact exists_67 hp h1 h2
  · exact exists_68 hp h1 h2
  · exact exists_69 hp h1 h2
  · exact exists_70 hp h1 h2
  · exact exists_71 hp h1 h2
  · exact exists_72 hp h1 h2
  · exact exists_73 hp h1 h2
  · exact exists_74 hp h1 h2
  · exact exists_75 hp h1 h2
  · exact exists_76 hp h1 h2
  · exact exists_77 hp h1 h2
  · exact exists_78 hp h1 h2
  · exact exists_79 hp h1 h2
  · exact exists_80 hp h1 h2
  · exact exists_81 hp h1 h2
  · exact exists_82 hp h1 h2
  · exact exists_83 hp h1 h2
  · exact exists_84 hp h1 h2
private theorem exists_block_85_104 (p : ℕ) (hlo : 85 ≤ p) (hhi : p ≤ 104) (hp : Nat.Prime p) (h1 : ¬ (p - 2).Prime) (h2 : ¬ (p - 6).Prime) :
    ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = p := by
  interval_cases p
  · exact exists_85 hp h1 h2
  · exact exists_86 hp h1 h2
  · exact exists_87 hp h1 h2
  · exact exists_88 hp h1 h2
  · exact exists_89 hp h1 h2
  · exact exists_90 hp h1 h2
  · exact exists_91 hp h1 h2
  · exact exists_92 hp h1 h2
  · exact exists_93 hp h1 h2
  · exact exists_94 hp h1 h2
  · exact exists_95 hp h1 h2
  · exact exists_96 hp h1 h2
  · exact exists_97 hp h1 h2
  · exact exists_98 hp h1 h2
  · exact exists_99 hp h1 h2
  · exact exists_100 hp h1 h2
  · exact exists_101 hp h1 h2
  · exact exists_102 hp h1 h2
  · exact exists_103 hp h1 h2
  · exact exists_104 hp h1 h2
private theorem exists_block_105_124 (p : ℕ) (hlo : 105 ≤ p) (hhi : p ≤ 124) (hp : Nat.Prime p) (h1 : ¬ (p - 2).Prime) (h2 : ¬ (p - 6).Prime) :
    ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = p := by
  interval_cases p
  · exact exists_105 hp h1 h2
  · exact exists_106 hp h1 h2
  · exact exists_107 hp h1 h2
  · exact exists_108 hp h1 h2
  · exact exists_109 hp h1 h2
  · exact exists_110 hp h1 h2
  · exact exists_111 hp h1 h2
  · exact exists_112 hp h1 h2
  · exact exists_113 hp h1 h2
  · exact exists_114 hp h1 h2
  · exact exists_115 hp h1 h2
  · exact exists_116 hp h1 h2
  · exact exists_117 hp h1 h2
  · exact exists_118 hp h1 h2
  · exact exists_119 hp h1 h2
  · exact exists_120 hp h1 h2
  · exact exists_121 hp h1 h2
  · exact exists_122 hp h1 h2
  · exact exists_123 hp h1 h2
  · exact exists_124 hp h1 h2
private theorem exists_block_125_144 (p : ℕ) (hlo : 125 ≤ p) (hhi : p ≤ 144) (hp : Nat.Prime p) (h1 : ¬ (p - 2).Prime) (h2 : ¬ (p - 6).Prime) :
    ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = p := by
  interval_cases p
  · exact exists_125 hp h1 h2
  · exact exists_126 hp h1 h2
  · exact exists_127 hp h1 h2
  · exact exists_128 hp h1 h2
  · exact exists_129 hp h1 h2
  · exact exists_130 hp h1 h2
  · exact exists_131 hp h1 h2
  · exact exists_132 hp h1 h2
  · exact exists_133 hp h1 h2
  · exact exists_134 hp h1 h2
  · exact exists_135 hp h1 h2
  · exact exists_136 hp h1 h2
  · exact exists_137 hp h1 h2
  · exact exists_138 hp h1 h2
  · exact exists_139 hp h1 h2
  · exact exists_140 hp h1 h2
  · exact exists_141 hp h1 h2
  · exact exists_142 hp h1 h2
  · exact exists_143 hp h1 h2
  · exact exists_144 hp h1 h2
private theorem exists_block_145_164 (p : ℕ) (hlo : 145 ≤ p) (hhi : p ≤ 164) (hp : Nat.Prime p) (h1 : ¬ (p - 2).Prime) (h2 : ¬ (p - 6).Prime) :
    ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = p := by
  interval_cases p
  · exact exists_145 hp h1 h2
  · exact exists_146 hp h1 h2
  · exact exists_147 hp h1 h2
  · exact exists_148 hp h1 h2
  · exact exists_149 hp h1 h2
  · exact exists_150 hp h1 h2
  · exact exists_151 hp h1 h2
  · exact exists_152 hp h1 h2
  · exact exists_153 hp h1 h2
  · exact exists_154 hp h1 h2
  · exact exists_155 hp h1 h2
  · exact exists_156 hp h1 h2
  · exact exists_157 hp h1 h2
  · exact exists_158 hp h1 h2
  · exact exists_159 hp h1 h2
  · exact exists_160 hp h1 h2
  · exact exists_161 hp h1 h2
  · exact exists_162 hp h1 h2
  · exact exists_163 hp h1 h2
  · exact exists_164 hp h1 h2
private theorem exists_block_165_184 (p : ℕ) (hlo : 165 ≤ p) (hhi : p ≤ 184) (hp : Nat.Prime p) (h1 : ¬ (p - 2).Prime) (h2 : ¬ (p - 6).Prime) :
    ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = p := by
  interval_cases p
  · exact exists_165 hp h1 h2
  · exact exists_166 hp h1 h2
  · exact exists_167 hp h1 h2
  · exact exists_168 hp h1 h2
  · exact exists_169 hp h1 h2
  · exact exists_170 hp h1 h2
  · exact exists_171 hp h1 h2
  · exact exists_172 hp h1 h2
  · exact exists_173 hp h1 h2
  · exact exists_174 hp h1 h2
  · exact exists_175 hp h1 h2
  · exact exists_176 hp h1 h2
  · exact exists_177 hp h1 h2
  · exact exists_178 hp h1 h2
  · exact exists_179 hp h1 h2
  · exact exists_180 hp h1 h2
  · exact exists_181 hp h1 h2
  · exact exists_182 hp h1 h2
  · exact exists_183 hp h1 h2
  · exact exists_184 hp h1 h2
private theorem exists_block_185_204 (p : ℕ) (hlo : 185 ≤ p) (hhi : p ≤ 204) (hp : Nat.Prime p) (h1 : ¬ (p - 2).Prime) (h2 : ¬ (p - 6).Prime) :
    ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = p := by
  interval_cases p
  · exact exists_185 hp h1 h2
  · exact exists_186 hp h1 h2
  · exact exists_187 hp h1 h2
  · exact exists_188 hp h1 h2
  · exact exists_189 hp h1 h2
  · exact exists_190 hp h1 h2
  · exact exists_191 hp h1 h2
  · exact exists_192 hp h1 h2
  · exact exists_193 hp h1 h2
  · exact exists_194 hp h1 h2
  · exact exists_195 hp h1 h2
  · exact exists_196 hp h1 h2
  · exact exists_197 hp h1 h2
  · exact exists_198 hp h1 h2
  · exact exists_199 hp h1 h2
  · exact exists_200 hp h1 h2
  · exact exists_201 hp h1 h2
  · exact exists_202 hp h1 h2
  · exact exists_203 hp h1 h2
  · exact exists_204 hp h1 h2
private theorem exists_block_205_224 (p : ℕ) (hlo : 205 ≤ p) (hhi : p ≤ 224) (hp : Nat.Prime p) (h1 : ¬ (p - 2).Prime) (h2 : ¬ (p - 6).Prime) :
    ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = p := by
  interval_cases p
  · exact exists_205 hp h1 h2
  · exact exists_206 hp h1 h2
  · exact exists_207 hp h1 h2
  · exact exists_208 hp h1 h2
  · exact exists_209 hp h1 h2
  · exact exists_210 hp h1 h2
  · exact exists_211 hp h1 h2
  · exact exists_212 hp h1 h2
  · exact exists_213 hp h1 h2
  · exact exists_214 hp h1 h2
  · exact exists_215 hp h1 h2
  · exact exists_216 hp h1 h2
  · exact exists_217 hp h1 h2
  · exact exists_218 hp h1 h2
  · exact exists_219 hp h1 h2
  · exact exists_220 hp h1 h2
  · exact exists_221 hp h1 h2
  · exact exists_222 hp h1 h2
  · exact exists_223 hp h1 h2
  · exact exists_224 hp h1 h2
private theorem exists_block_225_244 (p : ℕ) (hlo : 225 ≤ p) (hhi : p ≤ 244) (hp : Nat.Prime p) (h1 : ¬ (p - 2).Prime) (h2 : ¬ (p - 6).Prime) :
    ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = p := by
  interval_cases p
  · exact exists_225 hp h1 h2
  · exact exists_226 hp h1 h2
  · exact exists_227 hp h1 h2
  · exact exists_228 hp h1 h2
  · exact exists_229 hp h1 h2
  · exact exists_230 hp h1 h2
  · exact exists_231 hp h1 h2
  · exact exists_232 hp h1 h2
  · exact exists_233 hp h1 h2
  · exact exists_234 hp h1 h2
  · exact exists_235 hp h1 h2
  · exact exists_236 hp h1 h2
  · exact exists_237 hp h1 h2
  · exact exists_238 hp h1 h2
  · exact exists_239 hp h1 h2
  · exact exists_240 hp h1 h2
  · exact exists_241 hp h1 h2
  · exact exists_242 hp h1 h2
  · exact exists_243 hp h1 h2
  · exact exists_244 hp h1 h2
private theorem exists_block_245_264 (p : ℕ) (hlo : 245 ≤ p) (hhi : p ≤ 264) (hp : Nat.Prime p) (h1 : ¬ (p - 2).Prime) (h2 : ¬ (p - 6).Prime) :
    ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = p := by
  interval_cases p
  · exact exists_245 hp h1 h2
  · exact exists_246 hp h1 h2
  · exact exists_247 hp h1 h2
  · exact exists_248 hp h1 h2
  · exact exists_249 hp h1 h2
  · exact exists_250 hp h1 h2
  · exact exists_251 hp h1 h2
  · exact exists_252 hp h1 h2
  · exact exists_253 hp h1 h2
  · exact exists_254 hp h1 h2
  · exact exists_255 hp h1 h2
  · exact exists_256 hp h1 h2
  · exact exists_257 hp h1 h2
  · exact exists_258 hp h1 h2
  · exact exists_259 hp h1 h2
  · exact exists_260 hp h1 h2
  · exact exists_261 hp h1 h2
  · exact exists_262 hp h1 h2
  · exact exists_263 hp h1 h2
  · exact exists_264 hp h1 h2
private theorem exists_block_265_284 (p : ℕ) (hlo : 265 ≤ p) (hhi : p ≤ 284) (hp : Nat.Prime p) (h1 : ¬ (p - 2).Prime) (h2 : ¬ (p - 6).Prime) :
    ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = p := by
  interval_cases p
  · exact exists_265 hp h1 h2
  · exact exists_266 hp h1 h2
  · exact exists_267 hp h1 h2
  · exact exists_268 hp h1 h2
  · exact exists_269 hp h1 h2
  · exact exists_270 hp h1 h2
  · exact exists_271 hp h1 h2
  · exact exists_272 hp h1 h2
  · exact exists_273 hp h1 h2
  · exact exists_274 hp h1 h2
  · exact exists_275 hp h1 h2
  · exact exists_276 hp h1 h2
  · exact exists_277 hp h1 h2
  · exact exists_278 hp h1 h2
  · exact exists_279 hp h1 h2
  · exact exists_280 hp h1 h2
  · exact exists_281 hp h1 h2
  · exact exists_282 hp h1 h2
  · exact exists_283 hp h1 h2
  · exact exists_284 hp h1 h2
private theorem exists_block_285_304 (p : ℕ) (hlo : 285 ≤ p) (hhi : p ≤ 304) (hp : Nat.Prime p) (h1 : ¬ (p - 2).Prime) (h2 : ¬ (p - 6).Prime) :
    ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = p := by
  interval_cases p
  · exact exists_285 hp h1 h2
  · exact exists_286 hp h1 h2
  · exact exists_287 hp h1 h2
  · exact exists_288 hp h1 h2
  · exact exists_289 hp h1 h2
  · exact exists_290 hp h1 h2
  · exact exists_291 hp h1 h2
  · exact exists_292 hp h1 h2
  · exact exists_293 hp h1 h2
  · exact exists_294 hp h1 h2
  · exact exists_295 hp h1 h2
  · exact exists_296 hp h1 h2
  · exact exists_297 hp h1 h2
  · exact exists_298 hp h1 h2
  · exact exists_299 hp h1 h2
  · exact exists_300 hp h1 h2
  · exact exists_301 hp h1 h2
  · exact exists_302 hp h1 h2
  · exact exists_303 hp h1 h2
  · exact exists_304 hp h1 h2
private theorem exists_block_305_324 (p : ℕ) (hlo : 305 ≤ p) (hhi : p ≤ 324) (hp : Nat.Prime p) (h1 : ¬ (p - 2).Prime) (h2 : ¬ (p - 6).Prime) :
    ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = p := by
  interval_cases p
  · exact exists_305 hp h1 h2
  · exact exists_306 hp h1 h2
  · exact exists_307 hp h1 h2
  · exact exists_308 hp h1 h2
  · exact exists_309 hp h1 h2
  · exact exists_310 hp h1 h2
  · exact exists_311 hp h1 h2
  · exact exists_312 hp h1 h2
  · exact exists_313 hp h1 h2
  · exact exists_314 hp h1 h2
  · exact exists_315 hp h1 h2
  · exact exists_316 hp h1 h2
  · exact exists_317 hp h1 h2
  · exact exists_318 hp h1 h2
  · exact exists_319 hp h1 h2
  · exact exists_320 hp h1 h2
  · exact exists_321 hp h1 h2
  · exact exists_322 hp h1 h2
  · exact exists_323 hp h1 h2
  · exact exists_324 hp h1 h2
private theorem exists_block_325_344 (p : ℕ) (hlo : 325 ≤ p) (hhi : p ≤ 344) (hp : Nat.Prime p) (h1 : ¬ (p - 2).Prime) (h2 : ¬ (p - 6).Prime) :
    ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = p := by
  interval_cases p
  · exact exists_325 hp h1 h2
  · exact exists_326 hp h1 h2
  · exact exists_327 hp h1 h2
  · exact exists_328 hp h1 h2
  · exact exists_329 hp h1 h2
  · exact exists_330 hp h1 h2
  · exact exists_331 hp h1 h2
  · exact exists_332 hp h1 h2
  · exact exists_333 hp h1 h2
  · exact exists_334 hp h1 h2
  · exact exists_335 hp h1 h2
  · exact exists_336 hp h1 h2
  · exact exists_337 hp h1 h2
  · exact exists_338 hp h1 h2
  · exact exists_339 hp h1 h2
  · exact exists_340 hp h1 h2
  · exact exists_341 hp h1 h2
  · exact exists_342 hp h1 h2
  · exact exists_343 hp h1 h2
  · exact exists_344 hp h1 h2
private theorem exists_block_345_364 (p : ℕ) (hlo : 345 ≤ p) (hhi : p ≤ 364) (hp : Nat.Prime p) (h1 : ¬ (p - 2).Prime) (h2 : ¬ (p - 6).Prime) :
    ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = p := by
  interval_cases p
  · exact exists_345 hp h1 h2
  · exact exists_346 hp h1 h2
  · exact exists_347 hp h1 h2
  · exact exists_348 hp h1 h2
  · exact exists_349 hp h1 h2
  · exact exists_350 hp h1 h2
  · exact exists_351 hp h1 h2
  · exact exists_352 hp h1 h2
  · exact exists_353 hp h1 h2
  · exact exists_354 hp h1 h2
  · exact exists_355 hp h1 h2
  · exact exists_356 hp h1 h2
  · exact exists_357 hp h1 h2
  · exact exists_358 hp h1 h2
  · exact exists_359 hp h1 h2
  · exact exists_360 hp h1 h2
  · exact exists_361 hp h1 h2
  · exact exists_362 hp h1 h2
  · exact exists_363 hp h1 h2
  · exact exists_364 hp h1 h2
private theorem exists_block_365_384 (p : ℕ) (hlo : 365 ≤ p) (hhi : p ≤ 384) (hp : Nat.Prime p) (h1 : ¬ (p - 2).Prime) (h2 : ¬ (p - 6).Prime) :
    ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = p := by
  interval_cases p
  · exact exists_365 hp h1 h2
  · exact exists_366 hp h1 h2
  · exact exists_367 hp h1 h2
  · exact exists_368 hp h1 h2
  · exact exists_369 hp h1 h2
  · exact exists_370 hp h1 h2
  · exact exists_371 hp h1 h2
  · exact exists_372 hp h1 h2
  · exact exists_373 hp h1 h2
  · exact exists_374 hp h1 h2
  · exact exists_375 hp h1 h2
  · exact exists_376 hp h1 h2
  · exact exists_377 hp h1 h2
  · exact exists_378 hp h1 h2
  · exact exists_379 hp h1 h2
  · exact exists_380 hp h1 h2
  · exact exists_381 hp h1 h2
  · exact exists_382 hp h1 h2
  · exact exists_383 hp h1 h2
  · exact exists_384 hp h1 h2
private theorem exists_block_385_404 (p : ℕ) (hlo : 385 ≤ p) (hhi : p ≤ 404) (hp : Nat.Prime p) (h1 : ¬ (p - 2).Prime) (h2 : ¬ (p - 6).Prime) :
    ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = p := by
  interval_cases p
  · exact exists_385 hp h1 h2
  · exact exists_386 hp h1 h2
  · exact exists_387 hp h1 h2
  · exact exists_388 hp h1 h2
  · exact exists_389 hp h1 h2
  · exact exists_390 hp h1 h2
  · exact exists_391 hp h1 h2
  · exact exists_392 hp h1 h2
  · exact exists_393 hp h1 h2
  · exact exists_394 hp h1 h2
  · exact exists_395 hp h1 h2
  · exact exists_396 hp h1 h2
  · exact exists_397 hp h1 h2
  · exact exists_398 hp h1 h2
  · exact exists_399 hp h1 h2
  · exact exists_400 hp h1 h2
  · exact exists_401 hp h1 h2
  · exact exists_402 hp h1 h2
  · exact exists_403 hp h1 h2
  · exact exists_404 hp h1 h2
private theorem exists_block_405_424 (p : ℕ) (hlo : 405 ≤ p) (hhi : p ≤ 424) (hp : Nat.Prime p) (h1 : ¬ (p - 2).Prime) (h2 : ¬ (p - 6).Prime) :
    ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = p := by
  interval_cases p
  · exact exists_405 hp h1 h2
  · exact exists_406 hp h1 h2
  · exact exists_407 hp h1 h2
  · exact exists_408 hp h1 h2
  · exact exists_409 hp h1 h2
  · exact exists_410 hp h1 h2
  · exact exists_411 hp h1 h2
  · exact exists_412 hp h1 h2
  · exact exists_413 hp h1 h2
  · exact exists_414 hp h1 h2
  · exact exists_415 hp h1 h2
  · exact exists_416 hp h1 h2
  · exact exists_417 hp h1 h2
  · exact exists_418 hp h1 h2
  · exact exists_419 hp h1 h2
  · exact exists_420 hp h1 h2
  · exact exists_421 hp h1 h2
  · exact exists_422 hp h1 h2
  · exact exists_423 hp h1 h2
  · exact exists_424 hp h1 h2
private theorem exists_block_425_444 (p : ℕ) (hlo : 425 ≤ p) (hhi : p ≤ 444) (hp : Nat.Prime p) (h1 : ¬ (p - 2).Prime) (h2 : ¬ (p - 6).Prime) :
    ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = p := by
  interval_cases p
  · exact exists_425 hp h1 h2
  · exact exists_426 hp h1 h2
  · exact exists_427 hp h1 h2
  · exact exists_428 hp h1 h2
  · exact exists_429 hp h1 h2
  · exact exists_430 hp h1 h2
  · exact exists_431 hp h1 h2
  · exact exists_432 hp h1 h2
  · exact exists_433 hp h1 h2
  · exact exists_434 hp h1 h2
  · exact exists_435 hp h1 h2
  · exact exists_436 hp h1 h2
  · exact exists_437 hp h1 h2
  · exact exists_438 hp h1 h2
  · exact exists_439 hp h1 h2
  · exact exists_440 hp h1 h2
  · exact exists_441 hp h1 h2
  · exact exists_442 hp h1 h2
  · exact exists_443 hp h1 h2
  · exact exists_444 hp h1 h2
private theorem exists_block_445_464 (p : ℕ) (hlo : 445 ≤ p) (hhi : p ≤ 464) (hp : Nat.Prime p) (h1 : ¬ (p - 2).Prime) (h2 : ¬ (p - 6).Prime) :
    ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = p := by
  interval_cases p
  · exact exists_445 hp h1 h2
  · exact exists_446 hp h1 h2
  · exact exists_447 hp h1 h2
  · exact exists_448 hp h1 h2
  · exact exists_449 hp h1 h2
  · exact exists_450 hp h1 h2
  · exact exists_451 hp h1 h2
  · exact exists_452 hp h1 h2
  · exact exists_453 hp h1 h2
  · exact exists_454 hp h1 h2
  · exact exists_455 hp h1 h2
  · exact exists_456 hp h1 h2
  · exact exists_457 hp h1 h2
  · exact exists_458 hp h1 h2
  · exact exists_459 hp h1 h2
  · exact exists_460 hp h1 h2
  · exact exists_461 hp h1 h2
  · exact exists_462 hp h1 h2
  · exact exists_463 hp h1 h2
  · exact exists_464 hp h1 h2
private theorem exists_block_465_484 (p : ℕ) (hlo : 465 ≤ p) (hhi : p ≤ 484) (hp : Nat.Prime p) (h1 : ¬ (p - 2).Prime) (h2 : ¬ (p - 6).Prime) :
    ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = p := by
  interval_cases p
  · exact exists_465 hp h1 h2
  · exact exists_466 hp h1 h2
  · exact exists_467 hp h1 h2
  · exact exists_468 hp h1 h2
  · exact exists_469 hp h1 h2
  · exact exists_470 hp h1 h2
  · exact exists_471 hp h1 h2
  · exact exists_472 hp h1 h2
  · exact exists_473 hp h1 h2
  · exact exists_474 hp h1 h2
  · exact exists_475 hp h1 h2
  · exact exists_476 hp h1 h2
  · exact exists_477 hp h1 h2
  · exact exists_478 hp h1 h2
  · exact exists_479 hp h1 h2
  · exact exists_480 hp h1 h2
  · exact exists_481 hp h1 h2
  · exact exists_482 hp h1 h2
  · exact exists_483 hp h1 h2
  · exact exists_484 hp h1 h2
private theorem exists_block_485_504 (p : ℕ) (hlo : 485 ≤ p) (hhi : p ≤ 504) (hp : Nat.Prime p) (h1 : ¬ (p - 2).Prime) (h2 : ¬ (p - 6).Prime) :
    ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = p := by
  interval_cases p
  · exact exists_485 hp h1 h2
  · exact exists_486 hp h1 h2
  · exact exists_487 hp h1 h2
  · exact exists_488 hp h1 h2
  · exact exists_489 hp h1 h2
  · exact exists_490 hp h1 h2
  · exact exists_491 hp h1 h2
  · exact exists_492 hp h1 h2
  · exact exists_493 hp h1 h2
  · exact exists_494 hp h1 h2
  · exact exists_495 hp h1 h2
  · exact exists_496 hp h1 h2
  · exact exists_497 hp h1 h2
  · exact exists_498 hp h1 h2
  · exact exists_499 hp h1 h2
  · exact exists_500 hp h1 h2
  · exact exists_501 hp h1 h2
  · exact exists_502 hp h1 h2
  · exact exists_503 hp h1 h2
  · exact exists_504 hp h1 h2
private theorem exists_block_505_524 (p : ℕ) (hlo : 505 ≤ p) (hhi : p ≤ 524) (hp : Nat.Prime p) (h1 : ¬ (p - 2).Prime) (h2 : ¬ (p - 6).Prime) :
    ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = p := by
  interval_cases p
  · exact exists_505 hp h1 h2
  · exact exists_506 hp h1 h2
  · exact exists_507 hp h1 h2
  · exact exists_508 hp h1 h2
  · exact exists_509 hp h1 h2
  · exact exists_510 hp h1 h2
  · exact exists_511 hp h1 h2
  · exact exists_512 hp h1 h2
  · exact exists_513 hp h1 h2
  · exact exists_514 hp h1 h2
  · exact exists_515 hp h1 h2
  · exact exists_516 hp h1 h2
  · exact exists_517 hp h1 h2
  · exact exists_518 hp h1 h2
  · exact exists_519 hp h1 h2
  · exact exists_520 hp h1 h2
  · exact exists_521 hp h1 h2
  · exact exists_522 hp h1 h2
  · exact exists_523 hp h1 h2
  · exact exists_524 hp h1 h2
private theorem exists_block_525_544 (p : ℕ) (hlo : 525 ≤ p) (hhi : p ≤ 544) (hp : Nat.Prime p) (h1 : ¬ (p - 2).Prime) (h2 : ¬ (p - 6).Prime) :
    ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = p := by
  interval_cases p
  · exact exists_525 hp h1 h2
  · exact exists_526 hp h1 h2
  · exact exists_527 hp h1 h2
  · exact exists_528 hp h1 h2
  · exact exists_529 hp h1 h2
  · exact exists_530 hp h1 h2
  · exact exists_531 hp h1 h2
  · exact exists_532 hp h1 h2
  · exact exists_533 hp h1 h2
  · exact exists_534 hp h1 h2
  · exact exists_535 hp h1 h2
  · exact exists_536 hp h1 h2
  · exact exists_537 hp h1 h2
  · exact exists_538 hp h1 h2
  · exact exists_539 hp h1 h2
  · exact exists_540 hp h1 h2
  · exact exists_541 hp h1 h2
  · exact exists_542 hp h1 h2
  · exact exists_543 hp h1 h2
  · exact exists_544 hp h1 h2
private theorem exists_block_545_564 (p : ℕ) (hlo : 545 ≤ p) (hhi : p ≤ 564) (hp : Nat.Prime p) (h1 : ¬ (p - 2).Prime) (h2 : ¬ (p - 6).Prime) :
    ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = p := by
  interval_cases p
  · exact exists_545 hp h1 h2
  · exact exists_546 hp h1 h2
  · exact exists_547 hp h1 h2
  · exact exists_548 hp h1 h2
  · exact exists_549 hp h1 h2
  · exact exists_550 hp h1 h2
  · exact exists_551 hp h1 h2
  · exact exists_552 hp h1 h2
  · exact exists_553 hp h1 h2
  · exact exists_554 hp h1 h2
  · exact exists_555 hp h1 h2
  · exact exists_556 hp h1 h2
  · exact exists_557 hp h1 h2
  · exact exists_558 hp h1 h2
  · exact exists_559 hp h1 h2
  · exact exists_560 hp h1 h2
  · exact exists_561 hp h1 h2
  · exact exists_562 hp h1 h2
  · exact exists_563 hp h1 h2
  · exact exists_564 hp h1 h2
private theorem exists_block_565_584 (p : ℕ) (hlo : 565 ≤ p) (hhi : p ≤ 584) (hp : Nat.Prime p) (h1 : ¬ (p - 2).Prime) (h2 : ¬ (p - 6).Prime) :
    ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = p := by
  interval_cases p
  · exact exists_565 hp h1 h2
  · exact exists_566 hp h1 h2
  · exact exists_567 hp h1 h2
  · exact exists_568 hp h1 h2
  · exact exists_569 hp h1 h2
  · exact exists_570 hp h1 h2
  · exact exists_571 hp h1 h2
  · exact exists_572 hp h1 h2
  · exact exists_573 hp h1 h2
  · exact exists_574 hp h1 h2
  · exact exists_575 hp h1 h2
  · exact exists_576 hp h1 h2
  · exact exists_577 hp h1 h2
  · exact exists_578 hp h1 h2
  · exact exists_579 hp h1 h2
  · exact exists_580 hp h1 h2
  · exact exists_581 hp h1 h2
  · exact exists_582 hp h1 h2
  · exact exists_583 hp h1 h2
  · exact exists_584 hp h1 h2
private theorem exists_block_585_600 (p : ℕ) (hlo : 585 ≤ p) (hhi : p ≤ 600) (hp : Nat.Prime p) (h1 : ¬ (p - 2).Prime) (h2 : ¬ (p - 6).Prime) :
    ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = p := by
  interval_cases p
  · exact exists_585 hp h1 h2
  · exact exists_586 hp h1 h2
  · exact exists_587 hp h1 h2
  · exact exists_588 hp h1 h2
  · exact exists_589 hp h1 h2
  · exact exists_590 hp h1 h2
  · exact exists_591 hp h1 h2
  · exact exists_592 hp h1 h2
  · exact exists_593 hp h1 h2
  · exact exists_594 hp h1 h2
  · exact exists_595 hp h1 h2
  · exact exists_596 hp h1 h2
  · exact exists_597 hp h1 h2
  · exact exists_598 hp h1 h2
  · exact exists_599 hp h1 h2
  · exact exists_600 hp h1 h2

private theorem exists_of_range (p : ℕ) (hlo : 5 ≤ p) (hN : p ≤ 600) (hp : Nat.Prime p) (h1 : ¬ (p - 2).Prime) (h2 : ¬ (p - 6).Prime) :
    ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = p := by
  rcases Nat.lt_or_ge p 25 with h25 | h25
  · exact exists_block_5_24 p hlo (Nat.lt_succ_iff.mp h25) hp h1 h2
  rcases Nat.lt_or_ge p 45 with h45 | h45
  · exact exists_block_25_44 p h25 (Nat.lt_succ_iff.mp h45) hp h1 h2
  rcases Nat.lt_or_ge p 65 with h65 | h65
  · exact exists_block_45_64 p h45 (Nat.lt_succ_iff.mp h65) hp h1 h2
  rcases Nat.lt_or_ge p 85 with h85 | h85
  · exact exists_block_65_84 p h65 (Nat.lt_succ_iff.mp h85) hp h1 h2
  rcases Nat.lt_or_ge p 105 with h105 | h105
  · exact exists_block_85_104 p h85 (Nat.lt_succ_iff.mp h105) hp h1 h2
  rcases Nat.lt_or_ge p 125 with h125 | h125
  · exact exists_block_105_124 p h105 (Nat.lt_succ_iff.mp h125) hp h1 h2
  rcases Nat.lt_or_ge p 145 with h145 | h145
  · exact exists_block_125_144 p h125 (Nat.lt_succ_iff.mp h145) hp h1 h2
  rcases Nat.lt_or_ge p 165 with h165 | h165
  · exact exists_block_145_164 p h145 (Nat.lt_succ_iff.mp h165) hp h1 h2
  rcases Nat.lt_or_ge p 185 with h185 | h185
  · exact exists_block_165_184 p h165 (Nat.lt_succ_iff.mp h185) hp h1 h2
  rcases Nat.lt_or_ge p 205 with h205 | h205
  · exact exists_block_185_204 p h185 (Nat.lt_succ_iff.mp h205) hp h1 h2
  rcases Nat.lt_or_ge p 225 with h225 | h225
  · exact exists_block_205_224 p h205 (Nat.lt_succ_iff.mp h225) hp h1 h2
  rcases Nat.lt_or_ge p 245 with h245 | h245
  · exact exists_block_225_244 p h225 (Nat.lt_succ_iff.mp h245) hp h1 h2
  rcases Nat.lt_or_ge p 265 with h265 | h265
  · exact exists_block_245_264 p h245 (Nat.lt_succ_iff.mp h265) hp h1 h2
  rcases Nat.lt_or_ge p 285 with h285 | h285
  · exact exists_block_265_284 p h265 (Nat.lt_succ_iff.mp h285) hp h1 h2
  rcases Nat.lt_or_ge p 305 with h305 | h305
  · exact exists_block_285_304 p h285 (Nat.lt_succ_iff.mp h305) hp h1 h2
  rcases Nat.lt_or_ge p 325 with h325 | h325
  · exact exists_block_305_324 p h305 (Nat.lt_succ_iff.mp h325) hp h1 h2
  rcases Nat.lt_or_ge p 345 with h345 | h345
  · exact exists_block_325_344 p h325 (Nat.lt_succ_iff.mp h345) hp h1 h2
  rcases Nat.lt_or_ge p 365 with h365 | h365
  · exact exists_block_345_364 p h345 (Nat.lt_succ_iff.mp h365) hp h1 h2
  rcases Nat.lt_or_ge p 385 with h385 | h385
  · exact exists_block_365_384 p h365 (Nat.lt_succ_iff.mp h385) hp h1 h2
  rcases Nat.lt_or_ge p 405 with h405 | h405
  · exact exists_block_385_404 p h385 (Nat.lt_succ_iff.mp h405) hp h1 h2
  rcases Nat.lt_or_ge p 425 with h425 | h425
  · exact exists_block_405_424 p h405 (Nat.lt_succ_iff.mp h425) hp h1 h2
  rcases Nat.lt_or_ge p 445 with h445 | h445
  · exact exists_block_425_444 p h425 (Nat.lt_succ_iff.mp h445) hp h1 h2
  rcases Nat.lt_or_ge p 465 with h465 | h465
  · exact exists_block_445_464 p h445 (Nat.lt_succ_iff.mp h465) hp h1 h2
  rcases Nat.lt_or_ge p 485 with h485 | h485
  · exact exists_block_465_484 p h465 (Nat.lt_succ_iff.mp h485) hp h1 h2
  rcases Nat.lt_or_ge p 505 with h505 | h505
  · exact exists_block_485_504 p h485 (Nat.lt_succ_iff.mp h505) hp h1 h2
  rcases Nat.lt_or_ge p 525 with h525 | h525
  · exact exists_block_505_524 p h505 (Nat.lt_succ_iff.mp h525) hp h1 h2
  rcases Nat.lt_or_ge p 545 with h545 | h545
  · exact exists_block_525_544 p h525 (Nat.lt_succ_iff.mp h545) hp h1 h2
  rcases Nat.lt_or_ge p 565 with h565 | h565
  · exact exists_block_545_564 p h545 (Nat.lt_succ_iff.mp h565) hp h1 h2
  rcases Nat.lt_or_ge p 585 with h585 | h585
  · exact exists_block_565_584 p h565 (Nat.lt_succ_iff.mp h585) hp h1 h2
  exact exists_block_585_600 p h585 hN hp h1 h2

def H1 : Prop :=
  ∀ p : ℕ, 5 ≤ p → p ≤ 600 → p.Prime → ¬ (p - 2).Prime → ¬ (p - 6).Prime → ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = p

def H2 : Prop :=
  ∀ p : ℕ, 600 < p → p.Prime → ¬ (p - 2).Prime → ¬ (p - 6).Prime → ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = p

theorem H1_holds : H1 := by
  intro p hlo hhi hp h1 h2
  exact exists_of_range p hlo hhi hp h1 h2

theorem main : H1 → H2 → OMA.R_oeis_a144590_R1.H2 := by
  intro ha hb p hlo hp h1 h2
  rcases Nat.lt_or_ge 600 p with h | h
  · exact hb p h hp h1 h2
  · exact ha p hlo h hp h1 h2

end OMA.R_oeis_a144590_R1_H2_R1
