import OMAReductions.R_oeis_a145376_R2
import Mathlib

/-
  Explicit witnesses for primes P with 3 ≤ P ≤ 500 of H1 of oeis-a145376.R2.
  The leftover is the same statement for primes P > 500.
-/

namespace OMA.R_oeis_a145376_R2_H1_R1

private theorem exists_3 (hp : Nat.Prime 3) : ∃ q : ℕ, q.Prime ∧ (3 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (3 + 2)) ^ 2 < 8 * 3 + 1 :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4 (hp : Nat.Prime 4) : ∃ q : ℕ, q.Prime ∧ (4 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (4 + 2)) ^ 2 < 8 * 4 + 1 :=
  absurd hp (by norm_num)
private theorem exists_5 (hp : Nat.Prime 5) : ∃ q : ℕ, q.Prime ∧ (5 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (5 + 2)) ^ 2 < 8 * 5 + 1 :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6 (hp : Nat.Prime 6) : ∃ q : ℕ, q.Prime ∧ (6 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (6 + 2)) ^ 2 < 8 * 6 + 1 :=
  absurd hp (by norm_num)
private theorem exists_7 (hp : Nat.Prime 7) : ∃ q : ℕ, q.Prime ∧ (7 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (7 + 2)) ^ 2 < 8 * 7 + 1 :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8 (hp : Nat.Prime 8) : ∃ q : ℕ, q.Prime ∧ (8 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (8 + 2)) ^ 2 < 8 * 8 + 1 :=
  absurd hp (by norm_num)
private theorem exists_9 (hp : Nat.Prime 9) : ∃ q : ℕ, q.Prime ∧ (9 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (9 + 2)) ^ 2 < 8 * 9 + 1 :=
  absurd hp (by norm_num)
private theorem exists_10 (hp : Nat.Prime 10) : ∃ q : ℕ, q.Prime ∧ (10 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (10 + 2)) ^ 2 < 8 * 10 + 1 :=
  absurd hp (by norm_num)
private theorem exists_11 (hp : Nat.Prime 11) : ∃ q : ℕ, q.Prime ∧ (11 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (11 + 2)) ^ 2 < 8 * 11 + 1 :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_12 (hp : Nat.Prime 12) : ∃ q : ℕ, q.Prime ∧ (12 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (12 + 2)) ^ 2 < 8 * 12 + 1 :=
  absurd hp (by norm_num)
private theorem exists_13 (hp : Nat.Prime 13) : ∃ q : ℕ, q.Prime ∧ (13 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (13 + 2)) ^ 2 < 8 * 13 + 1 :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_14 (hp : Nat.Prime 14) : ∃ q : ℕ, q.Prime ∧ (14 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (14 + 2)) ^ 2 < 8 * 14 + 1 :=
  absurd hp (by norm_num)
private theorem exists_15 (hp : Nat.Prime 15) : ∃ q : ℕ, q.Prime ∧ (15 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (15 + 2)) ^ 2 < 8 * 15 + 1 :=
  absurd hp (by norm_num)
private theorem exists_16 (hp : Nat.Prime 16) : ∃ q : ℕ, q.Prime ∧ (16 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (16 + 2)) ^ 2 < 8 * 16 + 1 :=
  absurd hp (by norm_num)
private theorem exists_17 (hp : Nat.Prime 17) : ∃ q : ℕ, q.Prime ∧ (17 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (17 + 2)) ^ 2 < 8 * 17 + 1 :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18 (hp : Nat.Prime 18) : ∃ q : ℕ, q.Prime ∧ (18 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (18 + 2)) ^ 2 < 8 * 18 + 1 :=
  absurd hp (by norm_num)
private theorem exists_19 (hp : Nat.Prime 19) : ∃ q : ℕ, q.Prime ∧ (19 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (19 + 2)) ^ 2 < 8 * 19 + 1 :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20 (hp : Nat.Prime 20) : ∃ q : ℕ, q.Prime ∧ (20 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (20 + 2)) ^ 2 < 8 * 20 + 1 :=
  absurd hp (by norm_num)
private theorem exists_21 (hp : Nat.Prime 21) : ∃ q : ℕ, q.Prime ∧ (21 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (21 + 2)) ^ 2 < 8 * 21 + 1 :=
  absurd hp (by norm_num)
private theorem exists_22 (hp : Nat.Prime 22) : ∃ q : ℕ, q.Prime ∧ (22 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (22 + 2)) ^ 2 < 8 * 22 + 1 :=
  absurd hp (by norm_num)
private theorem exists_23 (hp : Nat.Prime 23) : ∃ q : ℕ, q.Prime ∧ (23 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (23 + 2)) ^ 2 < 8 * 23 + 1 :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_24 (hp : Nat.Prime 24) : ∃ q : ℕ, q.Prime ∧ (24 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (24 + 2)) ^ 2 < 8 * 24 + 1 :=
  absurd hp (by norm_num)
private theorem exists_25 (hp : Nat.Prime 25) : ∃ q : ℕ, q.Prime ∧ (25 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (25 + 2)) ^ 2 < 8 * 25 + 1 :=
  absurd hp (by norm_num)
private theorem exists_26 (hp : Nat.Prime 26) : ∃ q : ℕ, q.Prime ∧ (26 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (26 + 2)) ^ 2 < 8 * 26 + 1 :=
  absurd hp (by norm_num)
private theorem exists_27 (hp : Nat.Prime 27) : ∃ q : ℕ, q.Prime ∧ (27 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (27 + 2)) ^ 2 < 8 * 27 + 1 :=
  absurd hp (by norm_num)
private theorem exists_28 (hp : Nat.Prime 28) : ∃ q : ℕ, q.Prime ∧ (28 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (28 + 2)) ^ 2 < 8 * 28 + 1 :=
  absurd hp (by norm_num)
private theorem exists_29 (hp : Nat.Prime 29) : ∃ q : ℕ, q.Prime ∧ (29 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (29 + 2)) ^ 2 < 8 * 29 + 1 :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_30 (hp : Nat.Prime 30) : ∃ q : ℕ, q.Prime ∧ (30 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (30 + 2)) ^ 2 < 8 * 30 + 1 :=
  absurd hp (by norm_num)
private theorem exists_31 (hp : Nat.Prime 31) : ∃ q : ℕ, q.Prime ∧ (31 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (31 + 2)) ^ 2 < 8 * 31 + 1 :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_32 (hp : Nat.Prime 32) : ∃ q : ℕ, q.Prime ∧ (32 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (32 + 2)) ^ 2 < 8 * 32 + 1 :=
  absurd hp (by norm_num)
private theorem exists_33 (hp : Nat.Prime 33) : ∃ q : ℕ, q.Prime ∧ (33 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (33 + 2)) ^ 2 < 8 * 33 + 1 :=
  absurd hp (by norm_num)
private theorem exists_34 (hp : Nat.Prime 34) : ∃ q : ℕ, q.Prime ∧ (34 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (34 + 2)) ^ 2 < 8 * 34 + 1 :=
  absurd hp (by norm_num)
private theorem exists_35 (hp : Nat.Prime 35) : ∃ q : ℕ, q.Prime ∧ (35 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (35 + 2)) ^ 2 < 8 * 35 + 1 :=
  absurd hp (by norm_num)
private theorem exists_36 (hp : Nat.Prime 36) : ∃ q : ℕ, q.Prime ∧ (36 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (36 + 2)) ^ 2 < 8 * 36 + 1 :=
  absurd hp (by norm_num)
private theorem exists_37 (hp : Nat.Prime 37) : ∃ q : ℕ, q.Prime ∧ (37 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (37 + 2)) ^ 2 < 8 * 37 + 1 :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_38 (hp : Nat.Prime 38) : ∃ q : ℕ, q.Prime ∧ (38 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (38 + 2)) ^ 2 < 8 * 38 + 1 :=
  absurd hp (by norm_num)
private theorem exists_39 (hp : Nat.Prime 39) : ∃ q : ℕ, q.Prime ∧ (39 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (39 + 2)) ^ 2 < 8 * 39 + 1 :=
  absurd hp (by norm_num)
private theorem exists_40 (hp : Nat.Prime 40) : ∃ q : ℕ, q.Prime ∧ (40 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (40 + 2)) ^ 2 < 8 * 40 + 1 :=
  absurd hp (by norm_num)
private theorem exists_41 (hp : Nat.Prime 41) : ∃ q : ℕ, q.Prime ∧ (41 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (41 + 2)) ^ 2 < 8 * 41 + 1 :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_42 (hp : Nat.Prime 42) : ∃ q : ℕ, q.Prime ∧ (42 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (42 + 2)) ^ 2 < 8 * 42 + 1 :=
  absurd hp (by norm_num)
private theorem exists_43 (hp : Nat.Prime 43) : ∃ q : ℕ, q.Prime ∧ (43 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (43 + 2)) ^ 2 < 8 * 43 + 1 :=
  ⟨17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_44 (hp : Nat.Prime 44) : ∃ q : ℕ, q.Prime ∧ (44 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (44 + 2)) ^ 2 < 8 * 44 + 1 :=
  absurd hp (by norm_num)
private theorem exists_45 (hp : Nat.Prime 45) : ∃ q : ℕ, q.Prime ∧ (45 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (45 + 2)) ^ 2 < 8 * 45 + 1 :=
  absurd hp (by norm_num)
private theorem exists_46 (hp : Nat.Prime 46) : ∃ q : ℕ, q.Prime ∧ (46 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (46 + 2)) ^ 2 < 8 * 46 + 1 :=
  absurd hp (by norm_num)
private theorem exists_47 (hp : Nat.Prime 47) : ∃ q : ℕ, q.Prime ∧ (47 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (47 + 2)) ^ 2 < 8 * 47 + 1 :=
  ⟨17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48 (hp : Nat.Prime 48) : ∃ q : ℕ, q.Prime ∧ (48 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (48 + 2)) ^ 2 < 8 * 48 + 1 :=
  absurd hp (by norm_num)
private theorem exists_49 (hp : Nat.Prime 49) : ∃ q : ℕ, q.Prime ∧ (49 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (49 + 2)) ^ 2 < 8 * 49 + 1 :=
  absurd hp (by norm_num)
private theorem exists_50 (hp : Nat.Prime 50) : ∃ q : ℕ, q.Prime ∧ (50 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (50 + 2)) ^ 2 < 8 * 50 + 1 :=
  absurd hp (by norm_num)
private theorem exists_51 (hp : Nat.Prime 51) : ∃ q : ℕ, q.Prime ∧ (51 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (51 + 2)) ^ 2 < 8 * 51 + 1 :=
  absurd hp (by norm_num)
private theorem exists_52 (hp : Nat.Prime 52) : ∃ q : ℕ, q.Prime ∧ (52 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (52 + 2)) ^ 2 < 8 * 52 + 1 :=
  absurd hp (by norm_num)
private theorem exists_53 (hp : Nat.Prime 53) : ∃ q : ℕ, q.Prime ∧ (53 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (53 + 2)) ^ 2 < 8 * 53 + 1 :=
  ⟨19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_54 (hp : Nat.Prime 54) : ∃ q : ℕ, q.Prime ∧ (54 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (54 + 2)) ^ 2 < 8 * 54 + 1 :=
  absurd hp (by norm_num)
private theorem exists_55 (hp : Nat.Prime 55) : ∃ q : ℕ, q.Prime ∧ (55 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (55 + 2)) ^ 2 < 8 * 55 + 1 :=
  absurd hp (by norm_num)
private theorem exists_56 (hp : Nat.Prime 56) : ∃ q : ℕ, q.Prime ∧ (56 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (56 + 2)) ^ 2 < 8 * 56 + 1 :=
  absurd hp (by norm_num)
private theorem exists_57 (hp : Nat.Prime 57) : ∃ q : ℕ, q.Prime ∧ (57 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (57 + 2)) ^ 2 < 8 * 57 + 1 :=
  absurd hp (by norm_num)
private theorem exists_58 (hp : Nat.Prime 58) : ∃ q : ℕ, q.Prime ∧ (58 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (58 + 2)) ^ 2 < 8 * 58 + 1 :=
  absurd hp (by norm_num)
private theorem exists_59 (hp : Nat.Prime 59) : ∃ q : ℕ, q.Prime ∧ (59 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (59 + 2)) ^ 2 < 8 * 59 + 1 :=
  ⟨23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_60 (hp : Nat.Prime 60) : ∃ q : ℕ, q.Prime ∧ (60 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (60 + 2)) ^ 2 < 8 * 60 + 1 :=
  absurd hp (by norm_num)
private theorem exists_61 (hp : Nat.Prime 61) : ∃ q : ℕ, q.Prime ∧ (61 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (61 + 2)) ^ 2 < 8 * 61 + 1 :=
  ⟨23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_62 (hp : Nat.Prime 62) : ∃ q : ℕ, q.Prime ∧ (62 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (62 + 2)) ^ 2 < 8 * 62 + 1 :=
  absurd hp (by norm_num)
private theorem exists_63 (hp : Nat.Prime 63) : ∃ q : ℕ, q.Prime ∧ (63 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (63 + 2)) ^ 2 < 8 * 63 + 1 :=
  absurd hp (by norm_num)
private theorem exists_64 (hp : Nat.Prime 64) : ∃ q : ℕ, q.Prime ∧ (64 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (64 + 2)) ^ 2 < 8 * 64 + 1 :=
  absurd hp (by norm_num)
private theorem exists_65 (hp : Nat.Prime 65) : ∃ q : ℕ, q.Prime ∧ (65 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (65 + 2)) ^ 2 < 8 * 65 + 1 :=
  absurd hp (by norm_num)
private theorem exists_66 (hp : Nat.Prime 66) : ∃ q : ℕ, q.Prime ∧ (66 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (66 + 2)) ^ 2 < 8 * 66 + 1 :=
  absurd hp (by norm_num)
private theorem exists_67 (hp : Nat.Prime 67) : ∃ q : ℕ, q.Prime ∧ (67 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (67 + 2)) ^ 2 < 8 * 67 + 1 :=
  ⟨23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_68 (hp : Nat.Prime 68) : ∃ q : ℕ, q.Prime ∧ (68 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (68 + 2)) ^ 2 < 8 * 68 + 1 :=
  absurd hp (by norm_num)
private theorem exists_69 (hp : Nat.Prime 69) : ∃ q : ℕ, q.Prime ∧ (69 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (69 + 2)) ^ 2 < 8 * 69 + 1 :=
  absurd hp (by norm_num)
private theorem exists_70 (hp : Nat.Prime 70) : ∃ q : ℕ, q.Prime ∧ (70 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (70 + 2)) ^ 2 < 8 * 70 + 1 :=
  absurd hp (by norm_num)
private theorem exists_71 (hp : Nat.Prime 71) : ∃ q : ℕ, q.Prime ∧ (71 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (71 + 2)) ^ 2 < 8 * 71 + 1 :=
  ⟨29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_72 (hp : Nat.Prime 72) : ∃ q : ℕ, q.Prime ∧ (72 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (72 + 2)) ^ 2 < 8 * 72 + 1 :=
  absurd hp (by norm_num)
private theorem exists_73 (hp : Nat.Prime 73) : ∃ q : ℕ, q.Prime ∧ (73 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (73 + 2)) ^ 2 < 8 * 73 + 1 :=
  ⟨29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_74 (hp : Nat.Prime 74) : ∃ q : ℕ, q.Prime ∧ (74 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (74 + 2)) ^ 2 < 8 * 74 + 1 :=
  absurd hp (by norm_num)
private theorem exists_75 (hp : Nat.Prime 75) : ∃ q : ℕ, q.Prime ∧ (75 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (75 + 2)) ^ 2 < 8 * 75 + 1 :=
  absurd hp (by norm_num)
private theorem exists_76 (hp : Nat.Prime 76) : ∃ q : ℕ, q.Prime ∧ (76 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (76 + 2)) ^ 2 < 8 * 76 + 1 :=
  absurd hp (by norm_num)
private theorem exists_77 (hp : Nat.Prime 77) : ∃ q : ℕ, q.Prime ∧ (77 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (77 + 2)) ^ 2 < 8 * 77 + 1 :=
  absurd hp (by norm_num)
private theorem exists_78 (hp : Nat.Prime 78) : ∃ q : ℕ, q.Prime ∧ (78 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (78 + 2)) ^ 2 < 8 * 78 + 1 :=
  absurd hp (by norm_num)
private theorem exists_79 (hp : Nat.Prime 79) : ∃ q : ℕ, q.Prime ∧ (79 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (79 + 2)) ^ 2 < 8 * 79 + 1 :=
  ⟨29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80 (hp : Nat.Prime 80) : ∃ q : ℕ, q.Prime ∧ (80 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (80 + 2)) ^ 2 < 8 * 80 + 1 :=
  absurd hp (by norm_num)
private theorem exists_81 (hp : Nat.Prime 81) : ∃ q : ℕ, q.Prime ∧ (81 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (81 + 2)) ^ 2 < 8 * 81 + 1 :=
  absurd hp (by norm_num)
private theorem exists_82 (hp : Nat.Prime 82) : ∃ q : ℕ, q.Prime ∧ (82 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (82 + 2)) ^ 2 < 8 * 82 + 1 :=
  absurd hp (by norm_num)
private theorem exists_83 (hp : Nat.Prime 83) : ∃ q : ℕ, q.Prime ∧ (83 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (83 + 2)) ^ 2 < 8 * 83 + 1 :=
  ⟨31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_84 (hp : Nat.Prime 84) : ∃ q : ℕ, q.Prime ∧ (84 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (84 + 2)) ^ 2 < 8 * 84 + 1 :=
  absurd hp (by norm_num)
private theorem exists_85 (hp : Nat.Prime 85) : ∃ q : ℕ, q.Prime ∧ (85 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (85 + 2)) ^ 2 < 8 * 85 + 1 :=
  absurd hp (by norm_num)
private theorem exists_86 (hp : Nat.Prime 86) : ∃ q : ℕ, q.Prime ∧ (86 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (86 + 2)) ^ 2 < 8 * 86 + 1 :=
  absurd hp (by norm_num)
private theorem exists_87 (hp : Nat.Prime 87) : ∃ q : ℕ, q.Prime ∧ (87 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (87 + 2)) ^ 2 < 8 * 87 + 1 :=
  absurd hp (by norm_num)
private theorem exists_88 (hp : Nat.Prime 88) : ∃ q : ℕ, q.Prime ∧ (88 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (88 + 2)) ^ 2 < 8 * 88 + 1 :=
  absurd hp (by norm_num)
private theorem exists_89 (hp : Nat.Prime 89) : ∃ q : ℕ, q.Prime ∧ (89 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (89 + 2)) ^ 2 < 8 * 89 + 1 :=
  ⟨37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_90 (hp : Nat.Prime 90) : ∃ q : ℕ, q.Prime ∧ (90 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (90 + 2)) ^ 2 < 8 * 90 + 1 :=
  absurd hp (by norm_num)
private theorem exists_91 (hp : Nat.Prime 91) : ∃ q : ℕ, q.Prime ∧ (91 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (91 + 2)) ^ 2 < 8 * 91 + 1 :=
  absurd hp (by norm_num)
private theorem exists_92 (hp : Nat.Prime 92) : ∃ q : ℕ, q.Prime ∧ (92 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (92 + 2)) ^ 2 < 8 * 92 + 1 :=
  absurd hp (by norm_num)
private theorem exists_93 (hp : Nat.Prime 93) : ∃ q : ℕ, q.Prime ∧ (93 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (93 + 2)) ^ 2 < 8 * 93 + 1 :=
  absurd hp (by norm_num)
private theorem exists_94 (hp : Nat.Prime 94) : ∃ q : ℕ, q.Prime ∧ (94 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (94 + 2)) ^ 2 < 8 * 94 + 1 :=
  absurd hp (by norm_num)
private theorem exists_95 (hp : Nat.Prime 95) : ∃ q : ℕ, q.Prime ∧ (95 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (95 + 2)) ^ 2 < 8 * 95 + 1 :=
  absurd hp (by norm_num)
private theorem exists_96 (hp : Nat.Prime 96) : ∃ q : ℕ, q.Prime ∧ (96 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (96 + 2)) ^ 2 < 8 * 96 + 1 :=
  absurd hp (by norm_num)
private theorem exists_97 (hp : Nat.Prime 97) : ∃ q : ℕ, q.Prime ∧ (97 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (97 + 2)) ^ 2 < 8 * 97 + 1 :=
  ⟨37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_98 (hp : Nat.Prime 98) : ∃ q : ℕ, q.Prime ∧ (98 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (98 + 2)) ^ 2 < 8 * 98 + 1 :=
  absurd hp (by norm_num)
private theorem exists_99 (hp : Nat.Prime 99) : ∃ q : ℕ, q.Prime ∧ (99 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (99 + 2)) ^ 2 < 8 * 99 + 1 :=
  absurd hp (by norm_num)
private theorem exists_100 (hp : Nat.Prime 100) : ∃ q : ℕ, q.Prime ∧ (100 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (100 + 2)) ^ 2 < 8 * 100 + 1 :=
  absurd hp (by norm_num)
private theorem exists_101 (hp : Nat.Prime 101) : ∃ q : ℕ, q.Prime ∧ (101 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (101 + 2)) ^ 2 < 8 * 101 + 1 :=
  ⟨41, by norm_num, by norm_num, by norm_num⟩
private theorem exists_102 (hp : Nat.Prime 102) : ∃ q : ℕ, q.Prime ∧ (102 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (102 + 2)) ^ 2 < 8 * 102 + 1 :=
  absurd hp (by norm_num)
private theorem exists_103 (hp : Nat.Prime 103) : ∃ q : ℕ, q.Prime ∧ (103 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (103 + 2)) ^ 2 < 8 * 103 + 1 :=
  ⟨41, by norm_num, by norm_num, by norm_num⟩
private theorem exists_104 (hp : Nat.Prime 104) : ∃ q : ℕ, q.Prime ∧ (104 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (104 + 2)) ^ 2 < 8 * 104 + 1 :=
  absurd hp (by norm_num)
private theorem exists_105 (hp : Nat.Prime 105) : ∃ q : ℕ, q.Prime ∧ (105 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (105 + 2)) ^ 2 < 8 * 105 + 1 :=
  absurd hp (by norm_num)
private theorem exists_106 (hp : Nat.Prime 106) : ∃ q : ℕ, q.Prime ∧ (106 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (106 + 2)) ^ 2 < 8 * 106 + 1 :=
  absurd hp (by norm_num)
private theorem exists_107 (hp : Nat.Prime 107) : ∃ q : ℕ, q.Prime ∧ (107 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (107 + 2)) ^ 2 < 8 * 107 + 1 :=
  ⟨41, by norm_num, by norm_num, by norm_num⟩
private theorem exists_108 (hp : Nat.Prime 108) : ∃ q : ℕ, q.Prime ∧ (108 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (108 + 2)) ^ 2 < 8 * 108 + 1 :=
  absurd hp (by norm_num)
private theorem exists_109 (hp : Nat.Prime 109) : ∃ q : ℕ, q.Prime ∧ (109 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (109 + 2)) ^ 2 < 8 * 109 + 1 :=
  ⟨41, by norm_num, by norm_num, by norm_num⟩
private theorem exists_110 (hp : Nat.Prime 110) : ∃ q : ℕ, q.Prime ∧ (110 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (110 + 2)) ^ 2 < 8 * 110 + 1 :=
  absurd hp (by norm_num)
private theorem exists_111 (hp : Nat.Prime 111) : ∃ q : ℕ, q.Prime ∧ (111 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (111 + 2)) ^ 2 < 8 * 111 + 1 :=
  absurd hp (by norm_num)
private theorem exists_112 (hp : Nat.Prime 112) : ∃ q : ℕ, q.Prime ∧ (112 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (112 + 2)) ^ 2 < 8 * 112 + 1 :=
  absurd hp (by norm_num)
private theorem exists_113 (hp : Nat.Prime 113) : ∃ q : ℕ, q.Prime ∧ (113 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (113 + 2)) ^ 2 < 8 * 113 + 1 :=
  ⟨43, by norm_num, by norm_num, by norm_num⟩
private theorem exists_114 (hp : Nat.Prime 114) : ∃ q : ℕ, q.Prime ∧ (114 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (114 + 2)) ^ 2 < 8 * 114 + 1 :=
  absurd hp (by norm_num)
private theorem exists_115 (hp : Nat.Prime 115) : ∃ q : ℕ, q.Prime ∧ (115 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (115 + 2)) ^ 2 < 8 * 115 + 1 :=
  absurd hp (by norm_num)
private theorem exists_116 (hp : Nat.Prime 116) : ∃ q : ℕ, q.Prime ∧ (116 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (116 + 2)) ^ 2 < 8 * 116 + 1 :=
  absurd hp (by norm_num)
private theorem exists_117 (hp : Nat.Prime 117) : ∃ q : ℕ, q.Prime ∧ (117 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (117 + 2)) ^ 2 < 8 * 117 + 1 :=
  absurd hp (by norm_num)
private theorem exists_118 (hp : Nat.Prime 118) : ∃ q : ℕ, q.Prime ∧ (118 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (118 + 2)) ^ 2 < 8 * 118 + 1 :=
  absurd hp (by norm_num)
private theorem exists_119 (hp : Nat.Prime 119) : ∃ q : ℕ, q.Prime ∧ (119 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (119 + 2)) ^ 2 < 8 * 119 + 1 :=
  absurd hp (by norm_num)
private theorem exists_120 (hp : Nat.Prime 120) : ∃ q : ℕ, q.Prime ∧ (120 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (120 + 2)) ^ 2 < 8 * 120 + 1 :=
  absurd hp (by norm_num)
private theorem exists_121 (hp : Nat.Prime 121) : ∃ q : ℕ, q.Prime ∧ (121 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (121 + 2)) ^ 2 < 8 * 121 + 1 :=
  absurd hp (by norm_num)
private theorem exists_122 (hp : Nat.Prime 122) : ∃ q : ℕ, q.Prime ∧ (122 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (122 + 2)) ^ 2 < 8 * 122 + 1 :=
  absurd hp (by norm_num)
private theorem exists_123 (hp : Nat.Prime 123) : ∃ q : ℕ, q.Prime ∧ (123 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (123 + 2)) ^ 2 < 8 * 123 + 1 :=
  absurd hp (by norm_num)
private theorem exists_124 (hp : Nat.Prime 124) : ∃ q : ℕ, q.Prime ∧ (124 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (124 + 2)) ^ 2 < 8 * 124 + 1 :=
  absurd hp (by norm_num)
private theorem exists_125 (hp : Nat.Prime 125) : ∃ q : ℕ, q.Prime ∧ (125 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (125 + 2)) ^ 2 < 8 * 125 + 1 :=
  absurd hp (by norm_num)
private theorem exists_126 (hp : Nat.Prime 126) : ∃ q : ℕ, q.Prime ∧ (126 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (126 + 2)) ^ 2 < 8 * 126 + 1 :=
  absurd hp (by norm_num)
private theorem exists_127 (hp : Nat.Prime 127) : ∃ q : ℕ, q.Prime ∧ (127 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (127 + 2)) ^ 2 < 8 * 127 + 1 :=
  ⟨53, by norm_num, by norm_num, by norm_num⟩
private theorem exists_128 (hp : Nat.Prime 128) : ∃ q : ℕ, q.Prime ∧ (128 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (128 + 2)) ^ 2 < 8 * 128 + 1 :=
  absurd hp (by norm_num)
private theorem exists_129 (hp : Nat.Prime 129) : ∃ q : ℕ, q.Prime ∧ (129 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (129 + 2)) ^ 2 < 8 * 129 + 1 :=
  absurd hp (by norm_num)
private theorem exists_130 (hp : Nat.Prime 130) : ∃ q : ℕ, q.Prime ∧ (130 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (130 + 2)) ^ 2 < 8 * 130 + 1 :=
  absurd hp (by norm_num)
private theorem exists_131 (hp : Nat.Prime 131) : ∃ q : ℕ, q.Prime ∧ (131 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (131 + 2)) ^ 2 < 8 * 131 + 1 :=
  ⟨53, by norm_num, by norm_num, by norm_num⟩
private theorem exists_132 (hp : Nat.Prime 132) : ∃ q : ℕ, q.Prime ∧ (132 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (132 + 2)) ^ 2 < 8 * 132 + 1 :=
  absurd hp (by norm_num)
private theorem exists_133 (hp : Nat.Prime 133) : ∃ q : ℕ, q.Prime ∧ (133 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (133 + 2)) ^ 2 < 8 * 133 + 1 :=
  absurd hp (by norm_num)
private theorem exists_134 (hp : Nat.Prime 134) : ∃ q : ℕ, q.Prime ∧ (134 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (134 + 2)) ^ 2 < 8 * 134 + 1 :=
  absurd hp (by norm_num)
private theorem exists_135 (hp : Nat.Prime 135) : ∃ q : ℕ, q.Prime ∧ (135 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (135 + 2)) ^ 2 < 8 * 135 + 1 :=
  absurd hp (by norm_num)
private theorem exists_136 (hp : Nat.Prime 136) : ∃ q : ℕ, q.Prime ∧ (136 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (136 + 2)) ^ 2 < 8 * 136 + 1 :=
  absurd hp (by norm_num)
private theorem exists_137 (hp : Nat.Prime 137) : ∃ q : ℕ, q.Prime ∧ (137 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (137 + 2)) ^ 2 < 8 * 137 + 1 :=
  ⟨53, by norm_num, by norm_num, by norm_num⟩
private theorem exists_138 (hp : Nat.Prime 138) : ∃ q : ℕ, q.Prime ∧ (138 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (138 + 2)) ^ 2 < 8 * 138 + 1 :=
  absurd hp (by norm_num)
private theorem exists_139 (hp : Nat.Prime 139) : ∃ q : ℕ, q.Prime ∧ (139 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (139 + 2)) ^ 2 < 8 * 139 + 1 :=
  ⟨59, by norm_num, by norm_num, by norm_num⟩
private theorem exists_140 (hp : Nat.Prime 140) : ∃ q : ℕ, q.Prime ∧ (140 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (140 + 2)) ^ 2 < 8 * 140 + 1 :=
  absurd hp (by norm_num)
private theorem exists_141 (hp : Nat.Prime 141) : ∃ q : ℕ, q.Prime ∧ (141 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (141 + 2)) ^ 2 < 8 * 141 + 1 :=
  absurd hp (by norm_num)
private theorem exists_142 (hp : Nat.Prime 142) : ∃ q : ℕ, q.Prime ∧ (142 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (142 + 2)) ^ 2 < 8 * 142 + 1 :=
  absurd hp (by norm_num)
private theorem exists_143 (hp : Nat.Prime 143) : ∃ q : ℕ, q.Prime ∧ (143 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (143 + 2)) ^ 2 < 8 * 143 + 1 :=
  absurd hp (by norm_num)
private theorem exists_144 (hp : Nat.Prime 144) : ∃ q : ℕ, q.Prime ∧ (144 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (144 + 2)) ^ 2 < 8 * 144 + 1 :=
  absurd hp (by norm_num)
private theorem exists_145 (hp : Nat.Prime 145) : ∃ q : ℕ, q.Prime ∧ (145 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (145 + 2)) ^ 2 < 8 * 145 + 1 :=
  absurd hp (by norm_num)
private theorem exists_146 (hp : Nat.Prime 146) : ∃ q : ℕ, q.Prime ∧ (146 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (146 + 2)) ^ 2 < 8 * 146 + 1 :=
  absurd hp (by norm_num)
private theorem exists_147 (hp : Nat.Prime 147) : ∃ q : ℕ, q.Prime ∧ (147 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (147 + 2)) ^ 2 < 8 * 147 + 1 :=
  absurd hp (by norm_num)
private theorem exists_148 (hp : Nat.Prime 148) : ∃ q : ℕ, q.Prime ∧ (148 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (148 + 2)) ^ 2 < 8 * 148 + 1 :=
  absurd hp (by norm_num)
private theorem exists_149 (hp : Nat.Prime 149) : ∃ q : ℕ, q.Prime ∧ (149 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (149 + 2)) ^ 2 < 8 * 149 + 1 :=
  ⟨59, by norm_num, by norm_num, by norm_num⟩
private theorem exists_150 (hp : Nat.Prime 150) : ∃ q : ℕ, q.Prime ∧ (150 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (150 + 2)) ^ 2 < 8 * 150 + 1 :=
  absurd hp (by norm_num)
private theorem exists_151 (hp : Nat.Prime 151) : ∃ q : ℕ, q.Prime ∧ (151 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (151 + 2)) ^ 2 < 8 * 151 + 1 :=
  ⟨61, by norm_num, by norm_num, by norm_num⟩
private theorem exists_152 (hp : Nat.Prime 152) : ∃ q : ℕ, q.Prime ∧ (152 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (152 + 2)) ^ 2 < 8 * 152 + 1 :=
  absurd hp (by norm_num)
private theorem exists_153 (hp : Nat.Prime 153) : ∃ q : ℕ, q.Prime ∧ (153 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (153 + 2)) ^ 2 < 8 * 153 + 1 :=
  absurd hp (by norm_num)
private theorem exists_154 (hp : Nat.Prime 154) : ∃ q : ℕ, q.Prime ∧ (154 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (154 + 2)) ^ 2 < 8 * 154 + 1 :=
  absurd hp (by norm_num)
private theorem exists_155 (hp : Nat.Prime 155) : ∃ q : ℕ, q.Prime ∧ (155 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (155 + 2)) ^ 2 < 8 * 155 + 1 :=
  absurd hp (by norm_num)
private theorem exists_156 (hp : Nat.Prime 156) : ∃ q : ℕ, q.Prime ∧ (156 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (156 + 2)) ^ 2 < 8 * 156 + 1 :=
  absurd hp (by norm_num)
private theorem exists_157 (hp : Nat.Prime 157) : ∃ q : ℕ, q.Prime ∧ (157 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (157 + 2)) ^ 2 < 8 * 157 + 1 :=
  ⟨67, by norm_num, by norm_num, by norm_num⟩
private theorem exists_158 (hp : Nat.Prime 158) : ∃ q : ℕ, q.Prime ∧ (158 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (158 + 2)) ^ 2 < 8 * 158 + 1 :=
  absurd hp (by norm_num)
private theorem exists_159 (hp : Nat.Prime 159) : ∃ q : ℕ, q.Prime ∧ (159 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (159 + 2)) ^ 2 < 8 * 159 + 1 :=
  absurd hp (by norm_num)
private theorem exists_160 (hp : Nat.Prime 160) : ∃ q : ℕ, q.Prime ∧ (160 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (160 + 2)) ^ 2 < 8 * 160 + 1 :=
  absurd hp (by norm_num)
private theorem exists_161 (hp : Nat.Prime 161) : ∃ q : ℕ, q.Prime ∧ (161 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (161 + 2)) ^ 2 < 8 * 161 + 1 :=
  absurd hp (by norm_num)
private theorem exists_162 (hp : Nat.Prime 162) : ∃ q : ℕ, q.Prime ∧ (162 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (162 + 2)) ^ 2 < 8 * 162 + 1 :=
  absurd hp (by norm_num)
private theorem exists_163 (hp : Nat.Prime 163) : ∃ q : ℕ, q.Prime ∧ (163 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (163 + 2)) ^ 2 < 8 * 163 + 1 :=
  ⟨67, by norm_num, by norm_num, by norm_num⟩
private theorem exists_164 (hp : Nat.Prime 164) : ∃ q : ℕ, q.Prime ∧ (164 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (164 + 2)) ^ 2 < 8 * 164 + 1 :=
  absurd hp (by norm_num)
private theorem exists_165 (hp : Nat.Prime 165) : ∃ q : ℕ, q.Prime ∧ (165 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (165 + 2)) ^ 2 < 8 * 165 + 1 :=
  absurd hp (by norm_num)
private theorem exists_166 (hp : Nat.Prime 166) : ∃ q : ℕ, q.Prime ∧ (166 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (166 + 2)) ^ 2 < 8 * 166 + 1 :=
  absurd hp (by norm_num)
private theorem exists_167 (hp : Nat.Prime 167) : ∃ q : ℕ, q.Prime ∧ (167 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (167 + 2)) ^ 2 < 8 * 167 + 1 :=
  ⟨67, by norm_num, by norm_num, by norm_num⟩
private theorem exists_168 (hp : Nat.Prime 168) : ∃ q : ℕ, q.Prime ∧ (168 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (168 + 2)) ^ 2 < 8 * 168 + 1 :=
  absurd hp (by norm_num)
private theorem exists_169 (hp : Nat.Prime 169) : ∃ q : ℕ, q.Prime ∧ (169 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (169 + 2)) ^ 2 < 8 * 169 + 1 :=
  absurd hp (by norm_num)
private theorem exists_170 (hp : Nat.Prime 170) : ∃ q : ℕ, q.Prime ∧ (170 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (170 + 2)) ^ 2 < 8 * 170 + 1 :=
  absurd hp (by norm_num)
private theorem exists_171 (hp : Nat.Prime 171) : ∃ q : ℕ, q.Prime ∧ (171 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (171 + 2)) ^ 2 < 8 * 171 + 1 :=
  absurd hp (by norm_num)
private theorem exists_172 (hp : Nat.Prime 172) : ∃ q : ℕ, q.Prime ∧ (172 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (172 + 2)) ^ 2 < 8 * 172 + 1 :=
  absurd hp (by norm_num)
private theorem exists_173 (hp : Nat.Prime 173) : ∃ q : ℕ, q.Prime ∧ (173 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (173 + 2)) ^ 2 < 8 * 173 + 1 :=
  ⟨71, by norm_num, by norm_num, by norm_num⟩
private theorem exists_174 (hp : Nat.Prime 174) : ∃ q : ℕ, q.Prime ∧ (174 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (174 + 2)) ^ 2 < 8 * 174 + 1 :=
  absurd hp (by norm_num)
private theorem exists_175 (hp : Nat.Prime 175) : ∃ q : ℕ, q.Prime ∧ (175 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (175 + 2)) ^ 2 < 8 * 175 + 1 :=
  absurd hp (by norm_num)
private theorem exists_176 (hp : Nat.Prime 176) : ∃ q : ℕ, q.Prime ∧ (176 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (176 + 2)) ^ 2 < 8 * 176 + 1 :=
  absurd hp (by norm_num)
private theorem exists_177 (hp : Nat.Prime 177) : ∃ q : ℕ, q.Prime ∧ (177 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (177 + 2)) ^ 2 < 8 * 177 + 1 :=
  absurd hp (by norm_num)
private theorem exists_178 (hp : Nat.Prime 178) : ∃ q : ℕ, q.Prime ∧ (178 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (178 + 2)) ^ 2 < 8 * 178 + 1 :=
  absurd hp (by norm_num)
private theorem exists_179 (hp : Nat.Prime 179) : ∃ q : ℕ, q.Prime ∧ (179 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (179 + 2)) ^ 2 < 8 * 179 + 1 :=
  ⟨73, by norm_num, by norm_num, by norm_num⟩
private theorem exists_180 (hp : Nat.Prime 180) : ∃ q : ℕ, q.Prime ∧ (180 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (180 + 2)) ^ 2 < 8 * 180 + 1 :=
  absurd hp (by norm_num)
private theorem exists_181 (hp : Nat.Prime 181) : ∃ q : ℕ, q.Prime ∧ (181 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (181 + 2)) ^ 2 < 8 * 181 + 1 :=
  ⟨73, by norm_num, by norm_num, by norm_num⟩
private theorem exists_182 (hp : Nat.Prime 182) : ∃ q : ℕ, q.Prime ∧ (182 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (182 + 2)) ^ 2 < 8 * 182 + 1 :=
  absurd hp (by norm_num)
private theorem exists_183 (hp : Nat.Prime 183) : ∃ q : ℕ, q.Prime ∧ (183 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (183 + 2)) ^ 2 < 8 * 183 + 1 :=
  absurd hp (by norm_num)
private theorem exists_184 (hp : Nat.Prime 184) : ∃ q : ℕ, q.Prime ∧ (184 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (184 + 2)) ^ 2 < 8 * 184 + 1 :=
  absurd hp (by norm_num)
private theorem exists_185 (hp : Nat.Prime 185) : ∃ q : ℕ, q.Prime ∧ (185 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (185 + 2)) ^ 2 < 8 * 185 + 1 :=
  absurd hp (by norm_num)
private theorem exists_186 (hp : Nat.Prime 186) : ∃ q : ℕ, q.Prime ∧ (186 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (186 + 2)) ^ 2 < 8 * 186 + 1 :=
  absurd hp (by norm_num)
private theorem exists_187 (hp : Nat.Prime 187) : ∃ q : ℕ, q.Prime ∧ (187 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (187 + 2)) ^ 2 < 8 * 187 + 1 :=
  absurd hp (by norm_num)
private theorem exists_188 (hp : Nat.Prime 188) : ∃ q : ℕ, q.Prime ∧ (188 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (188 + 2)) ^ 2 < 8 * 188 + 1 :=
  absurd hp (by norm_num)
private theorem exists_189 (hp : Nat.Prime 189) : ∃ q : ℕ, q.Prime ∧ (189 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (189 + 2)) ^ 2 < 8 * 189 + 1 :=
  absurd hp (by norm_num)
private theorem exists_190 (hp : Nat.Prime 190) : ∃ q : ℕ, q.Prime ∧ (190 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (190 + 2)) ^ 2 < 8 * 190 + 1 :=
  absurd hp (by norm_num)
private theorem exists_191 (hp : Nat.Prime 191) : ∃ q : ℕ, q.Prime ∧ (191 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (191 + 2)) ^ 2 < 8 * 191 + 1 :=
  ⟨79, by norm_num, by norm_num, by norm_num⟩
private theorem exists_192 (hp : Nat.Prime 192) : ∃ q : ℕ, q.Prime ∧ (192 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (192 + 2)) ^ 2 < 8 * 192 + 1 :=
  absurd hp (by norm_num)
private theorem exists_193 (hp : Nat.Prime 193) : ∃ q : ℕ, q.Prime ∧ (193 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (193 + 2)) ^ 2 < 8 * 193 + 1 :=
  ⟨79, by norm_num, by norm_num, by norm_num⟩
private theorem exists_194 (hp : Nat.Prime 194) : ∃ q : ℕ, q.Prime ∧ (194 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (194 + 2)) ^ 2 < 8 * 194 + 1 :=
  absurd hp (by norm_num)
private theorem exists_195 (hp : Nat.Prime 195) : ∃ q : ℕ, q.Prime ∧ (195 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (195 + 2)) ^ 2 < 8 * 195 + 1 :=
  absurd hp (by norm_num)
private theorem exists_196 (hp : Nat.Prime 196) : ∃ q : ℕ, q.Prime ∧ (196 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (196 + 2)) ^ 2 < 8 * 196 + 1 :=
  absurd hp (by norm_num)
private theorem exists_197 (hp : Nat.Prime 197) : ∃ q : ℕ, q.Prime ∧ (197 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (197 + 2)) ^ 2 < 8 * 197 + 1 :=
  ⟨83, by norm_num, by norm_num, by norm_num⟩
private theorem exists_198 (hp : Nat.Prime 198) : ∃ q : ℕ, q.Prime ∧ (198 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (198 + 2)) ^ 2 < 8 * 198 + 1 :=
  absurd hp (by norm_num)
private theorem exists_199 (hp : Nat.Prime 199) : ∃ q : ℕ, q.Prime ∧ (199 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (199 + 2)) ^ 2 < 8 * 199 + 1 :=
  ⟨83, by norm_num, by norm_num, by norm_num⟩
private theorem exists_200 (hp : Nat.Prime 200) : ∃ q : ℕ, q.Prime ∧ (200 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (200 + 2)) ^ 2 < 8 * 200 + 1 :=
  absurd hp (by norm_num)
private theorem exists_201 (hp : Nat.Prime 201) : ∃ q : ℕ, q.Prime ∧ (201 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (201 + 2)) ^ 2 < 8 * 201 + 1 :=
  absurd hp (by norm_num)
private theorem exists_202 (hp : Nat.Prime 202) : ∃ q : ℕ, q.Prime ∧ (202 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (202 + 2)) ^ 2 < 8 * 202 + 1 :=
  absurd hp (by norm_num)
private theorem exists_203 (hp : Nat.Prime 203) : ∃ q : ℕ, q.Prime ∧ (203 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (203 + 2)) ^ 2 < 8 * 203 + 1 :=
  absurd hp (by norm_num)
private theorem exists_204 (hp : Nat.Prime 204) : ∃ q : ℕ, q.Prime ∧ (204 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (204 + 2)) ^ 2 < 8 * 204 + 1 :=
  absurd hp (by norm_num)
private theorem exists_205 (hp : Nat.Prime 205) : ∃ q : ℕ, q.Prime ∧ (205 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (205 + 2)) ^ 2 < 8 * 205 + 1 :=
  absurd hp (by norm_num)
private theorem exists_206 (hp : Nat.Prime 206) : ∃ q : ℕ, q.Prime ∧ (206 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (206 + 2)) ^ 2 < 8 * 206 + 1 :=
  absurd hp (by norm_num)
private theorem exists_207 (hp : Nat.Prime 207) : ∃ q : ℕ, q.Prime ∧ (207 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (207 + 2)) ^ 2 < 8 * 207 + 1 :=
  absurd hp (by norm_num)
private theorem exists_208 (hp : Nat.Prime 208) : ∃ q : ℕ, q.Prime ∧ (208 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (208 + 2)) ^ 2 < 8 * 208 + 1 :=
  absurd hp (by norm_num)
private theorem exists_209 (hp : Nat.Prime 209) : ∃ q : ℕ, q.Prime ∧ (209 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (209 + 2)) ^ 2 < 8 * 209 + 1 :=
  absurd hp (by norm_num)
private theorem exists_210 (hp : Nat.Prime 210) : ∃ q : ℕ, q.Prime ∧ (210 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (210 + 2)) ^ 2 < 8 * 210 + 1 :=
  absurd hp (by norm_num)
private theorem exists_211 (hp : Nat.Prime 211) : ∃ q : ℕ, q.Prime ∧ (211 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (211 + 2)) ^ 2 < 8 * 211 + 1 :=
  ⟨89, by norm_num, by norm_num, by norm_num⟩
private theorem exists_212 (hp : Nat.Prime 212) : ∃ q : ℕ, q.Prime ∧ (212 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (212 + 2)) ^ 2 < 8 * 212 + 1 :=
  absurd hp (by norm_num)
private theorem exists_213 (hp : Nat.Prime 213) : ∃ q : ℕ, q.Prime ∧ (213 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (213 + 2)) ^ 2 < 8 * 213 + 1 :=
  absurd hp (by norm_num)
private theorem exists_214 (hp : Nat.Prime 214) : ∃ q : ℕ, q.Prime ∧ (214 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (214 + 2)) ^ 2 < 8 * 214 + 1 :=
  absurd hp (by norm_num)
private theorem exists_215 (hp : Nat.Prime 215) : ∃ q : ℕ, q.Prime ∧ (215 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (215 + 2)) ^ 2 < 8 * 215 + 1 :=
  absurd hp (by norm_num)
private theorem exists_216 (hp : Nat.Prime 216) : ∃ q : ℕ, q.Prime ∧ (216 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (216 + 2)) ^ 2 < 8 * 216 + 1 :=
  absurd hp (by norm_num)
private theorem exists_217 (hp : Nat.Prime 217) : ∃ q : ℕ, q.Prime ∧ (217 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (217 + 2)) ^ 2 < 8 * 217 + 1 :=
  absurd hp (by norm_num)
private theorem exists_218 (hp : Nat.Prime 218) : ∃ q : ℕ, q.Prime ∧ (218 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (218 + 2)) ^ 2 < 8 * 218 + 1 :=
  absurd hp (by norm_num)
private theorem exists_219 (hp : Nat.Prime 219) : ∃ q : ℕ, q.Prime ∧ (219 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (219 + 2)) ^ 2 < 8 * 219 + 1 :=
  absurd hp (by norm_num)
private theorem exists_220 (hp : Nat.Prime 220) : ∃ q : ℕ, q.Prime ∧ (220 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (220 + 2)) ^ 2 < 8 * 220 + 1 :=
  absurd hp (by norm_num)
private theorem exists_221 (hp : Nat.Prime 221) : ∃ q : ℕ, q.Prime ∧ (221 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (221 + 2)) ^ 2 < 8 * 221 + 1 :=
  absurd hp (by norm_num)
private theorem exists_222 (hp : Nat.Prime 222) : ∃ q : ℕ, q.Prime ∧ (222 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (222 + 2)) ^ 2 < 8 * 222 + 1 :=
  absurd hp (by norm_num)
private theorem exists_223 (hp : Nat.Prime 223) : ∃ q : ℕ, q.Prime ∧ (223 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (223 + 2)) ^ 2 < 8 * 223 + 1 :=
  ⟨97, by norm_num, by norm_num, by norm_num⟩
private theorem exists_224 (hp : Nat.Prime 224) : ∃ q : ℕ, q.Prime ∧ (224 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (224 + 2)) ^ 2 < 8 * 224 + 1 :=
  absurd hp (by norm_num)
private theorem exists_225 (hp : Nat.Prime 225) : ∃ q : ℕ, q.Prime ∧ (225 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (225 + 2)) ^ 2 < 8 * 225 + 1 :=
  absurd hp (by norm_num)
private theorem exists_226 (hp : Nat.Prime 226) : ∃ q : ℕ, q.Prime ∧ (226 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (226 + 2)) ^ 2 < 8 * 226 + 1 :=
  absurd hp (by norm_num)
private theorem exists_227 (hp : Nat.Prime 227) : ∃ q : ℕ, q.Prime ∧ (227 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (227 + 2)) ^ 2 < 8 * 227 + 1 :=
  ⟨97, by norm_num, by norm_num, by norm_num⟩
private theorem exists_228 (hp : Nat.Prime 228) : ∃ q : ℕ, q.Prime ∧ (228 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (228 + 2)) ^ 2 < 8 * 228 + 1 :=
  absurd hp (by norm_num)
private theorem exists_229 (hp : Nat.Prime 229) : ∃ q : ℕ, q.Prime ∧ (229 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (229 + 2)) ^ 2 < 8 * 229 + 1 :=
  ⟨97, by norm_num, by norm_num, by norm_num⟩
private theorem exists_230 (hp : Nat.Prime 230) : ∃ q : ℕ, q.Prime ∧ (230 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (230 + 2)) ^ 2 < 8 * 230 + 1 :=
  absurd hp (by norm_num)
private theorem exists_231 (hp : Nat.Prime 231) : ∃ q : ℕ, q.Prime ∧ (231 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (231 + 2)) ^ 2 < 8 * 231 + 1 :=
  absurd hp (by norm_num)
private theorem exists_232 (hp : Nat.Prime 232) : ∃ q : ℕ, q.Prime ∧ (232 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (232 + 2)) ^ 2 < 8 * 232 + 1 :=
  absurd hp (by norm_num)
private theorem exists_233 (hp : Nat.Prime 233) : ∃ q : ℕ, q.Prime ∧ (233 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (233 + 2)) ^ 2 < 8 * 233 + 1 :=
  ⟨97, by norm_num, by norm_num, by norm_num⟩
private theorem exists_234 (hp : Nat.Prime 234) : ∃ q : ℕ, q.Prime ∧ (234 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (234 + 2)) ^ 2 < 8 * 234 + 1 :=
  absurd hp (by norm_num)
private theorem exists_235 (hp : Nat.Prime 235) : ∃ q : ℕ, q.Prime ∧ (235 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (235 + 2)) ^ 2 < 8 * 235 + 1 :=
  absurd hp (by norm_num)
private theorem exists_236 (hp : Nat.Prime 236) : ∃ q : ℕ, q.Prime ∧ (236 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (236 + 2)) ^ 2 < 8 * 236 + 1 :=
  absurd hp (by norm_num)
private theorem exists_237 (hp : Nat.Prime 237) : ∃ q : ℕ, q.Prime ∧ (237 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (237 + 2)) ^ 2 < 8 * 237 + 1 :=
  absurd hp (by norm_num)
private theorem exists_238 (hp : Nat.Prime 238) : ∃ q : ℕ, q.Prime ∧ (238 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (238 + 2)) ^ 2 < 8 * 238 + 1 :=
  absurd hp (by norm_num)
private theorem exists_239 (hp : Nat.Prime 239) : ∃ q : ℕ, q.Prime ∧ (239 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (239 + 2)) ^ 2 < 8 * 239 + 1 :=
  ⟨101, by norm_num, by norm_num, by norm_num⟩
private theorem exists_240 (hp : Nat.Prime 240) : ∃ q : ℕ, q.Prime ∧ (240 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (240 + 2)) ^ 2 < 8 * 240 + 1 :=
  absurd hp (by norm_num)
private theorem exists_241 (hp : Nat.Prime 241) : ∃ q : ℕ, q.Prime ∧ (241 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (241 + 2)) ^ 2 < 8 * 241 + 1 :=
  ⟨101, by norm_num, by norm_num, by norm_num⟩
private theorem exists_242 (hp : Nat.Prime 242) : ∃ q : ℕ, q.Prime ∧ (242 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (242 + 2)) ^ 2 < 8 * 242 + 1 :=
  absurd hp (by norm_num)
private theorem exists_243 (hp : Nat.Prime 243) : ∃ q : ℕ, q.Prime ∧ (243 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (243 + 2)) ^ 2 < 8 * 243 + 1 :=
  absurd hp (by norm_num)
private theorem exists_244 (hp : Nat.Prime 244) : ∃ q : ℕ, q.Prime ∧ (244 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (244 + 2)) ^ 2 < 8 * 244 + 1 :=
  absurd hp (by norm_num)
private theorem exists_245 (hp : Nat.Prime 245) : ∃ q : ℕ, q.Prime ∧ (245 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (245 + 2)) ^ 2 < 8 * 245 + 1 :=
  absurd hp (by norm_num)
private theorem exists_246 (hp : Nat.Prime 246) : ∃ q : ℕ, q.Prime ∧ (246 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (246 + 2)) ^ 2 < 8 * 246 + 1 :=
  absurd hp (by norm_num)
private theorem exists_247 (hp : Nat.Prime 247) : ∃ q : ℕ, q.Prime ∧ (247 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (247 + 2)) ^ 2 < 8 * 247 + 1 :=
  absurd hp (by norm_num)
private theorem exists_248 (hp : Nat.Prime 248) : ∃ q : ℕ, q.Prime ∧ (248 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (248 + 2)) ^ 2 < 8 * 248 + 1 :=
  absurd hp (by norm_num)
private theorem exists_249 (hp : Nat.Prime 249) : ∃ q : ℕ, q.Prime ∧ (249 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (249 + 2)) ^ 2 < 8 * 249 + 1 :=
  absurd hp (by norm_num)
private theorem exists_250 (hp : Nat.Prime 250) : ∃ q : ℕ, q.Prime ∧ (250 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (250 + 2)) ^ 2 < 8 * 250 + 1 :=
  absurd hp (by norm_num)
private theorem exists_251 (hp : Nat.Prime 251) : ∃ q : ℕ, q.Prime ∧ (251 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (251 + 2)) ^ 2 < 8 * 251 + 1 :=
  ⟨107, by norm_num, by norm_num, by norm_num⟩
private theorem exists_252 (hp : Nat.Prime 252) : ∃ q : ℕ, q.Prime ∧ (252 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (252 + 2)) ^ 2 < 8 * 252 + 1 :=
  absurd hp (by norm_num)
private theorem exists_253 (hp : Nat.Prime 253) : ∃ q : ℕ, q.Prime ∧ (253 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (253 + 2)) ^ 2 < 8 * 253 + 1 :=
  absurd hp (by norm_num)
private theorem exists_254 (hp : Nat.Prime 254) : ∃ q : ℕ, q.Prime ∧ (254 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (254 + 2)) ^ 2 < 8 * 254 + 1 :=
  absurd hp (by norm_num)
private theorem exists_255 (hp : Nat.Prime 255) : ∃ q : ℕ, q.Prime ∧ (255 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (255 + 2)) ^ 2 < 8 * 255 + 1 :=
  absurd hp (by norm_num)
private theorem exists_256 (hp : Nat.Prime 256) : ∃ q : ℕ, q.Prime ∧ (256 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (256 + 2)) ^ 2 < 8 * 256 + 1 :=
  absurd hp (by norm_num)
private theorem exists_257 (hp : Nat.Prime 257) : ∃ q : ℕ, q.Prime ∧ (257 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (257 + 2)) ^ 2 < 8 * 257 + 1 :=
  ⟨107, by norm_num, by norm_num, by norm_num⟩
private theorem exists_258 (hp : Nat.Prime 258) : ∃ q : ℕ, q.Prime ∧ (258 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (258 + 2)) ^ 2 < 8 * 258 + 1 :=
  absurd hp (by norm_num)
private theorem exists_259 (hp : Nat.Prime 259) : ∃ q : ℕ, q.Prime ∧ (259 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (259 + 2)) ^ 2 < 8 * 259 + 1 :=
  absurd hp (by norm_num)
private theorem exists_260 (hp : Nat.Prime 260) : ∃ q : ℕ, q.Prime ∧ (260 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (260 + 2)) ^ 2 < 8 * 260 + 1 :=
  absurd hp (by norm_num)
private theorem exists_261 (hp : Nat.Prime 261) : ∃ q : ℕ, q.Prime ∧ (261 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (261 + 2)) ^ 2 < 8 * 261 + 1 :=
  absurd hp (by norm_num)
private theorem exists_262 (hp : Nat.Prime 262) : ∃ q : ℕ, q.Prime ∧ (262 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (262 + 2)) ^ 2 < 8 * 262 + 1 :=
  absurd hp (by norm_num)
private theorem exists_263 (hp : Nat.Prime 263) : ∃ q : ℕ, q.Prime ∧ (263 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (263 + 2)) ^ 2 < 8 * 263 + 1 :=
  ⟨113, by norm_num, by norm_num, by norm_num⟩
private theorem exists_264 (hp : Nat.Prime 264) : ∃ q : ℕ, q.Prime ∧ (264 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (264 + 2)) ^ 2 < 8 * 264 + 1 :=
  absurd hp (by norm_num)
private theorem exists_265 (hp : Nat.Prime 265) : ∃ q : ℕ, q.Prime ∧ (265 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (265 + 2)) ^ 2 < 8 * 265 + 1 :=
  absurd hp (by norm_num)
private theorem exists_266 (hp : Nat.Prime 266) : ∃ q : ℕ, q.Prime ∧ (266 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (266 + 2)) ^ 2 < 8 * 266 + 1 :=
  absurd hp (by norm_num)
private theorem exists_267 (hp : Nat.Prime 267) : ∃ q : ℕ, q.Prime ∧ (267 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (267 + 2)) ^ 2 < 8 * 267 + 1 :=
  absurd hp (by norm_num)
private theorem exists_268 (hp : Nat.Prime 268) : ∃ q : ℕ, q.Prime ∧ (268 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (268 + 2)) ^ 2 < 8 * 268 + 1 :=
  absurd hp (by norm_num)
private theorem exists_269 (hp : Nat.Prime 269) : ∃ q : ℕ, q.Prime ∧ (269 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (269 + 2)) ^ 2 < 8 * 269 + 1 :=
  ⟨113, by norm_num, by norm_num, by norm_num⟩
private theorem exists_270 (hp : Nat.Prime 270) : ∃ q : ℕ, q.Prime ∧ (270 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (270 + 2)) ^ 2 < 8 * 270 + 1 :=
  absurd hp (by norm_num)
private theorem exists_271 (hp : Nat.Prime 271) : ∃ q : ℕ, q.Prime ∧ (271 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (271 + 2)) ^ 2 < 8 * 271 + 1 :=
  ⟨127, by norm_num, by norm_num, by norm_num⟩
private theorem exists_272 (hp : Nat.Prime 272) : ∃ q : ℕ, q.Prime ∧ (272 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (272 + 2)) ^ 2 < 8 * 272 + 1 :=
  absurd hp (by norm_num)
private theorem exists_273 (hp : Nat.Prime 273) : ∃ q : ℕ, q.Prime ∧ (273 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (273 + 2)) ^ 2 < 8 * 273 + 1 :=
  absurd hp (by norm_num)
private theorem exists_274 (hp : Nat.Prime 274) : ∃ q : ℕ, q.Prime ∧ (274 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (274 + 2)) ^ 2 < 8 * 274 + 1 :=
  absurd hp (by norm_num)
private theorem exists_275 (hp : Nat.Prime 275) : ∃ q : ℕ, q.Prime ∧ (275 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (275 + 2)) ^ 2 < 8 * 275 + 1 :=
  absurd hp (by norm_num)
private theorem exists_276 (hp : Nat.Prime 276) : ∃ q : ℕ, q.Prime ∧ (276 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (276 + 2)) ^ 2 < 8 * 276 + 1 :=
  absurd hp (by norm_num)
private theorem exists_277 (hp : Nat.Prime 277) : ∃ q : ℕ, q.Prime ∧ (277 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (277 + 2)) ^ 2 < 8 * 277 + 1 :=
  ⟨127, by norm_num, by norm_num, by norm_num⟩
private theorem exists_278 (hp : Nat.Prime 278) : ∃ q : ℕ, q.Prime ∧ (278 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (278 + 2)) ^ 2 < 8 * 278 + 1 :=
  absurd hp (by norm_num)
private theorem exists_279 (hp : Nat.Prime 279) : ∃ q : ℕ, q.Prime ∧ (279 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (279 + 2)) ^ 2 < 8 * 279 + 1 :=
  absurd hp (by norm_num)
private theorem exists_280 (hp : Nat.Prime 280) : ∃ q : ℕ, q.Prime ∧ (280 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (280 + 2)) ^ 2 < 8 * 280 + 1 :=
  absurd hp (by norm_num)
private theorem exists_281 (hp : Nat.Prime 281) : ∃ q : ℕ, q.Prime ∧ (281 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (281 + 2)) ^ 2 < 8 * 281 + 1 :=
  ⟨127, by norm_num, by norm_num, by norm_num⟩
private theorem exists_282 (hp : Nat.Prime 282) : ∃ q : ℕ, q.Prime ∧ (282 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (282 + 2)) ^ 2 < 8 * 282 + 1 :=
  absurd hp (by norm_num)
private theorem exists_283 (hp : Nat.Prime 283) : ∃ q : ℕ, q.Prime ∧ (283 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (283 + 2)) ^ 2 < 8 * 283 + 1 :=
  ⟨127, by norm_num, by norm_num, by norm_num⟩
private theorem exists_284 (hp : Nat.Prime 284) : ∃ q : ℕ, q.Prime ∧ (284 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (284 + 2)) ^ 2 < 8 * 284 + 1 :=
  absurd hp (by norm_num)
private theorem exists_285 (hp : Nat.Prime 285) : ∃ q : ℕ, q.Prime ∧ (285 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (285 + 2)) ^ 2 < 8 * 285 + 1 :=
  absurd hp (by norm_num)
private theorem exists_286 (hp : Nat.Prime 286) : ∃ q : ℕ, q.Prime ∧ (286 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (286 + 2)) ^ 2 < 8 * 286 + 1 :=
  absurd hp (by norm_num)
private theorem exists_287 (hp : Nat.Prime 287) : ∃ q : ℕ, q.Prime ∧ (287 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (287 + 2)) ^ 2 < 8 * 287 + 1 :=
  absurd hp (by norm_num)
private theorem exists_288 (hp : Nat.Prime 288) : ∃ q : ℕ, q.Prime ∧ (288 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (288 + 2)) ^ 2 < 8 * 288 + 1 :=
  absurd hp (by norm_num)
private theorem exists_289 (hp : Nat.Prime 289) : ∃ q : ℕ, q.Prime ∧ (289 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (289 + 2)) ^ 2 < 8 * 289 + 1 :=
  absurd hp (by norm_num)
private theorem exists_290 (hp : Nat.Prime 290) : ∃ q : ℕ, q.Prime ∧ (290 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (290 + 2)) ^ 2 < 8 * 290 + 1 :=
  absurd hp (by norm_num)
private theorem exists_291 (hp : Nat.Prime 291) : ∃ q : ℕ, q.Prime ∧ (291 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (291 + 2)) ^ 2 < 8 * 291 + 1 :=
  absurd hp (by norm_num)
private theorem exists_292 (hp : Nat.Prime 292) : ∃ q : ℕ, q.Prime ∧ (292 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (292 + 2)) ^ 2 < 8 * 292 + 1 :=
  absurd hp (by norm_num)
private theorem exists_293 (hp : Nat.Prime 293) : ∃ q : ℕ, q.Prime ∧ (293 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (293 + 2)) ^ 2 < 8 * 293 + 1 :=
  ⟨127, by norm_num, by norm_num, by norm_num⟩
private theorem exists_294 (hp : Nat.Prime 294) : ∃ q : ℕ, q.Prime ∧ (294 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (294 + 2)) ^ 2 < 8 * 294 + 1 :=
  absurd hp (by norm_num)
private theorem exists_295 (hp : Nat.Prime 295) : ∃ q : ℕ, q.Prime ∧ (295 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (295 + 2)) ^ 2 < 8 * 295 + 1 :=
  absurd hp (by norm_num)
private theorem exists_296 (hp : Nat.Prime 296) : ∃ q : ℕ, q.Prime ∧ (296 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (296 + 2)) ^ 2 < 8 * 296 + 1 :=
  absurd hp (by norm_num)
private theorem exists_297 (hp : Nat.Prime 297) : ∃ q : ℕ, q.Prime ∧ (297 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (297 + 2)) ^ 2 < 8 * 297 + 1 :=
  absurd hp (by norm_num)
private theorem exists_298 (hp : Nat.Prime 298) : ∃ q : ℕ, q.Prime ∧ (298 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (298 + 2)) ^ 2 < 8 * 298 + 1 :=
  absurd hp (by norm_num)
private theorem exists_299 (hp : Nat.Prime 299) : ∃ q : ℕ, q.Prime ∧ (299 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (299 + 2)) ^ 2 < 8 * 299 + 1 :=
  absurd hp (by norm_num)
private theorem exists_300 (hp : Nat.Prime 300) : ∃ q : ℕ, q.Prime ∧ (300 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (300 + 2)) ^ 2 < 8 * 300 + 1 :=
  absurd hp (by norm_num)
private theorem exists_301 (hp : Nat.Prime 301) : ∃ q : ℕ, q.Prime ∧ (301 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (301 + 2)) ^ 2 < 8 * 301 + 1 :=
  absurd hp (by norm_num)
private theorem exists_302 (hp : Nat.Prime 302) : ∃ q : ℕ, q.Prime ∧ (302 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (302 + 2)) ^ 2 < 8 * 302 + 1 :=
  absurd hp (by norm_num)
private theorem exists_303 (hp : Nat.Prime 303) : ∃ q : ℕ, q.Prime ∧ (303 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (303 + 2)) ^ 2 < 8 * 303 + 1 :=
  absurd hp (by norm_num)
private theorem exists_304 (hp : Nat.Prime 304) : ∃ q : ℕ, q.Prime ∧ (304 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (304 + 2)) ^ 2 < 8 * 304 + 1 :=
  absurd hp (by norm_num)
private theorem exists_305 (hp : Nat.Prime 305) : ∃ q : ℕ, q.Prime ∧ (305 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (305 + 2)) ^ 2 < 8 * 305 + 1 :=
  absurd hp (by norm_num)
private theorem exists_306 (hp : Nat.Prime 306) : ∃ q : ℕ, q.Prime ∧ (306 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (306 + 2)) ^ 2 < 8 * 306 + 1 :=
  absurd hp (by norm_num)
private theorem exists_307 (hp : Nat.Prime 307) : ∃ q : ℕ, q.Prime ∧ (307 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (307 + 2)) ^ 2 < 8 * 307 + 1 :=
  ⟨131, by norm_num, by norm_num, by norm_num⟩
private theorem exists_308 (hp : Nat.Prime 308) : ∃ q : ℕ, q.Prime ∧ (308 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (308 + 2)) ^ 2 < 8 * 308 + 1 :=
  absurd hp (by norm_num)
private theorem exists_309 (hp : Nat.Prime 309) : ∃ q : ℕ, q.Prime ∧ (309 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (309 + 2)) ^ 2 < 8 * 309 + 1 :=
  absurd hp (by norm_num)
private theorem exists_310 (hp : Nat.Prime 310) : ∃ q : ℕ, q.Prime ∧ (310 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (310 + 2)) ^ 2 < 8 * 310 + 1 :=
  absurd hp (by norm_num)
private theorem exists_311 (hp : Nat.Prime 311) : ∃ q : ℕ, q.Prime ∧ (311 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (311 + 2)) ^ 2 < 8 * 311 + 1 :=
  ⟨137, by norm_num, by norm_num, by norm_num⟩
private theorem exists_312 (hp : Nat.Prime 312) : ∃ q : ℕ, q.Prime ∧ (312 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (312 + 2)) ^ 2 < 8 * 312 + 1 :=
  absurd hp (by norm_num)
private theorem exists_313 (hp : Nat.Prime 313) : ∃ q : ℕ, q.Prime ∧ (313 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (313 + 2)) ^ 2 < 8 * 313 + 1 :=
  ⟨137, by norm_num, by norm_num, by norm_num⟩
private theorem exists_314 (hp : Nat.Prime 314) : ∃ q : ℕ, q.Prime ∧ (314 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (314 + 2)) ^ 2 < 8 * 314 + 1 :=
  absurd hp (by norm_num)
private theorem exists_315 (hp : Nat.Prime 315) : ∃ q : ℕ, q.Prime ∧ (315 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (315 + 2)) ^ 2 < 8 * 315 + 1 :=
  absurd hp (by norm_num)
private theorem exists_316 (hp : Nat.Prime 316) : ∃ q : ℕ, q.Prime ∧ (316 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (316 + 2)) ^ 2 < 8 * 316 + 1 :=
  absurd hp (by norm_num)
private theorem exists_317 (hp : Nat.Prime 317) : ∃ q : ℕ, q.Prime ∧ (317 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (317 + 2)) ^ 2 < 8 * 317 + 1 :=
  ⟨137, by norm_num, by norm_num, by norm_num⟩
private theorem exists_318 (hp : Nat.Prime 318) : ∃ q : ℕ, q.Prime ∧ (318 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (318 + 2)) ^ 2 < 8 * 318 + 1 :=
  absurd hp (by norm_num)
private theorem exists_319 (hp : Nat.Prime 319) : ∃ q : ℕ, q.Prime ∧ (319 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (319 + 2)) ^ 2 < 8 * 319 + 1 :=
  absurd hp (by norm_num)
private theorem exists_320 (hp : Nat.Prime 320) : ∃ q : ℕ, q.Prime ∧ (320 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (320 + 2)) ^ 2 < 8 * 320 + 1 :=
  absurd hp (by norm_num)
private theorem exists_321 (hp : Nat.Prime 321) : ∃ q : ℕ, q.Prime ∧ (321 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (321 + 2)) ^ 2 < 8 * 321 + 1 :=
  absurd hp (by norm_num)
private theorem exists_322 (hp : Nat.Prime 322) : ∃ q : ℕ, q.Prime ∧ (322 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (322 + 2)) ^ 2 < 8 * 322 + 1 :=
  absurd hp (by norm_num)
private theorem exists_323 (hp : Nat.Prime 323) : ∃ q : ℕ, q.Prime ∧ (323 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (323 + 2)) ^ 2 < 8 * 323 + 1 :=
  absurd hp (by norm_num)
private theorem exists_324 (hp : Nat.Prime 324) : ∃ q : ℕ, q.Prime ∧ (324 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (324 + 2)) ^ 2 < 8 * 324 + 1 :=
  absurd hp (by norm_num)
private theorem exists_325 (hp : Nat.Prime 325) : ∃ q : ℕ, q.Prime ∧ (325 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (325 + 2)) ^ 2 < 8 * 325 + 1 :=
  absurd hp (by norm_num)
private theorem exists_326 (hp : Nat.Prime 326) : ∃ q : ℕ, q.Prime ∧ (326 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (326 + 2)) ^ 2 < 8 * 326 + 1 :=
  absurd hp (by norm_num)
private theorem exists_327 (hp : Nat.Prime 327) : ∃ q : ℕ, q.Prime ∧ (327 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (327 + 2)) ^ 2 < 8 * 327 + 1 :=
  absurd hp (by norm_num)
private theorem exists_328 (hp : Nat.Prime 328) : ∃ q : ℕ, q.Prime ∧ (328 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (328 + 2)) ^ 2 < 8 * 328 + 1 :=
  absurd hp (by norm_num)
private theorem exists_329 (hp : Nat.Prime 329) : ∃ q : ℕ, q.Prime ∧ (329 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (329 + 2)) ^ 2 < 8 * 329 + 1 :=
  absurd hp (by norm_num)
private theorem exists_330 (hp : Nat.Prime 330) : ∃ q : ℕ, q.Prime ∧ (330 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (330 + 2)) ^ 2 < 8 * 330 + 1 :=
  absurd hp (by norm_num)
private theorem exists_331 (hp : Nat.Prime 331) : ∃ q : ℕ, q.Prime ∧ (331 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (331 + 2)) ^ 2 < 8 * 331 + 1 :=
  ⟨149, by norm_num, by norm_num, by norm_num⟩
private theorem exists_332 (hp : Nat.Prime 332) : ∃ q : ℕ, q.Prime ∧ (332 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (332 + 2)) ^ 2 < 8 * 332 + 1 :=
  absurd hp (by norm_num)
private theorem exists_333 (hp : Nat.Prime 333) : ∃ q : ℕ, q.Prime ∧ (333 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (333 + 2)) ^ 2 < 8 * 333 + 1 :=
  absurd hp (by norm_num)
private theorem exists_334 (hp : Nat.Prime 334) : ∃ q : ℕ, q.Prime ∧ (334 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (334 + 2)) ^ 2 < 8 * 334 + 1 :=
  absurd hp (by norm_num)
private theorem exists_335 (hp : Nat.Prime 335) : ∃ q : ℕ, q.Prime ∧ (335 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (335 + 2)) ^ 2 < 8 * 335 + 1 :=
  absurd hp (by norm_num)
private theorem exists_336 (hp : Nat.Prime 336) : ∃ q : ℕ, q.Prime ∧ (336 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (336 + 2)) ^ 2 < 8 * 336 + 1 :=
  absurd hp (by norm_num)
private theorem exists_337 (hp : Nat.Prime 337) : ∃ q : ℕ, q.Prime ∧ (337 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (337 + 2)) ^ 2 < 8 * 337 + 1 :=
  ⟨149, by norm_num, by norm_num, by norm_num⟩
private theorem exists_338 (hp : Nat.Prime 338) : ∃ q : ℕ, q.Prime ∧ (338 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (338 + 2)) ^ 2 < 8 * 338 + 1 :=
  absurd hp (by norm_num)
private theorem exists_339 (hp : Nat.Prime 339) : ∃ q : ℕ, q.Prime ∧ (339 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (339 + 2)) ^ 2 < 8 * 339 + 1 :=
  absurd hp (by norm_num)
private theorem exists_340 (hp : Nat.Prime 340) : ∃ q : ℕ, q.Prime ∧ (340 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (340 + 2)) ^ 2 < 8 * 340 + 1 :=
  absurd hp (by norm_num)
private theorem exists_341 (hp : Nat.Prime 341) : ∃ q : ℕ, q.Prime ∧ (341 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (341 + 2)) ^ 2 < 8 * 341 + 1 :=
  absurd hp (by norm_num)
private theorem exists_342 (hp : Nat.Prime 342) : ∃ q : ℕ, q.Prime ∧ (342 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (342 + 2)) ^ 2 < 8 * 342 + 1 :=
  absurd hp (by norm_num)
private theorem exists_343 (hp : Nat.Prime 343) : ∃ q : ℕ, q.Prime ∧ (343 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (343 + 2)) ^ 2 < 8 * 343 + 1 :=
  absurd hp (by norm_num)
private theorem exists_344 (hp : Nat.Prime 344) : ∃ q : ℕ, q.Prime ∧ (344 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (344 + 2)) ^ 2 < 8 * 344 + 1 :=
  absurd hp (by norm_num)
private theorem exists_345 (hp : Nat.Prime 345) : ∃ q : ℕ, q.Prime ∧ (345 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (345 + 2)) ^ 2 < 8 * 345 + 1 :=
  absurd hp (by norm_num)
private theorem exists_346 (hp : Nat.Prime 346) : ∃ q : ℕ, q.Prime ∧ (346 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (346 + 2)) ^ 2 < 8 * 346 + 1 :=
  absurd hp (by norm_num)
private theorem exists_347 (hp : Nat.Prime 347) : ∃ q : ℕ, q.Prime ∧ (347 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (347 + 2)) ^ 2 < 8 * 347 + 1 :=
  ⟨149, by norm_num, by norm_num, by norm_num⟩
private theorem exists_348 (hp : Nat.Prime 348) : ∃ q : ℕ, q.Prime ∧ (348 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (348 + 2)) ^ 2 < 8 * 348 + 1 :=
  absurd hp (by norm_num)
private theorem exists_349 (hp : Nat.Prime 349) : ∃ q : ℕ, q.Prime ∧ (349 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (349 + 2)) ^ 2 < 8 * 349 + 1 :=
  ⟨151, by norm_num, by norm_num, by norm_num⟩
private theorem exists_350 (hp : Nat.Prime 350) : ∃ q : ℕ, q.Prime ∧ (350 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (350 + 2)) ^ 2 < 8 * 350 + 1 :=
  absurd hp (by norm_num)
private theorem exists_351 (hp : Nat.Prime 351) : ∃ q : ℕ, q.Prime ∧ (351 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (351 + 2)) ^ 2 < 8 * 351 + 1 :=
  absurd hp (by norm_num)
private theorem exists_352 (hp : Nat.Prime 352) : ∃ q : ℕ, q.Prime ∧ (352 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (352 + 2)) ^ 2 < 8 * 352 + 1 :=
  absurd hp (by norm_num)
private theorem exists_353 (hp : Nat.Prime 353) : ∃ q : ℕ, q.Prime ∧ (353 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (353 + 2)) ^ 2 < 8 * 353 + 1 :=
  ⟨151, by norm_num, by norm_num, by norm_num⟩
private theorem exists_354 (hp : Nat.Prime 354) : ∃ q : ℕ, q.Prime ∧ (354 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (354 + 2)) ^ 2 < 8 * 354 + 1 :=
  absurd hp (by norm_num)
private theorem exists_355 (hp : Nat.Prime 355) : ∃ q : ℕ, q.Prime ∧ (355 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (355 + 2)) ^ 2 < 8 * 355 + 1 :=
  absurd hp (by norm_num)
private theorem exists_356 (hp : Nat.Prime 356) : ∃ q : ℕ, q.Prime ∧ (356 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (356 + 2)) ^ 2 < 8 * 356 + 1 :=
  absurd hp (by norm_num)
private theorem exists_357 (hp : Nat.Prime 357) : ∃ q : ℕ, q.Prime ∧ (357 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (357 + 2)) ^ 2 < 8 * 357 + 1 :=
  absurd hp (by norm_num)
private theorem exists_358 (hp : Nat.Prime 358) : ∃ q : ℕ, q.Prime ∧ (358 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (358 + 2)) ^ 2 < 8 * 358 + 1 :=
  absurd hp (by norm_num)
private theorem exists_359 (hp : Nat.Prime 359) : ∃ q : ℕ, q.Prime ∧ (359 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (359 + 2)) ^ 2 < 8 * 359 + 1 :=
  ⟨157, by norm_num, by norm_num, by norm_num⟩
private theorem exists_360 (hp : Nat.Prime 360) : ∃ q : ℕ, q.Prime ∧ (360 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (360 + 2)) ^ 2 < 8 * 360 + 1 :=
  absurd hp (by norm_num)
private theorem exists_361 (hp : Nat.Prime 361) : ∃ q : ℕ, q.Prime ∧ (361 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (361 + 2)) ^ 2 < 8 * 361 + 1 :=
  absurd hp (by norm_num)
private theorem exists_362 (hp : Nat.Prime 362) : ∃ q : ℕ, q.Prime ∧ (362 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (362 + 2)) ^ 2 < 8 * 362 + 1 :=
  absurd hp (by norm_num)
private theorem exists_363 (hp : Nat.Prime 363) : ∃ q : ℕ, q.Prime ∧ (363 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (363 + 2)) ^ 2 < 8 * 363 + 1 :=
  absurd hp (by norm_num)
private theorem exists_364 (hp : Nat.Prime 364) : ∃ q : ℕ, q.Prime ∧ (364 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (364 + 2)) ^ 2 < 8 * 364 + 1 :=
  absurd hp (by norm_num)
private theorem exists_365 (hp : Nat.Prime 365) : ∃ q : ℕ, q.Prime ∧ (365 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (365 + 2)) ^ 2 < 8 * 365 + 1 :=
  absurd hp (by norm_num)
private theorem exists_366 (hp : Nat.Prime 366) : ∃ q : ℕ, q.Prime ∧ (366 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (366 + 2)) ^ 2 < 8 * 366 + 1 :=
  absurd hp (by norm_num)
private theorem exists_367 (hp : Nat.Prime 367) : ∃ q : ℕ, q.Prime ∧ (367 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (367 + 2)) ^ 2 < 8 * 367 + 1 :=
  ⟨163, by norm_num, by norm_num, by norm_num⟩
private theorem exists_368 (hp : Nat.Prime 368) : ∃ q : ℕ, q.Prime ∧ (368 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (368 + 2)) ^ 2 < 8 * 368 + 1 :=
  absurd hp (by norm_num)
private theorem exists_369 (hp : Nat.Prime 369) : ∃ q : ℕ, q.Prime ∧ (369 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (369 + 2)) ^ 2 < 8 * 369 + 1 :=
  absurd hp (by norm_num)
private theorem exists_370 (hp : Nat.Prime 370) : ∃ q : ℕ, q.Prime ∧ (370 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (370 + 2)) ^ 2 < 8 * 370 + 1 :=
  absurd hp (by norm_num)
private theorem exists_371 (hp : Nat.Prime 371) : ∃ q : ℕ, q.Prime ∧ (371 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (371 + 2)) ^ 2 < 8 * 371 + 1 :=
  absurd hp (by norm_num)
private theorem exists_372 (hp : Nat.Prime 372) : ∃ q : ℕ, q.Prime ∧ (372 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (372 + 2)) ^ 2 < 8 * 372 + 1 :=
  absurd hp (by norm_num)
private theorem exists_373 (hp : Nat.Prime 373) : ∃ q : ℕ, q.Prime ∧ (373 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (373 + 2)) ^ 2 < 8 * 373 + 1 :=
  ⟨163, by norm_num, by norm_num, by norm_num⟩
private theorem exists_374 (hp : Nat.Prime 374) : ∃ q : ℕ, q.Prime ∧ (374 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (374 + 2)) ^ 2 < 8 * 374 + 1 :=
  absurd hp (by norm_num)
private theorem exists_375 (hp : Nat.Prime 375) : ∃ q : ℕ, q.Prime ∧ (375 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (375 + 2)) ^ 2 < 8 * 375 + 1 :=
  absurd hp (by norm_num)
private theorem exists_376 (hp : Nat.Prime 376) : ∃ q : ℕ, q.Prime ∧ (376 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (376 + 2)) ^ 2 < 8 * 376 + 1 :=
  absurd hp (by norm_num)
private theorem exists_377 (hp : Nat.Prime 377) : ∃ q : ℕ, q.Prime ∧ (377 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (377 + 2)) ^ 2 < 8 * 377 + 1 :=
  absurd hp (by norm_num)
private theorem exists_378 (hp : Nat.Prime 378) : ∃ q : ℕ, q.Prime ∧ (378 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (378 + 2)) ^ 2 < 8 * 378 + 1 :=
  absurd hp (by norm_num)
private theorem exists_379 (hp : Nat.Prime 379) : ∃ q : ℕ, q.Prime ∧ (379 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (379 + 2)) ^ 2 < 8 * 379 + 1 :=
  ⟨163, by norm_num, by norm_num, by norm_num⟩
private theorem exists_380 (hp : Nat.Prime 380) : ∃ q : ℕ, q.Prime ∧ (380 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (380 + 2)) ^ 2 < 8 * 380 + 1 :=
  absurd hp (by norm_num)
private theorem exists_381 (hp : Nat.Prime 381) : ∃ q : ℕ, q.Prime ∧ (381 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (381 + 2)) ^ 2 < 8 * 381 + 1 :=
  absurd hp (by norm_num)
private theorem exists_382 (hp : Nat.Prime 382) : ∃ q : ℕ, q.Prime ∧ (382 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (382 + 2)) ^ 2 < 8 * 382 + 1 :=
  absurd hp (by norm_num)
private theorem exists_383 (hp : Nat.Prime 383) : ∃ q : ℕ, q.Prime ∧ (383 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (383 + 2)) ^ 2 < 8 * 383 + 1 :=
  ⟨167, by norm_num, by norm_num, by norm_num⟩
private theorem exists_384 (hp : Nat.Prime 384) : ∃ q : ℕ, q.Prime ∧ (384 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (384 + 2)) ^ 2 < 8 * 384 + 1 :=
  absurd hp (by norm_num)
private theorem exists_385 (hp : Nat.Prime 385) : ∃ q : ℕ, q.Prime ∧ (385 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (385 + 2)) ^ 2 < 8 * 385 + 1 :=
  absurd hp (by norm_num)
private theorem exists_386 (hp : Nat.Prime 386) : ∃ q : ℕ, q.Prime ∧ (386 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (386 + 2)) ^ 2 < 8 * 386 + 1 :=
  absurd hp (by norm_num)
private theorem exists_387 (hp : Nat.Prime 387) : ∃ q : ℕ, q.Prime ∧ (387 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (387 + 2)) ^ 2 < 8 * 387 + 1 :=
  absurd hp (by norm_num)
private theorem exists_388 (hp : Nat.Prime 388) : ∃ q : ℕ, q.Prime ∧ (388 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (388 + 2)) ^ 2 < 8 * 388 + 1 :=
  absurd hp (by norm_num)
private theorem exists_389 (hp : Nat.Prime 389) : ∃ q : ℕ, q.Prime ∧ (389 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (389 + 2)) ^ 2 < 8 * 389 + 1 :=
  ⟨173, by norm_num, by norm_num, by norm_num⟩
private theorem exists_390 (hp : Nat.Prime 390) : ∃ q : ℕ, q.Prime ∧ (390 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (390 + 2)) ^ 2 < 8 * 390 + 1 :=
  absurd hp (by norm_num)
private theorem exists_391 (hp : Nat.Prime 391) : ∃ q : ℕ, q.Prime ∧ (391 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (391 + 2)) ^ 2 < 8 * 391 + 1 :=
  absurd hp (by norm_num)
private theorem exists_392 (hp : Nat.Prime 392) : ∃ q : ℕ, q.Prime ∧ (392 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (392 + 2)) ^ 2 < 8 * 392 + 1 :=
  absurd hp (by norm_num)
private theorem exists_393 (hp : Nat.Prime 393) : ∃ q : ℕ, q.Prime ∧ (393 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (393 + 2)) ^ 2 < 8 * 393 + 1 :=
  absurd hp (by norm_num)
private theorem exists_394 (hp : Nat.Prime 394) : ∃ q : ℕ, q.Prime ∧ (394 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (394 + 2)) ^ 2 < 8 * 394 + 1 :=
  absurd hp (by norm_num)
private theorem exists_395 (hp : Nat.Prime 395) : ∃ q : ℕ, q.Prime ∧ (395 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (395 + 2)) ^ 2 < 8 * 395 + 1 :=
  absurd hp (by norm_num)
private theorem exists_396 (hp : Nat.Prime 396) : ∃ q : ℕ, q.Prime ∧ (396 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (396 + 2)) ^ 2 < 8 * 396 + 1 :=
  absurd hp (by norm_num)
private theorem exists_397 (hp : Nat.Prime 397) : ∃ q : ℕ, q.Prime ∧ (397 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (397 + 2)) ^ 2 < 8 * 397 + 1 :=
  ⟨173, by norm_num, by norm_num, by norm_num⟩
private theorem exists_398 (hp : Nat.Prime 398) : ∃ q : ℕ, q.Prime ∧ (398 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (398 + 2)) ^ 2 < 8 * 398 + 1 :=
  absurd hp (by norm_num)
private theorem exists_399 (hp : Nat.Prime 399) : ∃ q : ℕ, q.Prime ∧ (399 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (399 + 2)) ^ 2 < 8 * 399 + 1 :=
  absurd hp (by norm_num)
private theorem exists_400 (hp : Nat.Prime 400) : ∃ q : ℕ, q.Prime ∧ (400 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (400 + 2)) ^ 2 < 8 * 400 + 1 :=
  absurd hp (by norm_num)
private theorem exists_401 (hp : Nat.Prime 401) : ∃ q : ℕ, q.Prime ∧ (401 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (401 + 2)) ^ 2 < 8 * 401 + 1 :=
  ⟨179, by norm_num, by norm_num, by norm_num⟩
private theorem exists_402 (hp : Nat.Prime 402) : ∃ q : ℕ, q.Prime ∧ (402 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (402 + 2)) ^ 2 < 8 * 402 + 1 :=
  absurd hp (by norm_num)
private theorem exists_403 (hp : Nat.Prime 403) : ∃ q : ℕ, q.Prime ∧ (403 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (403 + 2)) ^ 2 < 8 * 403 + 1 :=
  absurd hp (by norm_num)
private theorem exists_404 (hp : Nat.Prime 404) : ∃ q : ℕ, q.Prime ∧ (404 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (404 + 2)) ^ 2 < 8 * 404 + 1 :=
  absurd hp (by norm_num)
private theorem exists_405 (hp : Nat.Prime 405) : ∃ q : ℕ, q.Prime ∧ (405 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (405 + 2)) ^ 2 < 8 * 405 + 1 :=
  absurd hp (by norm_num)
private theorem exists_406 (hp : Nat.Prime 406) : ∃ q : ℕ, q.Prime ∧ (406 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (406 + 2)) ^ 2 < 8 * 406 + 1 :=
  absurd hp (by norm_num)
private theorem exists_407 (hp : Nat.Prime 407) : ∃ q : ℕ, q.Prime ∧ (407 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (407 + 2)) ^ 2 < 8 * 407 + 1 :=
  absurd hp (by norm_num)
private theorem exists_408 (hp : Nat.Prime 408) : ∃ q : ℕ, q.Prime ∧ (408 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (408 + 2)) ^ 2 < 8 * 408 + 1 :=
  absurd hp (by norm_num)
private theorem exists_409 (hp : Nat.Prime 409) : ∃ q : ℕ, q.Prime ∧ (409 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (409 + 2)) ^ 2 < 8 * 409 + 1 :=
  ⟨179, by norm_num, by norm_num, by norm_num⟩
private theorem exists_410 (hp : Nat.Prime 410) : ∃ q : ℕ, q.Prime ∧ (410 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (410 + 2)) ^ 2 < 8 * 410 + 1 :=
  absurd hp (by norm_num)
private theorem exists_411 (hp : Nat.Prime 411) : ∃ q : ℕ, q.Prime ∧ (411 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (411 + 2)) ^ 2 < 8 * 411 + 1 :=
  absurd hp (by norm_num)
private theorem exists_412 (hp : Nat.Prime 412) : ∃ q : ℕ, q.Prime ∧ (412 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (412 + 2)) ^ 2 < 8 * 412 + 1 :=
  absurd hp (by norm_num)
private theorem exists_413 (hp : Nat.Prime 413) : ∃ q : ℕ, q.Prime ∧ (413 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (413 + 2)) ^ 2 < 8 * 413 + 1 :=
  absurd hp (by norm_num)
private theorem exists_414 (hp : Nat.Prime 414) : ∃ q : ℕ, q.Prime ∧ (414 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (414 + 2)) ^ 2 < 8 * 414 + 1 :=
  absurd hp (by norm_num)
private theorem exists_415 (hp : Nat.Prime 415) : ∃ q : ℕ, q.Prime ∧ (415 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (415 + 2)) ^ 2 < 8 * 415 + 1 :=
  absurd hp (by norm_num)
private theorem exists_416 (hp : Nat.Prime 416) : ∃ q : ℕ, q.Prime ∧ (416 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (416 + 2)) ^ 2 < 8 * 416 + 1 :=
  absurd hp (by norm_num)
private theorem exists_417 (hp : Nat.Prime 417) : ∃ q : ℕ, q.Prime ∧ (417 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (417 + 2)) ^ 2 < 8 * 417 + 1 :=
  absurd hp (by norm_num)
private theorem exists_418 (hp : Nat.Prime 418) : ∃ q : ℕ, q.Prime ∧ (418 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (418 + 2)) ^ 2 < 8 * 418 + 1 :=
  absurd hp (by norm_num)
private theorem exists_419 (hp : Nat.Prime 419) : ∃ q : ℕ, q.Prime ∧ (419 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (419 + 2)) ^ 2 < 8 * 419 + 1 :=
  ⟨191, by norm_num, by norm_num, by norm_num⟩
private theorem exists_420 (hp : Nat.Prime 420) : ∃ q : ℕ, q.Prime ∧ (420 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (420 + 2)) ^ 2 < 8 * 420 + 1 :=
  absurd hp (by norm_num)
private theorem exists_421 (hp : Nat.Prime 421) : ∃ q : ℕ, q.Prime ∧ (421 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (421 + 2)) ^ 2 < 8 * 421 + 1 :=
  ⟨191, by norm_num, by norm_num, by norm_num⟩
private theorem exists_422 (hp : Nat.Prime 422) : ∃ q : ℕ, q.Prime ∧ (422 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (422 + 2)) ^ 2 < 8 * 422 + 1 :=
  absurd hp (by norm_num)
private theorem exists_423 (hp : Nat.Prime 423) : ∃ q : ℕ, q.Prime ∧ (423 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (423 + 2)) ^ 2 < 8 * 423 + 1 :=
  absurd hp (by norm_num)
private theorem exists_424 (hp : Nat.Prime 424) : ∃ q : ℕ, q.Prime ∧ (424 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (424 + 2)) ^ 2 < 8 * 424 + 1 :=
  absurd hp (by norm_num)
private theorem exists_425 (hp : Nat.Prime 425) : ∃ q : ℕ, q.Prime ∧ (425 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (425 + 2)) ^ 2 < 8 * 425 + 1 :=
  absurd hp (by norm_num)
private theorem exists_426 (hp : Nat.Prime 426) : ∃ q : ℕ, q.Prime ∧ (426 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (426 + 2)) ^ 2 < 8 * 426 + 1 :=
  absurd hp (by norm_num)
private theorem exists_427 (hp : Nat.Prime 427) : ∃ q : ℕ, q.Prime ∧ (427 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (427 + 2)) ^ 2 < 8 * 427 + 1 :=
  absurd hp (by norm_num)
private theorem exists_428 (hp : Nat.Prime 428) : ∃ q : ℕ, q.Prime ∧ (428 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (428 + 2)) ^ 2 < 8 * 428 + 1 :=
  absurd hp (by norm_num)
private theorem exists_429 (hp : Nat.Prime 429) : ∃ q : ℕ, q.Prime ∧ (429 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (429 + 2)) ^ 2 < 8 * 429 + 1 :=
  absurd hp (by norm_num)
private theorem exists_430 (hp : Nat.Prime 430) : ∃ q : ℕ, q.Prime ∧ (430 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (430 + 2)) ^ 2 < 8 * 430 + 1 :=
  absurd hp (by norm_num)
private theorem exists_431 (hp : Nat.Prime 431) : ∃ q : ℕ, q.Prime ∧ (431 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (431 + 2)) ^ 2 < 8 * 431 + 1 :=
  ⟨191, by norm_num, by norm_num, by norm_num⟩
private theorem exists_432 (hp : Nat.Prime 432) : ∃ q : ℕ, q.Prime ∧ (432 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (432 + 2)) ^ 2 < 8 * 432 + 1 :=
  absurd hp (by norm_num)
private theorem exists_433 (hp : Nat.Prime 433) : ∃ q : ℕ, q.Prime ∧ (433 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (433 + 2)) ^ 2 < 8 * 433 + 1 :=
  ⟨191, by norm_num, by norm_num, by norm_num⟩
private theorem exists_434 (hp : Nat.Prime 434) : ∃ q : ℕ, q.Prime ∧ (434 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (434 + 2)) ^ 2 < 8 * 434 + 1 :=
  absurd hp (by norm_num)
private theorem exists_435 (hp : Nat.Prime 435) : ∃ q : ℕ, q.Prime ∧ (435 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (435 + 2)) ^ 2 < 8 * 435 + 1 :=
  absurd hp (by norm_num)
private theorem exists_436 (hp : Nat.Prime 436) : ∃ q : ℕ, q.Prime ∧ (436 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (436 + 2)) ^ 2 < 8 * 436 + 1 :=
  absurd hp (by norm_num)
private theorem exists_437 (hp : Nat.Prime 437) : ∃ q : ℕ, q.Prime ∧ (437 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (437 + 2)) ^ 2 < 8 * 437 + 1 :=
  absurd hp (by norm_num)
private theorem exists_438 (hp : Nat.Prime 438) : ∃ q : ℕ, q.Prime ∧ (438 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (438 + 2)) ^ 2 < 8 * 438 + 1 :=
  absurd hp (by norm_num)
private theorem exists_439 (hp : Nat.Prime 439) : ∃ q : ℕ, q.Prime ∧ (439 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (439 + 2)) ^ 2 < 8 * 439 + 1 :=
  ⟨191, by norm_num, by norm_num, by norm_num⟩
private theorem exists_440 (hp : Nat.Prime 440) : ∃ q : ℕ, q.Prime ∧ (440 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (440 + 2)) ^ 2 < 8 * 440 + 1 :=
  absurd hp (by norm_num)
private theorem exists_441 (hp : Nat.Prime 441) : ∃ q : ℕ, q.Prime ∧ (441 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (441 + 2)) ^ 2 < 8 * 441 + 1 :=
  absurd hp (by norm_num)
private theorem exists_442 (hp : Nat.Prime 442) : ∃ q : ℕ, q.Prime ∧ (442 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (442 + 2)) ^ 2 < 8 * 442 + 1 :=
  absurd hp (by norm_num)
private theorem exists_443 (hp : Nat.Prime 443) : ∃ q : ℕ, q.Prime ∧ (443 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (443 + 2)) ^ 2 < 8 * 443 + 1 :=
  ⟨193, by norm_num, by norm_num, by norm_num⟩
private theorem exists_444 (hp : Nat.Prime 444) : ∃ q : ℕ, q.Prime ∧ (444 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (444 + 2)) ^ 2 < 8 * 444 + 1 :=
  absurd hp (by norm_num)
private theorem exists_445 (hp : Nat.Prime 445) : ∃ q : ℕ, q.Prime ∧ (445 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (445 + 2)) ^ 2 < 8 * 445 + 1 :=
  absurd hp (by norm_num)
private theorem exists_446 (hp : Nat.Prime 446) : ∃ q : ℕ, q.Prime ∧ (446 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (446 + 2)) ^ 2 < 8 * 446 + 1 :=
  absurd hp (by norm_num)
private theorem exists_447 (hp : Nat.Prime 447) : ∃ q : ℕ, q.Prime ∧ (447 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (447 + 2)) ^ 2 < 8 * 447 + 1 :=
  absurd hp (by norm_num)
private theorem exists_448 (hp : Nat.Prime 448) : ∃ q : ℕ, q.Prime ∧ (448 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (448 + 2)) ^ 2 < 8 * 448 + 1 :=
  absurd hp (by norm_num)
private theorem exists_449 (hp : Nat.Prime 449) : ∃ q : ℕ, q.Prime ∧ (449 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (449 + 2)) ^ 2 < 8 * 449 + 1 :=
  ⟨197, by norm_num, by norm_num, by norm_num⟩
private theorem exists_450 (hp : Nat.Prime 450) : ∃ q : ℕ, q.Prime ∧ (450 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (450 + 2)) ^ 2 < 8 * 450 + 1 :=
  absurd hp (by norm_num)
private theorem exists_451 (hp : Nat.Prime 451) : ∃ q : ℕ, q.Prime ∧ (451 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (451 + 2)) ^ 2 < 8 * 451 + 1 :=
  absurd hp (by norm_num)
private theorem exists_452 (hp : Nat.Prime 452) : ∃ q : ℕ, q.Prime ∧ (452 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (452 + 2)) ^ 2 < 8 * 452 + 1 :=
  absurd hp (by norm_num)
private theorem exists_453 (hp : Nat.Prime 453) : ∃ q : ℕ, q.Prime ∧ (453 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (453 + 2)) ^ 2 < 8 * 453 + 1 :=
  absurd hp (by norm_num)
private theorem exists_454 (hp : Nat.Prime 454) : ∃ q : ℕ, q.Prime ∧ (454 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (454 + 2)) ^ 2 < 8 * 454 + 1 :=
  absurd hp (by norm_num)
private theorem exists_455 (hp : Nat.Prime 455) : ∃ q : ℕ, q.Prime ∧ (455 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (455 + 2)) ^ 2 < 8 * 455 + 1 :=
  absurd hp (by norm_num)
private theorem exists_456 (hp : Nat.Prime 456) : ∃ q : ℕ, q.Prime ∧ (456 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (456 + 2)) ^ 2 < 8 * 456 + 1 :=
  absurd hp (by norm_num)
private theorem exists_457 (hp : Nat.Prime 457) : ∃ q : ℕ, q.Prime ∧ (457 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (457 + 2)) ^ 2 < 8 * 457 + 1 :=
  ⟨211, by norm_num, by norm_num, by norm_num⟩
private theorem exists_458 (hp : Nat.Prime 458) : ∃ q : ℕ, q.Prime ∧ (458 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (458 + 2)) ^ 2 < 8 * 458 + 1 :=
  absurd hp (by norm_num)
private theorem exists_459 (hp : Nat.Prime 459) : ∃ q : ℕ, q.Prime ∧ (459 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (459 + 2)) ^ 2 < 8 * 459 + 1 :=
  absurd hp (by norm_num)
private theorem exists_460 (hp : Nat.Prime 460) : ∃ q : ℕ, q.Prime ∧ (460 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (460 + 2)) ^ 2 < 8 * 460 + 1 :=
  absurd hp (by norm_num)
private theorem exists_461 (hp : Nat.Prime 461) : ∃ q : ℕ, q.Prime ∧ (461 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (461 + 2)) ^ 2 < 8 * 461 + 1 :=
  ⟨211, by norm_num, by norm_num, by norm_num⟩
private theorem exists_462 (hp : Nat.Prime 462) : ∃ q : ℕ, q.Prime ∧ (462 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (462 + 2)) ^ 2 < 8 * 462 + 1 :=
  absurd hp (by norm_num)
private theorem exists_463 (hp : Nat.Prime 463) : ∃ q : ℕ, q.Prime ∧ (463 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (463 + 2)) ^ 2 < 8 * 463 + 1 :=
  ⟨211, by norm_num, by norm_num, by norm_num⟩
private theorem exists_464 (hp : Nat.Prime 464) : ∃ q : ℕ, q.Prime ∧ (464 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (464 + 2)) ^ 2 < 8 * 464 + 1 :=
  absurd hp (by norm_num)
private theorem exists_465 (hp : Nat.Prime 465) : ∃ q : ℕ, q.Prime ∧ (465 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (465 + 2)) ^ 2 < 8 * 465 + 1 :=
  absurd hp (by norm_num)
private theorem exists_466 (hp : Nat.Prime 466) : ∃ q : ℕ, q.Prime ∧ (466 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (466 + 2)) ^ 2 < 8 * 466 + 1 :=
  absurd hp (by norm_num)
private theorem exists_467 (hp : Nat.Prime 467) : ∃ q : ℕ, q.Prime ∧ (467 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (467 + 2)) ^ 2 < 8 * 467 + 1 :=
  ⟨211, by norm_num, by norm_num, by norm_num⟩
private theorem exists_468 (hp : Nat.Prime 468) : ∃ q : ℕ, q.Prime ∧ (468 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (468 + 2)) ^ 2 < 8 * 468 + 1 :=
  absurd hp (by norm_num)
private theorem exists_469 (hp : Nat.Prime 469) : ∃ q : ℕ, q.Prime ∧ (469 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (469 + 2)) ^ 2 < 8 * 469 + 1 :=
  absurd hp (by norm_num)
private theorem exists_470 (hp : Nat.Prime 470) : ∃ q : ℕ, q.Prime ∧ (470 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (470 + 2)) ^ 2 < 8 * 470 + 1 :=
  absurd hp (by norm_num)
private theorem exists_471 (hp : Nat.Prime 471) : ∃ q : ℕ, q.Prime ∧ (471 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (471 + 2)) ^ 2 < 8 * 471 + 1 :=
  absurd hp (by norm_num)
private theorem exists_472 (hp : Nat.Prime 472) : ∃ q : ℕ, q.Prime ∧ (472 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (472 + 2)) ^ 2 < 8 * 472 + 1 :=
  absurd hp (by norm_num)
private theorem exists_473 (hp : Nat.Prime 473) : ∃ q : ℕ, q.Prime ∧ (473 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (473 + 2)) ^ 2 < 8 * 473 + 1 :=
  absurd hp (by norm_num)
private theorem exists_474 (hp : Nat.Prime 474) : ∃ q : ℕ, q.Prime ∧ (474 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (474 + 2)) ^ 2 < 8 * 474 + 1 :=
  absurd hp (by norm_num)
private theorem exists_475 (hp : Nat.Prime 475) : ∃ q : ℕ, q.Prime ∧ (475 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (475 + 2)) ^ 2 < 8 * 475 + 1 :=
  absurd hp (by norm_num)
private theorem exists_476 (hp : Nat.Prime 476) : ∃ q : ℕ, q.Prime ∧ (476 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (476 + 2)) ^ 2 < 8 * 476 + 1 :=
  absurd hp (by norm_num)
private theorem exists_477 (hp : Nat.Prime 477) : ∃ q : ℕ, q.Prime ∧ (477 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (477 + 2)) ^ 2 < 8 * 477 + 1 :=
  absurd hp (by norm_num)
private theorem exists_478 (hp : Nat.Prime 478) : ∃ q : ℕ, q.Prime ∧ (478 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (478 + 2)) ^ 2 < 8 * 478 + 1 :=
  absurd hp (by norm_num)
private theorem exists_479 (hp : Nat.Prime 479) : ∃ q : ℕ, q.Prime ∧ (479 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (479 + 2)) ^ 2 < 8 * 479 + 1 :=
  ⟨211, by norm_num, by norm_num, by norm_num⟩
private theorem exists_480 (hp : Nat.Prime 480) : ∃ q : ℕ, q.Prime ∧ (480 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (480 + 2)) ^ 2 < 8 * 480 + 1 :=
  absurd hp (by norm_num)
private theorem exists_481 (hp : Nat.Prime 481) : ∃ q : ℕ, q.Prime ∧ (481 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (481 + 2)) ^ 2 < 8 * 481 + 1 :=
  absurd hp (by norm_num)
private theorem exists_482 (hp : Nat.Prime 482) : ∃ q : ℕ, q.Prime ∧ (482 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (482 + 2)) ^ 2 < 8 * 482 + 1 :=
  absurd hp (by norm_num)
private theorem exists_483 (hp : Nat.Prime 483) : ∃ q : ℕ, q.Prime ∧ (483 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (483 + 2)) ^ 2 < 8 * 483 + 1 :=
  absurd hp (by norm_num)
private theorem exists_484 (hp : Nat.Prime 484) : ∃ q : ℕ, q.Prime ∧ (484 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (484 + 2)) ^ 2 < 8 * 484 + 1 :=
  absurd hp (by norm_num)
private theorem exists_485 (hp : Nat.Prime 485) : ∃ q : ℕ, q.Prime ∧ (485 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (485 + 2)) ^ 2 < 8 * 485 + 1 :=
  absurd hp (by norm_num)
private theorem exists_486 (hp : Nat.Prime 486) : ∃ q : ℕ, q.Prime ∧ (486 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (486 + 2)) ^ 2 < 8 * 486 + 1 :=
  absurd hp (by norm_num)
private theorem exists_487 (hp : Nat.Prime 487) : ∃ q : ℕ, q.Prime ∧ (487 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (487 + 2)) ^ 2 < 8 * 487 + 1 :=
  ⟨223, by norm_num, by norm_num, by norm_num⟩
private theorem exists_488 (hp : Nat.Prime 488) : ∃ q : ℕ, q.Prime ∧ (488 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (488 + 2)) ^ 2 < 8 * 488 + 1 :=
  absurd hp (by norm_num)
private theorem exists_489 (hp : Nat.Prime 489) : ∃ q : ℕ, q.Prime ∧ (489 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (489 + 2)) ^ 2 < 8 * 489 + 1 :=
  absurd hp (by norm_num)
private theorem exists_490 (hp : Nat.Prime 490) : ∃ q : ℕ, q.Prime ∧ (490 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (490 + 2)) ^ 2 < 8 * 490 + 1 :=
  absurd hp (by norm_num)
private theorem exists_491 (hp : Nat.Prime 491) : ∃ q : ℕ, q.Prime ∧ (491 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (491 + 2)) ^ 2 < 8 * 491 + 1 :=
  ⟨223, by norm_num, by norm_num, by norm_num⟩
private theorem exists_492 (hp : Nat.Prime 492) : ∃ q : ℕ, q.Prime ∧ (492 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (492 + 2)) ^ 2 < 8 * 492 + 1 :=
  absurd hp (by norm_num)
private theorem exists_493 (hp : Nat.Prime 493) : ∃ q : ℕ, q.Prime ∧ (493 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (493 + 2)) ^ 2 < 8 * 493 + 1 :=
  absurd hp (by norm_num)
private theorem exists_494 (hp : Nat.Prime 494) : ∃ q : ℕ, q.Prime ∧ (494 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (494 + 2)) ^ 2 < 8 * 494 + 1 :=
  absurd hp (by norm_num)
private theorem exists_495 (hp : Nat.Prime 495) : ∃ q : ℕ, q.Prime ∧ (495 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (495 + 2)) ^ 2 < 8 * 495 + 1 :=
  absurd hp (by norm_num)
private theorem exists_496 (hp : Nat.Prime 496) : ∃ q : ℕ, q.Prime ∧ (496 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (496 + 2)) ^ 2 < 8 * 496 + 1 :=
  absurd hp (by norm_num)
private theorem exists_497 (hp : Nat.Prime 497) : ∃ q : ℕ, q.Prime ∧ (497 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (497 + 2)) ^ 2 < 8 * 497 + 1 :=
  absurd hp (by norm_num)
private theorem exists_498 (hp : Nat.Prime 498) : ∃ q : ℕ, q.Prime ∧ (498 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (498 + 2)) ^ 2 < 8 * 498 + 1 :=
  absurd hp (by norm_num)
private theorem exists_499 (hp : Nat.Prime 499) : ∃ q : ℕ, q.Prime ∧ (499 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (499 + 2)) ^ 2 < 8 * 499 + 1 :=
  ⟨223, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500 (hp : Nat.Prime 500) : ∃ q : ℕ, q.Prime ∧ (500 - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (500 + 2)) ^ 2 < 8 * 500 + 1 :=
  absurd hp (by norm_num)
private theorem exists_block_3_22 (P : ℕ) (hlo : 3 ≤ P) (hhi : P ≤ 22) (hp : Nat.Prime P) :
    ∃ q : ℕ, q.Prime ∧ (P - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (P + 2)) ^ 2 < 8 * P + 1 := by
  interval_cases P
  · exact exists_3 hp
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
private theorem exists_block_23_42 (P : ℕ) (hlo : 23 ≤ P) (hhi : P ≤ 42) (hp : Nat.Prime P) :
    ∃ q : ℕ, q.Prime ∧ (P - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (P + 2)) ^ 2 < 8 * P + 1 := by
  interval_cases P
  · exact exists_23 hp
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
private theorem exists_block_43_62 (P : ℕ) (hlo : 43 ≤ P) (hhi : P ≤ 62) (hp : Nat.Prime P) :
    ∃ q : ℕ, q.Prime ∧ (P - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (P + 2)) ^ 2 < 8 * P + 1 := by
  interval_cases P
  · exact exists_43 hp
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
private theorem exists_block_63_82 (P : ℕ) (hlo : 63 ≤ P) (hhi : P ≤ 82) (hp : Nat.Prime P) :
    ∃ q : ℕ, q.Prime ∧ (P - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (P + 2)) ^ 2 < 8 * P + 1 := by
  interval_cases P
  · exact exists_63 hp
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
private theorem exists_block_83_102 (P : ℕ) (hlo : 83 ≤ P) (hhi : P ≤ 102) (hp : Nat.Prime P) :
    ∃ q : ℕ, q.Prime ∧ (P - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (P + 2)) ^ 2 < 8 * P + 1 := by
  interval_cases P
  · exact exists_83 hp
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
private theorem exists_block_103_122 (P : ℕ) (hlo : 103 ≤ P) (hhi : P ≤ 122) (hp : Nat.Prime P) :
    ∃ q : ℕ, q.Prime ∧ (P - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (P + 2)) ^ 2 < 8 * P + 1 := by
  interval_cases P
  · exact exists_103 hp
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
private theorem exists_block_123_142 (P : ℕ) (hlo : 123 ≤ P) (hhi : P ≤ 142) (hp : Nat.Prime P) :
    ∃ q : ℕ, q.Prime ∧ (P - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (P + 2)) ^ 2 < 8 * P + 1 := by
  interval_cases P
  · exact exists_123 hp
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
private theorem exists_block_143_162 (P : ℕ) (hlo : 143 ≤ P) (hhi : P ≤ 162) (hp : Nat.Prime P) :
    ∃ q : ℕ, q.Prime ∧ (P - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (P + 2)) ^ 2 < 8 * P + 1 := by
  interval_cases P
  · exact exists_143 hp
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
private theorem exists_block_163_182 (P : ℕ) (hlo : 163 ≤ P) (hhi : P ≤ 182) (hp : Nat.Prime P) :
    ∃ q : ℕ, q.Prime ∧ (P - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (P + 2)) ^ 2 < 8 * P + 1 := by
  interval_cases P
  · exact exists_163 hp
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
private theorem exists_block_183_202 (P : ℕ) (hlo : 183 ≤ P) (hhi : P ≤ 202) (hp : Nat.Prime P) :
    ∃ q : ℕ, q.Prime ∧ (P - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (P + 2)) ^ 2 < 8 * P + 1 := by
  interval_cases P
  · exact exists_183 hp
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
  · exact exists_201 hp
  · exact exists_202 hp
private theorem exists_block_203_222 (P : ℕ) (hlo : 203 ≤ P) (hhi : P ≤ 222) (hp : Nat.Prime P) :
    ∃ q : ℕ, q.Prime ∧ (P - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (P + 2)) ^ 2 < 8 * P + 1 := by
  interval_cases P
  · exact exists_203 hp
  · exact exists_204 hp
  · exact exists_205 hp
  · exact exists_206 hp
  · exact exists_207 hp
  · exact exists_208 hp
  · exact exists_209 hp
  · exact exists_210 hp
  · exact exists_211 hp
  · exact exists_212 hp
  · exact exists_213 hp
  · exact exists_214 hp
  · exact exists_215 hp
  · exact exists_216 hp
  · exact exists_217 hp
  · exact exists_218 hp
  · exact exists_219 hp
  · exact exists_220 hp
  · exact exists_221 hp
  · exact exists_222 hp
private theorem exists_block_223_242 (P : ℕ) (hlo : 223 ≤ P) (hhi : P ≤ 242) (hp : Nat.Prime P) :
    ∃ q : ℕ, q.Prime ∧ (P - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (P + 2)) ^ 2 < 8 * P + 1 := by
  interval_cases P
  · exact exists_223 hp
  · exact exists_224 hp
  · exact exists_225 hp
  · exact exists_226 hp
  · exact exists_227 hp
  · exact exists_228 hp
  · exact exists_229 hp
  · exact exists_230 hp
  · exact exists_231 hp
  · exact exists_232 hp
  · exact exists_233 hp
  · exact exists_234 hp
  · exact exists_235 hp
  · exact exists_236 hp
  · exact exists_237 hp
  · exact exists_238 hp
  · exact exists_239 hp
  · exact exists_240 hp
  · exact exists_241 hp
  · exact exists_242 hp
private theorem exists_block_243_262 (P : ℕ) (hlo : 243 ≤ P) (hhi : P ≤ 262) (hp : Nat.Prime P) :
    ∃ q : ℕ, q.Prime ∧ (P - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (P + 2)) ^ 2 < 8 * P + 1 := by
  interval_cases P
  · exact exists_243 hp
  · exact exists_244 hp
  · exact exists_245 hp
  · exact exists_246 hp
  · exact exists_247 hp
  · exact exists_248 hp
  · exact exists_249 hp
  · exact exists_250 hp
  · exact exists_251 hp
  · exact exists_252 hp
  · exact exists_253 hp
  · exact exists_254 hp
  · exact exists_255 hp
  · exact exists_256 hp
  · exact exists_257 hp
  · exact exists_258 hp
  · exact exists_259 hp
  · exact exists_260 hp
  · exact exists_261 hp
  · exact exists_262 hp
private theorem exists_block_263_282 (P : ℕ) (hlo : 263 ≤ P) (hhi : P ≤ 282) (hp : Nat.Prime P) :
    ∃ q : ℕ, q.Prime ∧ (P - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (P + 2)) ^ 2 < 8 * P + 1 := by
  interval_cases P
  · exact exists_263 hp
  · exact exists_264 hp
  · exact exists_265 hp
  · exact exists_266 hp
  · exact exists_267 hp
  · exact exists_268 hp
  · exact exists_269 hp
  · exact exists_270 hp
  · exact exists_271 hp
  · exact exists_272 hp
  · exact exists_273 hp
  · exact exists_274 hp
  · exact exists_275 hp
  · exact exists_276 hp
  · exact exists_277 hp
  · exact exists_278 hp
  · exact exists_279 hp
  · exact exists_280 hp
  · exact exists_281 hp
  · exact exists_282 hp
private theorem exists_block_283_302 (P : ℕ) (hlo : 283 ≤ P) (hhi : P ≤ 302) (hp : Nat.Prime P) :
    ∃ q : ℕ, q.Prime ∧ (P - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (P + 2)) ^ 2 < 8 * P + 1 := by
  interval_cases P
  · exact exists_283 hp
  · exact exists_284 hp
  · exact exists_285 hp
  · exact exists_286 hp
  · exact exists_287 hp
  · exact exists_288 hp
  · exact exists_289 hp
  · exact exists_290 hp
  · exact exists_291 hp
  · exact exists_292 hp
  · exact exists_293 hp
  · exact exists_294 hp
  · exact exists_295 hp
  · exact exists_296 hp
  · exact exists_297 hp
  · exact exists_298 hp
  · exact exists_299 hp
  · exact exists_300 hp
  · exact exists_301 hp
  · exact exists_302 hp
private theorem exists_block_303_322 (P : ℕ) (hlo : 303 ≤ P) (hhi : P ≤ 322) (hp : Nat.Prime P) :
    ∃ q : ℕ, q.Prime ∧ (P - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (P + 2)) ^ 2 < 8 * P + 1 := by
  interval_cases P
  · exact exists_303 hp
  · exact exists_304 hp
  · exact exists_305 hp
  · exact exists_306 hp
  · exact exists_307 hp
  · exact exists_308 hp
  · exact exists_309 hp
  · exact exists_310 hp
  · exact exists_311 hp
  · exact exists_312 hp
  · exact exists_313 hp
  · exact exists_314 hp
  · exact exists_315 hp
  · exact exists_316 hp
  · exact exists_317 hp
  · exact exists_318 hp
  · exact exists_319 hp
  · exact exists_320 hp
  · exact exists_321 hp
  · exact exists_322 hp
private theorem exists_block_323_342 (P : ℕ) (hlo : 323 ≤ P) (hhi : P ≤ 342) (hp : Nat.Prime P) :
    ∃ q : ℕ, q.Prime ∧ (P - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (P + 2)) ^ 2 < 8 * P + 1 := by
  interval_cases P
  · exact exists_323 hp
  · exact exists_324 hp
  · exact exists_325 hp
  · exact exists_326 hp
  · exact exists_327 hp
  · exact exists_328 hp
  · exact exists_329 hp
  · exact exists_330 hp
  · exact exists_331 hp
  · exact exists_332 hp
  · exact exists_333 hp
  · exact exists_334 hp
  · exact exists_335 hp
  · exact exists_336 hp
  · exact exists_337 hp
  · exact exists_338 hp
  · exact exists_339 hp
  · exact exists_340 hp
  · exact exists_341 hp
  · exact exists_342 hp
private theorem exists_block_343_362 (P : ℕ) (hlo : 343 ≤ P) (hhi : P ≤ 362) (hp : Nat.Prime P) :
    ∃ q : ℕ, q.Prime ∧ (P - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (P + 2)) ^ 2 < 8 * P + 1 := by
  interval_cases P
  · exact exists_343 hp
  · exact exists_344 hp
  · exact exists_345 hp
  · exact exists_346 hp
  · exact exists_347 hp
  · exact exists_348 hp
  · exact exists_349 hp
  · exact exists_350 hp
  · exact exists_351 hp
  · exact exists_352 hp
  · exact exists_353 hp
  · exact exists_354 hp
  · exact exists_355 hp
  · exact exists_356 hp
  · exact exists_357 hp
  · exact exists_358 hp
  · exact exists_359 hp
  · exact exists_360 hp
  · exact exists_361 hp
  · exact exists_362 hp
private theorem exists_block_363_382 (P : ℕ) (hlo : 363 ≤ P) (hhi : P ≤ 382) (hp : Nat.Prime P) :
    ∃ q : ℕ, q.Prime ∧ (P - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (P + 2)) ^ 2 < 8 * P + 1 := by
  interval_cases P
  · exact exists_363 hp
  · exact exists_364 hp
  · exact exists_365 hp
  · exact exists_366 hp
  · exact exists_367 hp
  · exact exists_368 hp
  · exact exists_369 hp
  · exact exists_370 hp
  · exact exists_371 hp
  · exact exists_372 hp
  · exact exists_373 hp
  · exact exists_374 hp
  · exact exists_375 hp
  · exact exists_376 hp
  · exact exists_377 hp
  · exact exists_378 hp
  · exact exists_379 hp
  · exact exists_380 hp
  · exact exists_381 hp
  · exact exists_382 hp
private theorem exists_block_383_402 (P : ℕ) (hlo : 383 ≤ P) (hhi : P ≤ 402) (hp : Nat.Prime P) :
    ∃ q : ℕ, q.Prime ∧ (P - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (P + 2)) ^ 2 < 8 * P + 1 := by
  interval_cases P
  · exact exists_383 hp
  · exact exists_384 hp
  · exact exists_385 hp
  · exact exists_386 hp
  · exact exists_387 hp
  · exact exists_388 hp
  · exact exists_389 hp
  · exact exists_390 hp
  · exact exists_391 hp
  · exact exists_392 hp
  · exact exists_393 hp
  · exact exists_394 hp
  · exact exists_395 hp
  · exact exists_396 hp
  · exact exists_397 hp
  · exact exists_398 hp
  · exact exists_399 hp
  · exact exists_400 hp
  · exact exists_401 hp
  · exact exists_402 hp
private theorem exists_block_403_422 (P : ℕ) (hlo : 403 ≤ P) (hhi : P ≤ 422) (hp : Nat.Prime P) :
    ∃ q : ℕ, q.Prime ∧ (P - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (P + 2)) ^ 2 < 8 * P + 1 := by
  interval_cases P
  · exact exists_403 hp
  · exact exists_404 hp
  · exact exists_405 hp
  · exact exists_406 hp
  · exact exists_407 hp
  · exact exists_408 hp
  · exact exists_409 hp
  · exact exists_410 hp
  · exact exists_411 hp
  · exact exists_412 hp
  · exact exists_413 hp
  · exact exists_414 hp
  · exact exists_415 hp
  · exact exists_416 hp
  · exact exists_417 hp
  · exact exists_418 hp
  · exact exists_419 hp
  · exact exists_420 hp
  · exact exists_421 hp
  · exact exists_422 hp
private theorem exists_block_423_442 (P : ℕ) (hlo : 423 ≤ P) (hhi : P ≤ 442) (hp : Nat.Prime P) :
    ∃ q : ℕ, q.Prime ∧ (P - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (P + 2)) ^ 2 < 8 * P + 1 := by
  interval_cases P
  · exact exists_423 hp
  · exact exists_424 hp
  · exact exists_425 hp
  · exact exists_426 hp
  · exact exists_427 hp
  · exact exists_428 hp
  · exact exists_429 hp
  · exact exists_430 hp
  · exact exists_431 hp
  · exact exists_432 hp
  · exact exists_433 hp
  · exact exists_434 hp
  · exact exists_435 hp
  · exact exists_436 hp
  · exact exists_437 hp
  · exact exists_438 hp
  · exact exists_439 hp
  · exact exists_440 hp
  · exact exists_441 hp
  · exact exists_442 hp
private theorem exists_block_443_462 (P : ℕ) (hlo : 443 ≤ P) (hhi : P ≤ 462) (hp : Nat.Prime P) :
    ∃ q : ℕ, q.Prime ∧ (P - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (P + 2)) ^ 2 < 8 * P + 1 := by
  interval_cases P
  · exact exists_443 hp
  · exact exists_444 hp
  · exact exists_445 hp
  · exact exists_446 hp
  · exact exists_447 hp
  · exact exists_448 hp
  · exact exists_449 hp
  · exact exists_450 hp
  · exact exists_451 hp
  · exact exists_452 hp
  · exact exists_453 hp
  · exact exists_454 hp
  · exact exists_455 hp
  · exact exists_456 hp
  · exact exists_457 hp
  · exact exists_458 hp
  · exact exists_459 hp
  · exact exists_460 hp
  · exact exists_461 hp
  · exact exists_462 hp
private theorem exists_block_463_482 (P : ℕ) (hlo : 463 ≤ P) (hhi : P ≤ 482) (hp : Nat.Prime P) :
    ∃ q : ℕ, q.Prime ∧ (P - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (P + 2)) ^ 2 < 8 * P + 1 := by
  interval_cases P
  · exact exists_463 hp
  · exact exists_464 hp
  · exact exists_465 hp
  · exact exists_466 hp
  · exact exists_467 hp
  · exact exists_468 hp
  · exact exists_469 hp
  · exact exists_470 hp
  · exact exists_471 hp
  · exact exists_472 hp
  · exact exists_473 hp
  · exact exists_474 hp
  · exact exists_475 hp
  · exact exists_476 hp
  · exact exists_477 hp
  · exact exists_478 hp
  · exact exists_479 hp
  · exact exists_480 hp
  · exact exists_481 hp
  · exact exists_482 hp
private theorem exists_block_483_500 (P : ℕ) (hlo : 483 ≤ P) (hhi : P ≤ 500) (hp : Nat.Prime P) :
    ∃ q : ℕ, q.Prime ∧ (P - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (P + 2)) ^ 2 < 8 * P + 1 := by
  interval_cases P
  · exact exists_483 hp
  · exact exists_484 hp
  · exact exists_485 hp
  · exact exists_486 hp
  · exact exists_487 hp
  · exact exists_488 hp
  · exact exists_489 hp
  · exact exists_490 hp
  · exact exists_491 hp
  · exact exists_492 hp
  · exact exists_493 hp
  · exact exists_494 hp
  · exact exists_495 hp
  · exact exists_496 hp
  · exact exists_497 hp
  · exact exists_498 hp
  · exact exists_499 hp
  · exact exists_500 hp

private theorem exists_of_range (P : ℕ) (hlo : 3 ≤ P) (hN : P ≤ 500) (hp : Nat.Prime P) :
    ∃ q : ℕ, q.Prime ∧ (P - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (P + 2)) ^ 2 < 8 * P + 1 := by
  rcases Nat.lt_or_ge P 23 with h23 | h23
  · exact exists_block_3_22 P hlo (Nat.lt_succ_iff.mp h23) hp
  rcases Nat.lt_or_ge P 43 with h43 | h43
  · exact exists_block_23_42 P h23 (Nat.lt_succ_iff.mp h43) hp
  rcases Nat.lt_or_ge P 63 with h63 | h63
  · exact exists_block_43_62 P h43 (Nat.lt_succ_iff.mp h63) hp
  rcases Nat.lt_or_ge P 83 with h83 | h83
  · exact exists_block_63_82 P h63 (Nat.lt_succ_iff.mp h83) hp
  rcases Nat.lt_or_ge P 103 with h103 | h103
  · exact exists_block_83_102 P h83 (Nat.lt_succ_iff.mp h103) hp
  rcases Nat.lt_or_ge P 123 with h123 | h123
  · exact exists_block_103_122 P h103 (Nat.lt_succ_iff.mp h123) hp
  rcases Nat.lt_or_ge P 143 with h143 | h143
  · exact exists_block_123_142 P h123 (Nat.lt_succ_iff.mp h143) hp
  rcases Nat.lt_or_ge P 163 with h163 | h163
  · exact exists_block_143_162 P h143 (Nat.lt_succ_iff.mp h163) hp
  rcases Nat.lt_or_ge P 183 with h183 | h183
  · exact exists_block_163_182 P h163 (Nat.lt_succ_iff.mp h183) hp
  rcases Nat.lt_or_ge P 203 with h203 | h203
  · exact exists_block_183_202 P h183 (Nat.lt_succ_iff.mp h203) hp
  rcases Nat.lt_or_ge P 223 with h223 | h223
  · exact exists_block_203_222 P h203 (Nat.lt_succ_iff.mp h223) hp
  rcases Nat.lt_or_ge P 243 with h243 | h243
  · exact exists_block_223_242 P h223 (Nat.lt_succ_iff.mp h243) hp
  rcases Nat.lt_or_ge P 263 with h263 | h263
  · exact exists_block_243_262 P h243 (Nat.lt_succ_iff.mp h263) hp
  rcases Nat.lt_or_ge P 283 with h283 | h283
  · exact exists_block_263_282 P h263 (Nat.lt_succ_iff.mp h283) hp
  rcases Nat.lt_or_ge P 303 with h303 | h303
  · exact exists_block_283_302 P h283 (Nat.lt_succ_iff.mp h303) hp
  rcases Nat.lt_or_ge P 323 with h323 | h323
  · exact exists_block_303_322 P h303 (Nat.lt_succ_iff.mp h323) hp
  rcases Nat.lt_or_ge P 343 with h343 | h343
  · exact exists_block_323_342 P h323 (Nat.lt_succ_iff.mp h343) hp
  rcases Nat.lt_or_ge P 363 with h363 | h363
  · exact exists_block_343_362 P h343 (Nat.lt_succ_iff.mp h363) hp
  rcases Nat.lt_or_ge P 383 with h383 | h383
  · exact exists_block_363_382 P h363 (Nat.lt_succ_iff.mp h383) hp
  rcases Nat.lt_or_ge P 403 with h403 | h403
  · exact exists_block_383_402 P h383 (Nat.lt_succ_iff.mp h403) hp
  rcases Nat.lt_or_ge P 423 with h423 | h423
  · exact exists_block_403_422 P h403 (Nat.lt_succ_iff.mp h423) hp
  rcases Nat.lt_or_ge P 443 with h443 | h443
  · exact exists_block_423_442 P h423 (Nat.lt_succ_iff.mp h443) hp
  rcases Nat.lt_or_ge P 463 with h463 | h463
  · exact exists_block_443_462 P h443 (Nat.lt_succ_iff.mp h463) hp
  rcases Nat.lt_or_ge P 483 with h483 | h483
  · exact exists_block_463_482 P h463 (Nat.lt_succ_iff.mp h483) hp
  exact exists_block_483_500 P h483 hN hp

def H1 : Prop :=
  ∀ P : ℕ, P.Prime → 3 ≤ P → P ≤ 500 → ∃ q : ℕ, q.Prime ∧ (P - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (P + 2)) ^ 2 < 8 * P + 1

def H2 : Prop :=
  ∀ P : ℕ, P.Prime → 500 < P → ∃ q : ℕ, q.Prime ∧ (P - (2 * q + 2)) ^ 2 < 16 * q + 1 ∧ (2 * q - (P + 2)) ^ 2 < 8 * P + 1

theorem H1_holds : H1 := by
  intro P hp hlo hhi
  exact exists_of_range P hlo hhi hp

theorem main : H1 → H2 → OMA.R_oeis_a145376_R2.H1 := by
  intro h1 h2 P hp hlo
  rcases Nat.lt_or_ge 500 P with h | h
  · exact h2 P hp h
  · exact h1 P hp hlo h

end OMA.R_oeis_a145376_R2_H1_R1
