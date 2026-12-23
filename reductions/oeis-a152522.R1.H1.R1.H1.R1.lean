import OMAReductions.R_oeis_a152522_R1_H1_R1
import Mathlib

/-
  Every k with 2 ≤ k ≤ 151 is a + b + 1 with 6a + 1 and 6b + 5 prime.
  The leftover is every k > 151.
-/

namespace OMA.R_oeis_a152522_R1_H1_R1_H1_R1

private theorem exists_2 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 2 :=
  ⟨1, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 3 :=
  ⟨1, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 4 :=
  ⟨1, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 5 :=
  ⟨1, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 6 :=
  ⟨1, 4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_7 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 7 :=
  ⟨2, 4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 8 :=
  ⟨1, 6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 9 :=
  ⟨1, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 10 :=
  ⟨1, 8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_11 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 11 :=
  ⟨1, 9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_12 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 12 :=
  ⟨2, 9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_13 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 13 :=
  ⟨1, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_14 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 14 :=
  ⟨2, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_15 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 15 :=
  ⟨1, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 16 :=
  ⟨1, 14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 17 :=
  ⟨2, 14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 18 :=
  ⟨1, 16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_19 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 19 :=
  ⟨1, 17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 20 :=
  ⟨1, 18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_21 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 21 :=
  ⟨2, 18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_22 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 22 :=
  ⟨3, 18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_23 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 23 :=
  ⟨1, 21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_24 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 24 :=
  ⟨1, 22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_25 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 25 :=
  ⟨2, 22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_26 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 26 :=
  ⟨1, 24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_27 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 27 :=
  ⟨2, 24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_28 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 28 :=
  ⟨3, 24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_29 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 29 :=
  ⟨1, 27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_30 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 30 :=
  ⟨1, 28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_31 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 31 :=
  ⟨1, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_32 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 32 :=
  ⟨2, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_33 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 33 :=
  ⟨1, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_34 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 34 :=
  ⟨1, 32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_35 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 35 :=
  ⟨2, 32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_36 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 36 :=
  ⟨3, 32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_37 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 37 :=
  ⟨5, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_38 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 38 :=
  ⟨5, 32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_39 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 39 :=
  ⟨1, 37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 40 :=
  ⟨1, 38, by norm_num, by norm_num, by norm_num⟩
private theorem exists_41 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 41 :=
  ⟨1, 39, by norm_num, by norm_num, by norm_num⟩
private theorem exists_42 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 42 :=
  ⟨2, 39, by norm_num, by norm_num, by norm_num⟩
private theorem exists_43 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 43 :=
  ⟨1, 41, by norm_num, by norm_num, by norm_num⟩
private theorem exists_44 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 44 :=
  ⟨1, 42, by norm_num, by norm_num, by norm_num⟩
private theorem exists_45 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 45 :=
  ⟨1, 43, by norm_num, by norm_num, by norm_num⟩
private theorem exists_46 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 46 :=
  ⟨1, 44, by norm_num, by norm_num, by norm_num⟩
private theorem exists_47 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 47 :=
  ⟨2, 44, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 48 :=
  ⟨1, 46, by norm_num, by norm_num, by norm_num⟩
private theorem exists_49 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 49 :=
  ⟨2, 46, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 50 :=
  ⟨1, 48, by norm_num, by norm_num, by norm_num⟩
private theorem exists_51 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 51 :=
  ⟨2, 48, by norm_num, by norm_num, by norm_num⟩
private theorem exists_52 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 52 :=
  ⟨3, 48, by norm_num, by norm_num, by norm_num⟩
private theorem exists_53 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 53 :=
  ⟨1, 51, by norm_num, by norm_num, by norm_num⟩
private theorem exists_54 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 54 :=
  ⟨1, 52, by norm_num, by norm_num, by norm_num⟩
private theorem exists_55 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 55 :=
  ⟨2, 52, by norm_num, by norm_num, by norm_num⟩
private theorem exists_56 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 56 :=
  ⟨3, 52, by norm_num, by norm_num, by norm_num⟩
private theorem exists_57 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 57 :=
  ⟨5, 51, by norm_num, by norm_num, by norm_num⟩
private theorem exists_58 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 58 :=
  ⟨5, 52, by norm_num, by norm_num, by norm_num⟩
private theorem exists_59 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 59 :=
  ⟨1, 57, by norm_num, by norm_num, by norm_num⟩
private theorem exists_60 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 60 :=
  ⟨1, 58, by norm_num, by norm_num, by norm_num⟩
private theorem exists_61 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 61 :=
  ⟨1, 59, by norm_num, by norm_num, by norm_num⟩
private theorem exists_62 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 62 :=
  ⟨2, 59, by norm_num, by norm_num, by norm_num⟩
private theorem exists_63 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 63 :=
  ⟨3, 59, by norm_num, by norm_num, by norm_num⟩
private theorem exists_64 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 64 :=
  ⟨5, 58, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 65 :=
  ⟨1, 63, by norm_num, by norm_num, by norm_num⟩
private theorem exists_66 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 66 :=
  ⟨1, 64, by norm_num, by norm_num, by norm_num⟩
private theorem exists_67 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 67 :=
  ⟨2, 64, by norm_num, by norm_num, by norm_num⟩
private theorem exists_68 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 68 :=
  ⟨1, 66, by norm_num, by norm_num, by norm_num⟩
private theorem exists_69 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 69 :=
  ⟨2, 66, by norm_num, by norm_num, by norm_num⟩
private theorem exists_70 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 70 :=
  ⟨3, 66, by norm_num, by norm_num, by norm_num⟩
private theorem exists_71 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 71 :=
  ⟨1, 69, by norm_num, by norm_num, by norm_num⟩
private theorem exists_72 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 72 :=
  ⟨2, 69, by norm_num, by norm_num, by norm_num⟩
private theorem exists_73 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 73 :=
  ⟨1, 71, by norm_num, by norm_num, by norm_num⟩
private theorem exists_74 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 74 :=
  ⟨2, 71, by norm_num, by norm_num, by norm_num⟩
private theorem exists_75 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 75 :=
  ⟨1, 73, by norm_num, by norm_num, by norm_num⟩
private theorem exists_76 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 76 :=
  ⟨1, 74, by norm_num, by norm_num, by norm_num⟩
private theorem exists_77 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 77 :=
  ⟨2, 74, by norm_num, by norm_num, by norm_num⟩
private theorem exists_78 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 78 :=
  ⟨1, 76, by norm_num, by norm_num, by norm_num⟩
private theorem exists_79 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 79 :=
  ⟨1, 77, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 80 :=
  ⟨2, 77, by norm_num, by norm_num, by norm_num⟩
private theorem exists_81 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 81 :=
  ⟨1, 79, by norm_num, by norm_num, by norm_num⟩
private theorem exists_82 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 82 :=
  ⟨2, 79, by norm_num, by norm_num, by norm_num⟩
private theorem exists_83 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 83 :=
  ⟨1, 81, by norm_num, by norm_num, by norm_num⟩
private theorem exists_84 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 84 :=
  ⟨2, 81, by norm_num, by norm_num, by norm_num⟩
private theorem exists_85 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 85 :=
  ⟨1, 83, by norm_num, by norm_num, by norm_num⟩
private theorem exists_86 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 86 :=
  ⟨1, 84, by norm_num, by norm_num, by norm_num⟩
private theorem exists_87 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 87 :=
  ⟨2, 84, by norm_num, by norm_num, by norm_num⟩
private theorem exists_88 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 88 :=
  ⟨1, 86, by norm_num, by norm_num, by norm_num⟩
private theorem exists_89 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 89 :=
  ⟨2, 86, by norm_num, by norm_num, by norm_num⟩
private theorem exists_90 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 90 :=
  ⟨3, 86, by norm_num, by norm_num, by norm_num⟩
private theorem exists_91 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 91 :=
  ⟨6, 84, by norm_num, by norm_num, by norm_num⟩
private theorem exists_92 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 92 :=
  ⟨5, 86, by norm_num, by norm_num, by norm_num⟩
private theorem exists_93 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 93 :=
  ⟨6, 86, by norm_num, by norm_num, by norm_num⟩
private theorem exists_94 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 94 :=
  ⟨1, 92, by norm_num, by norm_num, by norm_num⟩
private theorem exists_95 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 95 :=
  ⟨1, 93, by norm_num, by norm_num, by norm_num⟩
private theorem exists_96 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 96 :=
  ⟨1, 94, by norm_num, by norm_num, by norm_num⟩
private theorem exists_97 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 97 :=
  ⟨2, 94, by norm_num, by norm_num, by norm_num⟩
private theorem exists_98 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 98 :=
  ⟨3, 94, by norm_num, by norm_num, by norm_num⟩
private theorem exists_99 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 99 :=
  ⟨1, 97, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 100 :=
  ⟨1, 98, by norm_num, by norm_num, by norm_num⟩
private theorem exists_101 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 101 :=
  ⟨1, 99, by norm_num, by norm_num, by norm_num⟩
private theorem exists_102 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 102 :=
  ⟨2, 99, by norm_num, by norm_num, by norm_num⟩
private theorem exists_103 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 103 :=
  ⟨3, 99, by norm_num, by norm_num, by norm_num⟩
private theorem exists_104 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 104 :=
  ⟨1, 102, by norm_num, by norm_num, by norm_num⟩
private theorem exists_105 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 105 :=
  ⟨2, 102, by norm_num, by norm_num, by norm_num⟩
private theorem exists_106 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 106 :=
  ⟨3, 102, by norm_num, by norm_num, by norm_num⟩
private theorem exists_107 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 107 :=
  ⟨7, 99, by norm_num, by norm_num, by norm_num⟩
private theorem exists_108 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 108 :=
  ⟨1, 106, by norm_num, by norm_num, by norm_num⟩
private theorem exists_109 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 109 :=
  ⟨1, 107, by norm_num, by norm_num, by norm_num⟩
private theorem exists_110 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 110 :=
  ⟨1, 108, by norm_num, by norm_num, by norm_num⟩
private theorem exists_111 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 111 :=
  ⟨1, 109, by norm_num, by norm_num, by norm_num⟩
private theorem exists_112 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 112 :=
  ⟨2, 109, by norm_num, by norm_num, by norm_num⟩
private theorem exists_113 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 113 :=
  ⟨3, 109, by norm_num, by norm_num, by norm_num⟩
private theorem exists_114 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 114 :=
  ⟨1, 112, by norm_num, by norm_num, by norm_num⟩
private theorem exists_115 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 115 :=
  ⟨1, 113, by norm_num, by norm_num, by norm_num⟩
private theorem exists_116 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 116 :=
  ⟨2, 113, by norm_num, by norm_num, by norm_num⟩
private theorem exists_117 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 117 :=
  ⟨3, 113, by norm_num, by norm_num, by norm_num⟩
private theorem exists_118 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 118 :=
  ⟨1, 116, by norm_num, by norm_num, by norm_num⟩
private theorem exists_119 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 119 :=
  ⟨2, 116, by norm_num, by norm_num, by norm_num⟩
private theorem exists_120 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 120 :=
  ⟨3, 116, by norm_num, by norm_num, by norm_num⟩
private theorem exists_121 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 121 :=
  ⟨1, 119, by norm_num, by norm_num, by norm_num⟩
private theorem exists_122 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 122 :=
  ⟨2, 119, by norm_num, by norm_num, by norm_num⟩
private theorem exists_123 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 123 :=
  ⟨3, 119, by norm_num, by norm_num, by norm_num⟩
private theorem exists_124 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 124 :=
  ⟨7, 116, by norm_num, by norm_num, by norm_num⟩
private theorem exists_125 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 125 :=
  ⟨1, 123, by norm_num, by norm_num, by norm_num⟩
private theorem exists_126 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 126 :=
  ⟨2, 123, by norm_num, by norm_num, by norm_num⟩
private theorem exists_127 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 127 :=
  ⟨3, 123, by norm_num, by norm_num, by norm_num⟩
private theorem exists_128 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 128 :=
  ⟨1, 126, by norm_num, by norm_num, by norm_num⟩
private theorem exists_129 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 129 :=
  ⟨2, 126, by norm_num, by norm_num, by norm_num⟩
private theorem exists_130 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 130 :=
  ⟨1, 128, by norm_num, by norm_num, by norm_num⟩
private theorem exists_131 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 131 :=
  ⟨2, 128, by norm_num, by norm_num, by norm_num⟩
private theorem exists_132 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 132 :=
  ⟨3, 128, by norm_num, by norm_num, by norm_num⟩
private theorem exists_133 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 133 :=
  ⟨6, 126, by norm_num, by norm_num, by norm_num⟩
private theorem exists_134 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 134 :=
  ⟨1, 132, by norm_num, by norm_num, by norm_num⟩
private theorem exists_135 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 135 :=
  ⟨2, 132, by norm_num, by norm_num, by norm_num⟩
private theorem exists_136 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 136 :=
  ⟨1, 134, by norm_num, by norm_num, by norm_num⟩
private theorem exists_137 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 137 :=
  ⟨2, 134, by norm_num, by norm_num, by norm_num⟩
private theorem exists_138 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 138 :=
  ⟨1, 136, by norm_num, by norm_num, by norm_num⟩
private theorem exists_139 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 139 :=
  ⟨1, 137, by norm_num, by norm_num, by norm_num⟩
private theorem exists_140 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 140 :=
  ⟨2, 137, by norm_num, by norm_num, by norm_num⟩
private theorem exists_141 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 141 :=
  ⟨1, 139, by norm_num, by norm_num, by norm_num⟩
private theorem exists_142 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 142 :=
  ⟨2, 139, by norm_num, by norm_num, by norm_num⟩
private theorem exists_143 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 143 :=
  ⟨3, 139, by norm_num, by norm_num, by norm_num⟩
private theorem exists_144 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 144 :=
  ⟨1, 142, by norm_num, by norm_num, by norm_num⟩
private theorem exists_145 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 145 :=
  ⟨1, 143, by norm_num, by norm_num, by norm_num⟩
private theorem exists_146 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 146 :=
  ⟨2, 143, by norm_num, by norm_num, by norm_num⟩
private theorem exists_147 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 147 :=
  ⟨3, 143, by norm_num, by norm_num, by norm_num⟩
private theorem exists_148 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 148 :=
  ⟨1, 146, by norm_num, by norm_num, by norm_num⟩
private theorem exists_149 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 149 :=
  ⟨1, 147, by norm_num, by norm_num, by norm_num⟩
private theorem exists_150 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 150 :=
  ⟨2, 147, by norm_num, by norm_num, by norm_num⟩
private theorem exists_151 : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 151 :=
  ⟨3, 147, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_2_21 (k : ℕ) (hlo : 2 ≤ k) (hhi : k ≤ 21) :
    ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = k := by
  interval_cases k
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
private theorem exists_block_22_41 (k : ℕ) (hlo : 22 ≤ k) (hhi : k ≤ 41) :
    ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = k := by
  interval_cases k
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
private theorem exists_block_42_61 (k : ℕ) (hlo : 42 ≤ k) (hhi : k ≤ 61) :
    ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = k := by
  interval_cases k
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
private theorem exists_block_62_81 (k : ℕ) (hlo : 62 ≤ k) (hhi : k ≤ 81) :
    ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = k := by
  interval_cases k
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
private theorem exists_block_82_101 (k : ℕ) (hlo : 82 ≤ k) (hhi : k ≤ 101) :
    ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = k := by
  interval_cases k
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
private theorem exists_block_102_121 (k : ℕ) (hlo : 102 ≤ k) (hhi : k ≤ 121) :
    ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = k := by
  interval_cases k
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
private theorem exists_block_122_141 (k : ℕ) (hlo : 122 ≤ k) (hhi : k ≤ 141) :
    ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = k := by
  interval_cases k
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
private theorem exists_block_142_151 (k : ℕ) (hlo : 142 ≤ k) (hhi : k ≤ 151) :
    ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = k := by
  interval_cases k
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

private theorem exists_of_range (k : ℕ) (hn : 1 < k) (hN : k ≤ 151) :
    ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = k := by
  rcases Nat.lt_or_ge k 22 with h22 | h22
  · exact exists_block_2_21 k (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h22)
  rcases Nat.lt_or_ge k 42 with h42 | h42
  · exact exists_block_22_41 k h22 (Nat.lt_succ_iff.mp h42)
  rcases Nat.lt_or_ge k 62 with h62 | h62
  · exact exists_block_42_61 k h42 (Nat.lt_succ_iff.mp h62)
  rcases Nat.lt_or_ge k 82 with h82 | h82
  · exact exists_block_62_81 k h62 (Nat.lt_succ_iff.mp h82)
  rcases Nat.lt_or_ge k 102 with h102 | h102
  · exact exists_block_82_101 k h82 (Nat.lt_succ_iff.mp h102)
  rcases Nat.lt_or_ge k 122 with h122 | h122
  · exact exists_block_102_121 k h102 (Nat.lt_succ_iff.mp h122)
  rcases Nat.lt_or_ge k 142 with h142 | h142
  · exact exists_block_122_141 k h122 (Nat.lt_succ_iff.mp h142)
  exact exists_block_142_151 k h142 hN

def H1 : Prop :=
  ∀ k : ℕ, 2 ≤ k → k ≤ 151 → ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = k

def H2 : Prop :=
  ∀ k : ℕ, 151 < k → ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = k

theorem H1_holds : H1 := by
  intro k hn hN
  exact exists_of_range k hn hN

theorem main : H1 → H2 → OMA.R_oeis_a152522_R1_H1_R1.H1 := by
  intro h1 h2 k hl
  rcases Nat.lt_or_ge 151 k with h | h
  · exact h2 k h
  · exact h1 k hl h

end OMA.R_oeis_a152522_R1_H1_R1_H1_R1
