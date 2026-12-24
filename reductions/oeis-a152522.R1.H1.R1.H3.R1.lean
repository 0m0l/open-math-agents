import OMAReductions.R_oeis_a152522_R1_H1_R1
import Mathlib

/-
  Every k with 1 ≤ k ≤ 150: if 6k+1 is composite, k = a + b + 1 with 6a+5, 6b+5 prime.
  The leftover is every k > 150.
-/

namespace OMA.R_oeis_a152522_R1_H1_R1_H3_R1

private theorem exists_1 (hx : ¬ Nat.Prime (6 * 1 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 1 :=
  (hx (by norm_num)).elim
private theorem exists_2 (hx : ¬ Nat.Prime (6 * 2 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 2 :=
  (hx (by norm_num)).elim
private theorem exists_3 (hx : ¬ Nat.Prime (6 * 3 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 3 :=
  (hx (by norm_num)).elim
private theorem exists_4 (hx : ¬ Nat.Prime (6 * 4 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 4 :=
  ⟨0, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5 (hx : ¬ Nat.Prime (6 * 5 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 5 :=
  (hx (by norm_num)).elim
private theorem exists_6 (hx : ¬ Nat.Prime (6 * 6 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 6 :=
  (hx (by norm_num)).elim
private theorem exists_7 (hx : ¬ Nat.Prime (6 * 7 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 7 :=
  (hx (by norm_num)).elim
private theorem exists_8 (hx : ¬ Nat.Prime (6 * 8 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 8 :=
  ⟨0, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9 (hx : ¬ Nat.Prime (6 * 9 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 9 :=
  ⟨0, 8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10 (hx : ¬ Nat.Prime (6 * 10 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 10 :=
  (hx (by norm_num)).elim
private theorem exists_11 (hx : ¬ Nat.Prime (6 * 11 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 11 :=
  (hx (by norm_num)).elim
private theorem exists_12 (hx : ¬ Nat.Prime (6 * 12 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 12 :=
  (hx (by norm_num)).elim
private theorem exists_13 (hx : ¬ Nat.Prime (6 * 13 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 13 :=
  (hx (by norm_num)).elim
private theorem exists_14 (hx : ¬ Nat.Prime (6 * 14 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 14 :=
  ⟨0, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_15 (hx : ¬ Nat.Prime (6 * 15 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 15 :=
  ⟨0, 14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16 (hx : ¬ Nat.Prime (6 * 16 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 16 :=
  (hx (by norm_num)).elim
private theorem exists_17 (hx : ¬ Nat.Prime (6 * 17 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 17 :=
  (hx (by norm_num)).elim
private theorem exists_18 (hx : ¬ Nat.Prime (6 * 18 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 18 :=
  (hx (by norm_num)).elim
private theorem exists_19 (hx : ¬ Nat.Prime (6 * 19 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 19 :=
  ⟨0, 18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20 (hx : ¬ Nat.Prime (6 * 20 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 20 :=
  ⟨1, 18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_21 (hx : ¬ Nat.Prime (6 * 21 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 21 :=
  (hx (by norm_num)).elim
private theorem exists_22 (hx : ¬ Nat.Prime (6 * 22 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 22 :=
  ⟨0, 21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_23 (hx : ¬ Nat.Prime (6 * 23 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 23 :=
  (hx (by norm_num)).elim
private theorem exists_24 (hx : ¬ Nat.Prime (6 * 24 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 24 :=
  ⟨1, 22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_25 (hx : ¬ Nat.Prime (6 * 25 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 25 :=
  (hx (by norm_num)).elim
private theorem exists_26 (hx : ¬ Nat.Prime (6 * 26 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 26 :=
  (hx (by norm_num)).elim
private theorem exists_27 (hx : ¬ Nat.Prime (6 * 27 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 27 :=
  (hx (by norm_num)).elim
private theorem exists_28 (hx : ¬ Nat.Prime (6 * 28 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 28 :=
  ⟨0, 27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_29 (hx : ¬ Nat.Prime (6 * 29 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 29 :=
  ⟨0, 28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_30 (hx : ¬ Nat.Prime (6 * 30 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 30 :=
  (hx (by norm_num)).elim
private theorem exists_31 (hx : ¬ Nat.Prime (6 * 31 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 31 :=
  ⟨1, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_32 (hx : ¬ Nat.Prime (6 * 32 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 32 :=
  (hx (by norm_num)).elim
private theorem exists_33 (hx : ¬ Nat.Prime (6 * 33 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 33 :=
  (hx (by norm_num)).elim
private theorem exists_34 (hx : ¬ Nat.Prime (6 * 34 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 34 :=
  ⟨1, 32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_35 (hx : ¬ Nat.Prime (6 * 35 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 35 :=
  (hx (by norm_num)).elim
private theorem exists_36 (hx : ¬ Nat.Prime (6 * 36 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 36 :=
  ⟨3, 32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_37 (hx : ¬ Nat.Prime (6 * 37 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 37 :=
  (hx (by norm_num)).elim
private theorem exists_38 (hx : ¬ Nat.Prime (6 * 38 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 38 :=
  (hx (by norm_num)).elim
private theorem exists_39 (hx : ¬ Nat.Prime (6 * 39 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 39 :=
  ⟨0, 38, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40 (hx : ¬ Nat.Prime (6 * 40 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 40 :=
  (hx (by norm_num)).elim
private theorem exists_41 (hx : ¬ Nat.Prime (6 * 41 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 41 :=
  ⟨1, 39, by norm_num, by norm_num, by norm_num⟩
private theorem exists_42 (hx : ¬ Nat.Prime (6 * 42 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 42 :=
  ⟨0, 41, by norm_num, by norm_num, by norm_num⟩
private theorem exists_43 (hx : ¬ Nat.Prime (6 * 43 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 43 :=
  ⟨0, 42, by norm_num, by norm_num, by norm_num⟩
private theorem exists_44 (hx : ¬ Nat.Prime (6 * 44 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 44 :=
  ⟨0, 43, by norm_num, by norm_num, by norm_num⟩
private theorem exists_45 (hx : ¬ Nat.Prime (6 * 45 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 45 :=
  (hx (by norm_num)).elim
private theorem exists_46 (hx : ¬ Nat.Prime (6 * 46 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 46 :=
  (hx (by norm_num)).elim
private theorem exists_47 (hx : ¬ Nat.Prime (6 * 47 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 47 :=
  (hx (by norm_num)).elim
private theorem exists_48 (hx : ¬ Nat.Prime (6 * 48 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 48 :=
  ⟨1, 46, by norm_num, by norm_num, by norm_num⟩
private theorem exists_49 (hx : ¬ Nat.Prime (6 * 49 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 49 :=
  ⟨0, 48, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50 (hx : ¬ Nat.Prime (6 * 50 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 50 :=
  ⟨1, 48, by norm_num, by norm_num, by norm_num⟩
private theorem exists_51 (hx : ¬ Nat.Prime (6 * 51 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 51 :=
  (hx (by norm_num)).elim
private theorem exists_52 (hx : ¬ Nat.Prime (6 * 52 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 52 :=
  (hx (by norm_num)).elim
private theorem exists_53 (hx : ¬ Nat.Prime (6 * 53 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 53 :=
  ⟨0, 52, by norm_num, by norm_num, by norm_num⟩
private theorem exists_54 (hx : ¬ Nat.Prime (6 * 54 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 54 :=
  ⟨1, 52, by norm_num, by norm_num, by norm_num⟩
private theorem exists_55 (hx : ¬ Nat.Prime (6 * 55 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 55 :=
  (hx (by norm_num)).elim
private theorem exists_56 (hx : ¬ Nat.Prime (6 * 56 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 56 :=
  (hx (by norm_num)).elim
private theorem exists_57 (hx : ¬ Nat.Prime (6 * 57 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 57 :=
  ⟨4, 52, by norm_num, by norm_num, by norm_num⟩
private theorem exists_58 (hx : ¬ Nat.Prime (6 * 58 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 58 :=
  (hx (by norm_num)).elim
private theorem exists_59 (hx : ¬ Nat.Prime (6 * 59 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 59 :=
  ⟨0, 58, by norm_num, by norm_num, by norm_num⟩
private theorem exists_60 (hx : ¬ Nat.Prime (6 * 60 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 60 :=
  ⟨0, 59, by norm_num, by norm_num, by norm_num⟩
private theorem exists_61 (hx : ¬ Nat.Prime (6 * 61 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 61 :=
  (hx (by norm_num)).elim
private theorem exists_62 (hx : ¬ Nat.Prime (6 * 62 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 62 :=
  (hx (by norm_num)).elim
private theorem exists_63 (hx : ¬ Nat.Prime (6 * 63 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 63 :=
  (hx (by norm_num)).elim
private theorem exists_64 (hx : ¬ Nat.Prime (6 * 64 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 64 :=
  ⟨0, 63, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65 (hx : ¬ Nat.Prime (6 * 65 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 65 :=
  ⟨0, 64, by norm_num, by norm_num, by norm_num⟩
private theorem exists_66 (hx : ¬ Nat.Prime (6 * 66 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 66 :=
  (hx (by norm_num)).elim
private theorem exists_67 (hx : ¬ Nat.Prime (6 * 67 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 67 :=
  ⟨0, 66, by norm_num, by norm_num, by norm_num⟩
private theorem exists_68 (hx : ¬ Nat.Prime (6 * 68 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 68 :=
  (hx (by norm_num)).elim
private theorem exists_69 (hx : ¬ Nat.Prime (6 * 69 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 69 :=
  ⟨2, 66, by norm_num, by norm_num, by norm_num⟩
private theorem exists_70 (hx : ¬ Nat.Prime (6 * 70 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 70 :=
  (hx (by norm_num)).elim
private theorem exists_71 (hx : ¬ Nat.Prime (6 * 71 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 71 :=
  ⟨1, 69, by norm_num, by norm_num, by norm_num⟩
private theorem exists_72 (hx : ¬ Nat.Prime (6 * 72 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 72 :=
  (hx (by norm_num)).elim
private theorem exists_73 (hx : ¬ Nat.Prime (6 * 73 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 73 :=
  (hx (by norm_num)).elim
private theorem exists_74 (hx : ¬ Nat.Prime (6 * 74 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 74 :=
  ⟨0, 73, by norm_num, by norm_num, by norm_num⟩
private theorem exists_75 (hx : ¬ Nat.Prime (6 * 75 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 75 :=
  ⟨0, 74, by norm_num, by norm_num, by norm_num⟩
private theorem exists_76 (hx : ¬ Nat.Prime (6 * 76 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 76 :=
  (hx (by norm_num)).elim
private theorem exists_77 (hx : ¬ Nat.Prime (6 * 77 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 77 :=
  (hx (by norm_num)).elim
private theorem exists_78 (hx : ¬ Nat.Prime (6 * 78 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 78 :=
  ⟨0, 77, by norm_num, by norm_num, by norm_num⟩
private theorem exists_79 (hx : ¬ Nat.Prime (6 * 79 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 79 :=
  ⟨1, 77, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80 (hx : ¬ Nat.Prime (6 * 80 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 80 :=
  ⟨0, 79, by norm_num, by norm_num, by norm_num⟩
private theorem exists_81 (hx : ¬ Nat.Prime (6 * 81 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 81 :=
  (hx (by norm_num)).elim
private theorem exists_82 (hx : ¬ Nat.Prime (6 * 82 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 82 :=
  ⟨0, 81, by norm_num, by norm_num, by norm_num⟩
private theorem exists_83 (hx : ¬ Nat.Prime (6 * 83 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 83 :=
  (hx (by norm_num)).elim
private theorem exists_84 (hx : ¬ Nat.Prime (6 * 84 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 84 :=
  ⟨0, 83, by norm_num, by norm_num, by norm_num⟩
private theorem exists_85 (hx : ¬ Nat.Prime (6 * 85 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 85 :=
  ⟨0, 84, by norm_num, by norm_num, by norm_num⟩
private theorem exists_86 (hx : ¬ Nat.Prime (6 * 86 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 86 :=
  ⟨1, 84, by norm_num, by norm_num, by norm_num⟩
private theorem exists_87 (hx : ¬ Nat.Prime (6 * 87 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 87 :=
  (hx (by norm_num)).elim
private theorem exists_88 (hx : ¬ Nat.Prime (6 * 88 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 88 :=
  ⟨1, 86, by norm_num, by norm_num, by norm_num⟩
private theorem exists_89 (hx : ¬ Nat.Prime (6 * 89 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 89 :=
  ⟨2, 86, by norm_num, by norm_num, by norm_num⟩
private theorem exists_90 (hx : ¬ Nat.Prime (6 * 90 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 90 :=
  (hx (by norm_num)).elim
private theorem exists_91 (hx : ¬ Nat.Prime (6 * 91 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 91 :=
  (hx (by norm_num)).elim
private theorem exists_92 (hx : ¬ Nat.Prime (6 * 92 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 92 :=
  ⟨7, 84, by norm_num, by norm_num, by norm_num⟩
private theorem exists_93 (hx : ¬ Nat.Prime (6 * 93 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 93 :=
  ⟨0, 92, by norm_num, by norm_num, by norm_num⟩
private theorem exists_94 (hx : ¬ Nat.Prime (6 * 94 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 94 :=
  ⟨0, 93, by norm_num, by norm_num, by norm_num⟩
private theorem exists_95 (hx : ¬ Nat.Prime (6 * 95 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 95 :=
  (hx (by norm_num)).elim
private theorem exists_96 (hx : ¬ Nat.Prime (6 * 96 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 96 :=
  (hx (by norm_num)).elim
private theorem exists_97 (hx : ¬ Nat.Prime (6 * 97 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 97 :=
  ⟨2, 94, by norm_num, by norm_num, by norm_num⟩
private theorem exists_98 (hx : ¬ Nat.Prime (6 * 98 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 98 :=
  ⟨0, 97, by norm_num, by norm_num, by norm_num⟩
private theorem exists_99 (hx : ¬ Nat.Prime (6 * 99 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 99 :=
  ⟨0, 98, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100 (hx : ¬ Nat.Prime (6 * 100 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 100 :=
  (hx (by norm_num)).elim
private theorem exists_101 (hx : ¬ Nat.Prime (6 * 101 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 101 :=
  (hx (by norm_num)).elim
private theorem exists_102 (hx : ¬ Nat.Prime (6 * 102 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 102 :=
  (hx (by norm_num)).elim
private theorem exists_103 (hx : ¬ Nat.Prime (6 * 103 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 103 :=
  (hx (by norm_num)).elim
private theorem exists_104 (hx : ¬ Nat.Prime (6 * 104 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 104 :=
  ⟨1, 102, by norm_num, by norm_num, by norm_num⟩
private theorem exists_105 (hx : ¬ Nat.Prime (6 * 105 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 105 :=
  (hx (by norm_num)).elim
private theorem exists_106 (hx : ¬ Nat.Prime (6 * 106 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 106 :=
  ⟨3, 102, by norm_num, by norm_num, by norm_num⟩
private theorem exists_107 (hx : ¬ Nat.Prime (6 * 107 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 107 :=
  (hx (by norm_num)).elim
private theorem exists_108 (hx : ¬ Nat.Prime (6 * 108 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 108 :=
  ⟨0, 107, by norm_num, by norm_num, by norm_num⟩
private theorem exists_109 (hx : ¬ Nat.Prime (6 * 109 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 109 :=
  ⟨0, 108, by norm_num, by norm_num, by norm_num⟩
private theorem exists_110 (hx : ¬ Nat.Prime (6 * 110 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 110 :=
  (hx (by norm_num)).elim
private theorem exists_111 (hx : ¬ Nat.Prime (6 * 111 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 111 :=
  ⟨1, 109, by norm_num, by norm_num, by norm_num⟩
private theorem exists_112 (hx : ¬ Nat.Prime (6 * 112 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 112 :=
  (hx (by norm_num)).elim
private theorem exists_113 (hx : ¬ Nat.Prime (6 * 113 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 113 :=
  ⟨0, 112, by norm_num, by norm_num, by norm_num⟩
private theorem exists_114 (hx : ¬ Nat.Prime (6 * 114 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 114 :=
  ⟨0, 113, by norm_num, by norm_num, by norm_num⟩
private theorem exists_115 (hx : ¬ Nat.Prime (6 * 115 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 115 :=
  (hx (by norm_num)).elim
private theorem exists_116 (hx : ¬ Nat.Prime (6 * 116 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 116 :=
  ⟨2, 113, by norm_num, by norm_num, by norm_num⟩
private theorem exists_117 (hx : ¬ Nat.Prime (6 * 117 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 117 :=
  ⟨0, 116, by norm_num, by norm_num, by norm_num⟩
private theorem exists_118 (hx : ¬ Nat.Prime (6 * 118 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 118 :=
  (hx (by norm_num)).elim
private theorem exists_119 (hx : ¬ Nat.Prime (6 * 119 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 119 :=
  ⟨2, 116, by norm_num, by norm_num, by norm_num⟩
private theorem exists_120 (hx : ¬ Nat.Prime (6 * 120 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 120 :=
  ⟨0, 119, by norm_num, by norm_num, by norm_num⟩
private theorem exists_121 (hx : ¬ Nat.Prime (6 * 121 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 121 :=
  (hx (by norm_num)).elim
private theorem exists_122 (hx : ¬ Nat.Prime (6 * 122 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 122 :=
  (hx (by norm_num)).elim
private theorem exists_123 (hx : ¬ Nat.Prime (6 * 123 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 123 :=
  (hx (by norm_num)).elim
private theorem exists_124 (hx : ¬ Nat.Prime (6 * 124 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 124 :=
  ⟨0, 123, by norm_num, by norm_num, by norm_num⟩
private theorem exists_125 (hx : ¬ Nat.Prime (6 * 125 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 125 :=
  (hx (by norm_num)).elim
private theorem exists_126 (hx : ¬ Nat.Prime (6 * 126 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 126 :=
  (hx (by norm_num)).elim
private theorem exists_127 (hx : ¬ Nat.Prime (6 * 127 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 127 :=
  ⟨0, 126, by norm_num, by norm_num, by norm_num⟩
private theorem exists_128 (hx : ¬ Nat.Prime (6 * 128 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 128 :=
  (hx (by norm_num)).elim
private theorem exists_129 (hx : ¬ Nat.Prime (6 * 129 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 129 :=
  ⟨0, 128, by norm_num, by norm_num, by norm_num⟩
private theorem exists_130 (hx : ¬ Nat.Prime (6 * 130 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 130 :=
  ⟨1, 128, by norm_num, by norm_num, by norm_num⟩
private theorem exists_131 (hx : ¬ Nat.Prime (6 * 131 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 131 :=
  (hx (by norm_num)).elim
private theorem exists_132 (hx : ¬ Nat.Prime (6 * 132 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 132 :=
  ⟨3, 128, by norm_num, by norm_num, by norm_num⟩
private theorem exists_133 (hx : ¬ Nat.Prime (6 * 133 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 133 :=
  ⟨0, 132, by norm_num, by norm_num, by norm_num⟩
private theorem exists_134 (hx : ¬ Nat.Prime (6 * 134 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 134 :=
  ⟨1, 132, by norm_num, by norm_num, by norm_num⟩
private theorem exists_135 (hx : ¬ Nat.Prime (6 * 135 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 135 :=
  (hx (by norm_num)).elim
private theorem exists_136 (hx : ¬ Nat.Prime (6 * 136 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 136 :=
  ⟨1, 134, by norm_num, by norm_num, by norm_num⟩
private theorem exists_137 (hx : ¬ Nat.Prime (6 * 137 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 137 :=
  (hx (by norm_num)).elim
private theorem exists_138 (hx : ¬ Nat.Prime (6 * 138 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 138 :=
  (hx (by norm_num)).elim
private theorem exists_139 (hx : ¬ Nat.Prime (6 * 139 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 139 :=
  ⟨1, 137, by norm_num, by norm_num, by norm_num⟩
private theorem exists_140 (hx : ¬ Nat.Prime (6 * 140 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 140 :=
  ⟨0, 139, by norm_num, by norm_num, by norm_num⟩
private theorem exists_141 (hx : ¬ Nat.Prime (6 * 141 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 141 :=
  ⟨1, 139, by norm_num, by norm_num, by norm_num⟩
private theorem exists_142 (hx : ¬ Nat.Prime (6 * 142 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 142 :=
  (hx (by norm_num)).elim
private theorem exists_143 (hx : ¬ Nat.Prime (6 * 143 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 143 :=
  (hx (by norm_num)).elim
private theorem exists_144 (hx : ¬ Nat.Prime (6 * 144 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 144 :=
  ⟨0, 143, by norm_num, by norm_num, by norm_num⟩
private theorem exists_145 (hx : ¬ Nat.Prime (6 * 145 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 145 :=
  ⟨1, 143, by norm_num, by norm_num, by norm_num⟩
private theorem exists_146 (hx : ¬ Nat.Prime (6 * 146 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 146 :=
  (hx (by norm_num)).elim
private theorem exists_147 (hx : ¬ Nat.Prime (6 * 147 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 147 :=
  (hx (by norm_num)).elim
private theorem exists_148 (hx : ¬ Nat.Prime (6 * 148 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 148 :=
  ⟨0, 147, by norm_num, by norm_num, by norm_num⟩
private theorem exists_149 (hx : ¬ Nat.Prime (6 * 149 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 149 :=
  ⟨1, 147, by norm_num, by norm_num, by norm_num⟩
private theorem exists_150 (hx : ¬ Nat.Prime (6 * 150 + 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = 150 :=
  ⟨2, 147, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_1_20 (k : ℕ) (hlo : 1 ≤ k) (hhi : k ≤ 20) (hx : ¬ Nat.Prime (6 * k + 1)) :
    ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = k := by
  interval_cases k
  · exact exists_1 hx
  · exact exists_2 hx
  · exact exists_3 hx
  · exact exists_4 hx
  · exact exists_5 hx
  · exact exists_6 hx
  · exact exists_7 hx
  · exact exists_8 hx
  · exact exists_9 hx
  · exact exists_10 hx
  · exact exists_11 hx
  · exact exists_12 hx
  · exact exists_13 hx
  · exact exists_14 hx
  · exact exists_15 hx
  · exact exists_16 hx
  · exact exists_17 hx
  · exact exists_18 hx
  · exact exists_19 hx
  · exact exists_20 hx
private theorem exists_block_21_40 (k : ℕ) (hlo : 21 ≤ k) (hhi : k ≤ 40) (hx : ¬ Nat.Prime (6 * k + 1)) :
    ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = k := by
  interval_cases k
  · exact exists_21 hx
  · exact exists_22 hx
  · exact exists_23 hx
  · exact exists_24 hx
  · exact exists_25 hx
  · exact exists_26 hx
  · exact exists_27 hx
  · exact exists_28 hx
  · exact exists_29 hx
  · exact exists_30 hx
  · exact exists_31 hx
  · exact exists_32 hx
  · exact exists_33 hx
  · exact exists_34 hx
  · exact exists_35 hx
  · exact exists_36 hx
  · exact exists_37 hx
  · exact exists_38 hx
  · exact exists_39 hx
  · exact exists_40 hx
private theorem exists_block_41_60 (k : ℕ) (hlo : 41 ≤ k) (hhi : k ≤ 60) (hx : ¬ Nat.Prime (6 * k + 1)) :
    ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = k := by
  interval_cases k
  · exact exists_41 hx
  · exact exists_42 hx
  · exact exists_43 hx
  · exact exists_44 hx
  · exact exists_45 hx
  · exact exists_46 hx
  · exact exists_47 hx
  · exact exists_48 hx
  · exact exists_49 hx
  · exact exists_50 hx
  · exact exists_51 hx
  · exact exists_52 hx
  · exact exists_53 hx
  · exact exists_54 hx
  · exact exists_55 hx
  · exact exists_56 hx
  · exact exists_57 hx
  · exact exists_58 hx
  · exact exists_59 hx
  · exact exists_60 hx
private theorem exists_block_61_80 (k : ℕ) (hlo : 61 ≤ k) (hhi : k ≤ 80) (hx : ¬ Nat.Prime (6 * k + 1)) :
    ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = k := by
  interval_cases k
  · exact exists_61 hx
  · exact exists_62 hx
  · exact exists_63 hx
  · exact exists_64 hx
  · exact exists_65 hx
  · exact exists_66 hx
  · exact exists_67 hx
  · exact exists_68 hx
  · exact exists_69 hx
  · exact exists_70 hx
  · exact exists_71 hx
  · exact exists_72 hx
  · exact exists_73 hx
  · exact exists_74 hx
  · exact exists_75 hx
  · exact exists_76 hx
  · exact exists_77 hx
  · exact exists_78 hx
  · exact exists_79 hx
  · exact exists_80 hx
private theorem exists_block_81_100 (k : ℕ) (hlo : 81 ≤ k) (hhi : k ≤ 100) (hx : ¬ Nat.Prime (6 * k + 1)) :
    ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = k := by
  interval_cases k
  · exact exists_81 hx
  · exact exists_82 hx
  · exact exists_83 hx
  · exact exists_84 hx
  · exact exists_85 hx
  · exact exists_86 hx
  · exact exists_87 hx
  · exact exists_88 hx
  · exact exists_89 hx
  · exact exists_90 hx
  · exact exists_91 hx
  · exact exists_92 hx
  · exact exists_93 hx
  · exact exists_94 hx
  · exact exists_95 hx
  · exact exists_96 hx
  · exact exists_97 hx
  · exact exists_98 hx
  · exact exists_99 hx
  · exact exists_100 hx
private theorem exists_block_101_120 (k : ℕ) (hlo : 101 ≤ k) (hhi : k ≤ 120) (hx : ¬ Nat.Prime (6 * k + 1)) :
    ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = k := by
  interval_cases k
  · exact exists_101 hx
  · exact exists_102 hx
  · exact exists_103 hx
  · exact exists_104 hx
  · exact exists_105 hx
  · exact exists_106 hx
  · exact exists_107 hx
  · exact exists_108 hx
  · exact exists_109 hx
  · exact exists_110 hx
  · exact exists_111 hx
  · exact exists_112 hx
  · exact exists_113 hx
  · exact exists_114 hx
  · exact exists_115 hx
  · exact exists_116 hx
  · exact exists_117 hx
  · exact exists_118 hx
  · exact exists_119 hx
  · exact exists_120 hx
private theorem exists_block_121_140 (k : ℕ) (hlo : 121 ≤ k) (hhi : k ≤ 140) (hx : ¬ Nat.Prime (6 * k + 1)) :
    ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = k := by
  interval_cases k
  · exact exists_121 hx
  · exact exists_122 hx
  · exact exists_123 hx
  · exact exists_124 hx
  · exact exists_125 hx
  · exact exists_126 hx
  · exact exists_127 hx
  · exact exists_128 hx
  · exact exists_129 hx
  · exact exists_130 hx
  · exact exists_131 hx
  · exact exists_132 hx
  · exact exists_133 hx
  · exact exists_134 hx
  · exact exists_135 hx
  · exact exists_136 hx
  · exact exists_137 hx
  · exact exists_138 hx
  · exact exists_139 hx
  · exact exists_140 hx
private theorem exists_block_141_150 (k : ℕ) (hlo : 141 ≤ k) (hhi : k ≤ 150) (hx : ¬ Nat.Prime (6 * k + 1)) :
    ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = k := by
  interval_cases k
  · exact exists_141 hx
  · exact exists_142 hx
  · exact exists_143 hx
  · exact exists_144 hx
  · exact exists_145 hx
  · exact exists_146 hx
  · exact exists_147 hx
  · exact exists_148 hx
  · exact exists_149 hx
  · exact exists_150 hx

private theorem exists_of_range (k : ℕ) (hn : 0 < k) (hN : k ≤ 150) (hx : ¬ Nat.Prime (6 * k + 1)) :
    ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = k := by
  rcases Nat.lt_or_ge k 21 with h21 | h21
  · exact exists_block_1_20 k (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h21) hx
  rcases Nat.lt_or_ge k 41 with h41 | h41
  · exact exists_block_21_40 k h21 (Nat.lt_succ_iff.mp h41) hx
  rcases Nat.lt_or_ge k 61 with h61 | h61
  · exact exists_block_41_60 k h41 (Nat.lt_succ_iff.mp h61) hx
  rcases Nat.lt_or_ge k 81 with h81 | h81
  · exact exists_block_61_80 k h61 (Nat.lt_succ_iff.mp h81) hx
  rcases Nat.lt_or_ge k 101 with h101 | h101
  · exact exists_block_81_100 k h81 (Nat.lt_succ_iff.mp h101) hx
  rcases Nat.lt_or_ge k 121 with h121 | h121
  · exact exists_block_101_120 k h101 (Nat.lt_succ_iff.mp h121) hx
  rcases Nat.lt_or_ge k 141 with h141 | h141
  · exact exists_block_121_140 k h121 (Nat.lt_succ_iff.mp h141) hx
  exact exists_block_141_150 k h141 hN hx

def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ 150 → ¬ Nat.Prime (6 * k + 1) → ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = k

def H2 : Prop :=
  ∀ k : ℕ, 150 < k → ¬ Nat.Prime (6 * k + 1) → ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = k

theorem H1_holds : H1 := by
  intro k hn hN hx
  exact exists_of_range k hn hN hx

theorem main : H1 → H2 → OMA.R_oeis_a152522_R1_H1_R1.H3 := by
  intro h1 h2 k hl hx
  rcases Nat.lt_or_ge 150 k with h | h
  · exact h2 k h hx
  · exact h1 k hl h hx

end OMA.R_oeis_a152522_R1_H1_R1_H3_R1
