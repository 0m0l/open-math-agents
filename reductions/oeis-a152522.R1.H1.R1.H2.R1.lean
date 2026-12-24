import OMAReductions.R_oeis_a152522_R1_H1_R1
import Mathlib

/-
  Every k with 1 ≤ k ≤ 150: if 6k-1 is composite, k = a + b with 6a+1, 6b+1 prime.
  The leftover is every k > 150.
-/

namespace OMA.R_oeis_a152522_R1_H1_R1_H2_R1

private theorem exists_1 (hx : ¬ Nat.Prime (6 * 1 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 1 :=
  (hx (by norm_num)).elim
private theorem exists_2 (hx : ¬ Nat.Prime (6 * 2 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 2 :=
  (hx (by norm_num)).elim
private theorem exists_3 (hx : ¬ Nat.Prime (6 * 3 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 3 :=
  (hx (by norm_num)).elim
private theorem exists_4 (hx : ¬ Nat.Prime (6 * 4 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 4 :=
  (hx (by norm_num)).elim
private theorem exists_5 (hx : ¬ Nat.Prime (6 * 5 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 5 :=
  (hx (by norm_num)).elim
private theorem exists_6 (hx : ¬ Nat.Prime (6 * 6 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 6 :=
  ⟨1, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_7 (hx : ¬ Nat.Prime (6 * 7 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 7 :=
  (hx (by norm_num)).elim
private theorem exists_8 (hx : ¬ Nat.Prime (6 * 8 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 8 :=
  (hx (by norm_num)).elim
private theorem exists_9 (hx : ¬ Nat.Prime (6 * 9 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 9 :=
  (hx (by norm_num)).elim
private theorem exists_10 (hx : ¬ Nat.Prime (6 * 10 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 10 :=
  (hx (by norm_num)).elim
private theorem exists_11 (hx : ¬ Nat.Prime (6 * 11 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 11 :=
  ⟨1, 10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_12 (hx : ¬ Nat.Prime (6 * 12 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 12 :=
  (hx (by norm_num)).elim
private theorem exists_13 (hx : ¬ Nat.Prime (6 * 13 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 13 :=
  ⟨1, 12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_14 (hx : ¬ Nat.Prime (6 * 14 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 14 :=
  (hx (by norm_num)).elim
private theorem exists_15 (hx : ¬ Nat.Prime (6 * 15 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 15 :=
  (hx (by norm_num)).elim
private theorem exists_16 (hx : ¬ Nat.Prime (6 * 16 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 16 :=
  ⟨3, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17 (hx : ¬ Nat.Prime (6 * 17 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 17 :=
  (hx (by norm_num)).elim
private theorem exists_18 (hx : ¬ Nat.Prime (6 * 18 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 18 :=
  (hx (by norm_num)).elim
private theorem exists_19 (hx : ¬ Nat.Prime (6 * 19 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 19 :=
  (hx (by norm_num)).elim
private theorem exists_20 (hx : ¬ Nat.Prime (6 * 20 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 20 :=
  ⟨2, 18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_21 (hx : ¬ Nat.Prime (6 * 21 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 21 :=
  ⟨3, 18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_22 (hx : ¬ Nat.Prime (6 * 22 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 22 :=
  (hx (by norm_num)).elim
private theorem exists_23 (hx : ¬ Nat.Prime (6 * 23 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 23 :=
  (hx (by norm_num)).elim
private theorem exists_24 (hx : ¬ Nat.Prime (6 * 24 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 24 :=
  ⟨1, 23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_25 (hx : ¬ Nat.Prime (6 * 25 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 25 :=
  (hx (by norm_num)).elim
private theorem exists_26 (hx : ¬ Nat.Prime (6 * 26 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 26 :=
  ⟨1, 25, by norm_num, by norm_num, by norm_num⟩
private theorem exists_27 (hx : ¬ Nat.Prime (6 * 27 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 27 :=
  ⟨1, 26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_28 (hx : ¬ Nat.Prime (6 * 28 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 28 :=
  (hx (by norm_num)).elim
private theorem exists_29 (hx : ¬ Nat.Prime (6 * 29 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 29 :=
  (hx (by norm_num)).elim
private theorem exists_30 (hx : ¬ Nat.Prime (6 * 30 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 30 :=
  (hx (by norm_num)).elim
private theorem exists_31 (hx : ¬ Nat.Prime (6 * 31 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 31 :=
  ⟨1, 30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_32 (hx : ¬ Nat.Prime (6 * 32 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 32 :=
  (hx (by norm_num)).elim
private theorem exists_33 (hx : ¬ Nat.Prime (6 * 33 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 33 :=
  (hx (by norm_num)).elim
private theorem exists_34 (hx : ¬ Nat.Prime (6 * 34 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 34 :=
  ⟨1, 33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_35 (hx : ¬ Nat.Prime (6 * 35 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 35 :=
  ⟨2, 33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_36 (hx : ¬ Nat.Prime (6 * 36 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 36 :=
  ⟨1, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_37 (hx : ¬ Nat.Prime (6 * 37 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 37 :=
  ⟨2, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_38 (hx : ¬ Nat.Prime (6 * 38 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 38 :=
  (hx (by norm_num)).elim
private theorem exists_39 (hx : ¬ Nat.Prime (6 * 39 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 39 :=
  (hx (by norm_num)).elim
private theorem exists_40 (hx : ¬ Nat.Prime (6 * 40 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 40 :=
  (hx (by norm_num)).elim
private theorem exists_41 (hx : ¬ Nat.Prime (6 * 41 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 41 :=
  ⟨1, 40, by norm_num, by norm_num, by norm_num⟩
private theorem exists_42 (hx : ¬ Nat.Prime (6 * 42 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 42 :=
  (hx (by norm_num)).elim
private theorem exists_43 (hx : ¬ Nat.Prime (6 * 43 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 43 :=
  (hx (by norm_num)).elim
private theorem exists_44 (hx : ¬ Nat.Prime (6 * 44 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 44 :=
  (hx (by norm_num)).elim
private theorem exists_45 (hx : ¬ Nat.Prime (6 * 45 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 45 :=
  (hx (by norm_num)).elim
private theorem exists_46 (hx : ¬ Nat.Prime (6 * 46 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 46 :=
  ⟨1, 45, by norm_num, by norm_num, by norm_num⟩
private theorem exists_47 (hx : ¬ Nat.Prime (6 * 47 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 47 :=
  (hx (by norm_num)).elim
private theorem exists_48 (hx : ¬ Nat.Prime (6 * 48 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 48 :=
  ⟨1, 47, by norm_num, by norm_num, by norm_num⟩
private theorem exists_49 (hx : ¬ Nat.Prime (6 * 49 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 49 :=
  (hx (by norm_num)).elim
private theorem exists_50 (hx : ¬ Nat.Prime (6 * 50 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 50 :=
  ⟨3, 47, by norm_num, by norm_num, by norm_num⟩
private theorem exists_51 (hx : ¬ Nat.Prime (6 * 51 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 51 :=
  ⟨5, 46, by norm_num, by norm_num, by norm_num⟩
private theorem exists_52 (hx : ¬ Nat.Prime (6 * 52 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 52 :=
  (hx (by norm_num)).elim
private theorem exists_53 (hx : ¬ Nat.Prime (6 * 53 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 53 :=
  (hx (by norm_num)).elim
private theorem exists_54 (hx : ¬ Nat.Prime (6 * 54 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 54 :=
  ⟨2, 52, by norm_num, by norm_num, by norm_num⟩
private theorem exists_55 (hx : ¬ Nat.Prime (6 * 55 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 55 :=
  ⟨3, 52, by norm_num, by norm_num, by norm_num⟩
private theorem exists_56 (hx : ¬ Nat.Prime (6 * 56 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 56 :=
  ⟨1, 55, by norm_num, by norm_num, by norm_num⟩
private theorem exists_57 (hx : ¬ Nat.Prime (6 * 57 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 57 :=
  ⟨1, 56, by norm_num, by norm_num, by norm_num⟩
private theorem exists_58 (hx : ¬ Nat.Prime (6 * 58 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 58 :=
  (hx (by norm_num)).elim
private theorem exists_59 (hx : ¬ Nat.Prime (6 * 59 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 59 :=
  (hx (by norm_num)).elim
private theorem exists_60 (hx : ¬ Nat.Prime (6 * 60 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 60 :=
  (hx (by norm_num)).elim
private theorem exists_61 (hx : ¬ Nat.Prime (6 * 61 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 61 :=
  ⟨3, 58, by norm_num, by norm_num, by norm_num⟩
private theorem exists_62 (hx : ¬ Nat.Prime (6 * 62 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 62 :=
  ⟨1, 61, by norm_num, by norm_num, by norm_num⟩
private theorem exists_63 (hx : ¬ Nat.Prime (6 * 63 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 63 :=
  ⟨1, 62, by norm_num, by norm_num, by norm_num⟩
private theorem exists_64 (hx : ¬ Nat.Prime (6 * 64 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 64 :=
  (hx (by norm_num)).elim
private theorem exists_65 (hx : ¬ Nat.Prime (6 * 65 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 65 :=
  (hx (by norm_num)).elim
private theorem exists_66 (hx : ¬ Nat.Prime (6 * 66 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 66 :=
  ⟨3, 63, by norm_num, by norm_num, by norm_num⟩
private theorem exists_67 (hx : ¬ Nat.Prime (6 * 67 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 67 :=
  (hx (by norm_num)).elim
private theorem exists_68 (hx : ¬ Nat.Prime (6 * 68 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 68 :=
  ⟨2, 66, by norm_num, by norm_num, by norm_num⟩
private theorem exists_69 (hx : ¬ Nat.Prime (6 * 69 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 69 :=
  ⟨1, 68, by norm_num, by norm_num, by norm_num⟩
private theorem exists_70 (hx : ¬ Nat.Prime (6 * 70 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 70 :=
  (hx (by norm_num)).elim
private theorem exists_71 (hx : ¬ Nat.Prime (6 * 71 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 71 :=
  ⟨1, 70, by norm_num, by norm_num, by norm_num⟩
private theorem exists_72 (hx : ¬ Nat.Prime (6 * 72 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 72 :=
  (hx (by norm_num)).elim
private theorem exists_73 (hx : ¬ Nat.Prime (6 * 73 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 73 :=
  ⟨1, 72, by norm_num, by norm_num, by norm_num⟩
private theorem exists_74 (hx : ¬ Nat.Prime (6 * 74 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 74 :=
  (hx (by norm_num)).elim
private theorem exists_75 (hx : ¬ Nat.Prime (6 * 75 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 75 :=
  (hx (by norm_num)).elim
private theorem exists_76 (hx : ¬ Nat.Prime (6 * 76 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 76 :=
  ⟨3, 73, by norm_num, by norm_num, by norm_num⟩
private theorem exists_77 (hx : ¬ Nat.Prime (6 * 77 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 77 :=
  (hx (by norm_num)).elim
private theorem exists_78 (hx : ¬ Nat.Prime (6 * 78 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 78 :=
  (hx (by norm_num)).elim
private theorem exists_79 (hx : ¬ Nat.Prime (6 * 79 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 79 :=
  ⟨2, 77, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80 (hx : ¬ Nat.Prime (6 * 80 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 80 :=
  (hx (by norm_num)).elim
private theorem exists_81 (hx : ¬ Nat.Prime (6 * 81 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 81 :=
  ⟨5, 76, by norm_num, by norm_num, by norm_num⟩
private theorem exists_82 (hx : ¬ Nat.Prime (6 * 82 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 82 :=
  (hx (by norm_num)).elim
private theorem exists_83 (hx : ¬ Nat.Prime (6 * 83 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 83 :=
  ⟨2, 81, by norm_num, by norm_num, by norm_num⟩
private theorem exists_84 (hx : ¬ Nat.Prime (6 * 84 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 84 :=
  (hx (by norm_num)).elim
private theorem exists_85 (hx : ¬ Nat.Prime (6 * 85 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 85 :=
  (hx (by norm_num)).elim
private theorem exists_86 (hx : ¬ Nat.Prime (6 * 86 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 86 :=
  ⟨3, 83, by norm_num, by norm_num, by norm_num⟩
private theorem exists_87 (hx : ¬ Nat.Prime (6 * 87 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 87 :=
  (hx (by norm_num)).elim
private theorem exists_88 (hx : ¬ Nat.Prime (6 * 88 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 88 :=
  ⟨1, 87, by norm_num, by norm_num, by norm_num⟩
private theorem exists_89 (hx : ¬ Nat.Prime (6 * 89 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 89 :=
  ⟨2, 87, by norm_num, by norm_num, by norm_num⟩
private theorem exists_90 (hx : ¬ Nat.Prime (6 * 90 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 90 :=
  ⟨3, 87, by norm_num, by norm_num, by norm_num⟩
private theorem exists_91 (hx : ¬ Nat.Prime (6 * 91 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 91 :=
  ⟨1, 90, by norm_num, by norm_num, by norm_num⟩
private theorem exists_92 (hx : ¬ Nat.Prime (6 * 92 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 92 :=
  ⟨1, 91, by norm_num, by norm_num, by norm_num⟩
private theorem exists_93 (hx : ¬ Nat.Prime (6 * 93 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 93 :=
  (hx (by norm_num)).elim
private theorem exists_94 (hx : ¬ Nat.Prime (6 * 94 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 94 :=
  (hx (by norm_num)).elim
private theorem exists_95 (hx : ¬ Nat.Prime (6 * 95 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 95 :=
  (hx (by norm_num)).elim
private theorem exists_96 (hx : ¬ Nat.Prime (6 * 96 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 96 :=
  ⟨1, 95, by norm_num, by norm_num, by norm_num⟩
private theorem exists_97 (hx : ¬ Nat.Prime (6 * 97 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 97 :=
  ⟨1, 96, by norm_num, by norm_num, by norm_num⟩
private theorem exists_98 (hx : ¬ Nat.Prime (6 * 98 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 98 :=
  (hx (by norm_num)).elim
private theorem exists_99 (hx : ¬ Nat.Prime (6 * 99 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 99 :=
  (hx (by norm_num)).elim
private theorem exists_100 (hx : ¬ Nat.Prime (6 * 100 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 100 :=
  (hx (by norm_num)).elim
private theorem exists_101 (hx : ¬ Nat.Prime (6 * 101 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 101 :=
  ⟨1, 100, by norm_num, by norm_num, by norm_num⟩
private theorem exists_102 (hx : ¬ Nat.Prime (6 * 102 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 102 :=
  ⟨1, 101, by norm_num, by norm_num, by norm_num⟩
private theorem exists_103 (hx : ¬ Nat.Prime (6 * 103 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 103 :=
  (hx (by norm_num)).elim
private theorem exists_104 (hx : ¬ Nat.Prime (6 * 104 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 104 :=
  ⟨1, 103, by norm_num, by norm_num, by norm_num⟩
private theorem exists_105 (hx : ¬ Nat.Prime (6 * 105 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 105 :=
  ⟨2, 103, by norm_num, by norm_num, by norm_num⟩
private theorem exists_106 (hx : ¬ Nat.Prime (6 * 106 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 106 :=
  ⟨1, 105, by norm_num, by norm_num, by norm_num⟩
private theorem exists_107 (hx : ¬ Nat.Prime (6 * 107 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 107 :=
  (hx (by norm_num)).elim
private theorem exists_108 (hx : ¬ Nat.Prime (6 * 108 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 108 :=
  (hx (by norm_num)).elim
private theorem exists_109 (hx : ¬ Nat.Prime (6 * 109 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 109 :=
  (hx (by norm_num)).elim
private theorem exists_110 (hx : ¬ Nat.Prime (6 * 110 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 110 :=
  (hx (by norm_num)).elim
private theorem exists_111 (hx : ¬ Nat.Prime (6 * 111 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 111 :=
  ⟨1, 110, by norm_num, by norm_num, by norm_num⟩
private theorem exists_112 (hx : ¬ Nat.Prime (6 * 112 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 112 :=
  ⟨2, 110, by norm_num, by norm_num, by norm_num⟩
private theorem exists_113 (hx : ¬ Nat.Prime (6 * 113 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 113 :=
  (hx (by norm_num)).elim
private theorem exists_114 (hx : ¬ Nat.Prime (6 * 114 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 114 :=
  (hx (by norm_num)).elim
private theorem exists_115 (hx : ¬ Nat.Prime (6 * 115 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 115 :=
  ⟨3, 112, by norm_num, by norm_num, by norm_num⟩
private theorem exists_116 (hx : ¬ Nat.Prime (6 * 116 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 116 :=
  ⟨1, 115, by norm_num, by norm_num, by norm_num⟩
private theorem exists_117 (hx : ¬ Nat.Prime (6 * 117 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 117 :=
  (hx (by norm_num)).elim
private theorem exists_118 (hx : ¬ Nat.Prime (6 * 118 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 118 :=
  ⟨3, 115, by norm_num, by norm_num, by norm_num⟩
private theorem exists_119 (hx : ¬ Nat.Prime (6 * 119 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 119 :=
  ⟨1, 118, by norm_num, by norm_num, by norm_num⟩
private theorem exists_120 (hx : ¬ Nat.Prime (6 * 120 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 120 :=
  (hx (by norm_num)).elim
private theorem exists_121 (hx : ¬ Nat.Prime (6 * 121 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 121 :=
  ⟨3, 118, by norm_num, by norm_num, by norm_num⟩
private theorem exists_122 (hx : ¬ Nat.Prime (6 * 122 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 122 :=
  ⟨1, 121, by norm_num, by norm_num, by norm_num⟩
private theorem exists_123 (hx : ¬ Nat.Prime (6 * 123 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 123 :=
  ⟨1, 122, by norm_num, by norm_num, by norm_num⟩
private theorem exists_124 (hx : ¬ Nat.Prime (6 * 124 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 124 :=
  (hx (by norm_num)).elim
private theorem exists_125 (hx : ¬ Nat.Prime (6 * 125 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 125 :=
  ⟨2, 123, by norm_num, by norm_num, by norm_num⟩
private theorem exists_126 (hx : ¬ Nat.Prime (6 * 126 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 126 :=
  ⟨1, 125, by norm_num, by norm_num, by norm_num⟩
private theorem exists_127 (hx : ¬ Nat.Prime (6 * 127 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 127 :=
  (hx (by norm_num)).elim
private theorem exists_128 (hx : ¬ Nat.Prime (6 * 128 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 128 :=
  ⟨2, 126, by norm_num, by norm_num, by norm_num⟩
private theorem exists_129 (hx : ¬ Nat.Prime (6 * 129 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 129 :=
  (hx (by norm_num)).elim
private theorem exists_130 (hx : ¬ Nat.Prime (6 * 130 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 130 :=
  ⟨2, 128, by norm_num, by norm_num, by norm_num⟩
private theorem exists_131 (hx : ¬ Nat.Prime (6 * 131 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 131 :=
  ⟨3, 128, by norm_num, by norm_num, by norm_num⟩
private theorem exists_132 (hx : ¬ Nat.Prime (6 * 132 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 132 :=
  ⟨1, 131, by norm_num, by norm_num, by norm_num⟩
private theorem exists_133 (hx : ¬ Nat.Prime (6 * 133 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 133 :=
  (hx (by norm_num)).elim
private theorem exists_134 (hx : ¬ Nat.Prime (6 * 134 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 134 :=
  ⟨3, 131, by norm_num, by norm_num, by norm_num⟩
private theorem exists_135 (hx : ¬ Nat.Prime (6 * 135 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 135 :=
  (hx (by norm_num)).elim
private theorem exists_136 (hx : ¬ Nat.Prime (6 * 136 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 136 :=
  ⟨1, 135, by norm_num, by norm_num, by norm_num⟩
private theorem exists_137 (hx : ¬ Nat.Prime (6 * 137 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 137 :=
  (hx (by norm_num)).elim
private theorem exists_138 (hx : ¬ Nat.Prime (6 * 138 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 138 :=
  (hx (by norm_num)).elim
private theorem exists_139 (hx : ¬ Nat.Prime (6 * 139 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 139 :=
  ⟨1, 138, by norm_num, by norm_num, by norm_num⟩
private theorem exists_140 (hx : ¬ Nat.Prime (6 * 140 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 140 :=
  (hx (by norm_num)).elim
private theorem exists_141 (hx : ¬ Nat.Prime (6 * 141 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 141 :=
  ⟨3, 138, by norm_num, by norm_num, by norm_num⟩
private theorem exists_142 (hx : ¬ Nat.Prime (6 * 142 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 142 :=
  ⟨5, 137, by norm_num, by norm_num, by norm_num⟩
private theorem exists_143 (hx : ¬ Nat.Prime (6 * 143 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 143 :=
  (hx (by norm_num)).elim
private theorem exists_144 (hx : ¬ Nat.Prime (6 * 144 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 144 :=
  (hx (by norm_num)).elim
private theorem exists_145 (hx : ¬ Nat.Prime (6 * 145 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 145 :=
  ⟨2, 143, by norm_num, by norm_num, by norm_num⟩
private theorem exists_146 (hx : ¬ Nat.Prime (6 * 146 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 146 :=
  ⟨3, 143, by norm_num, by norm_num, by norm_num⟩
private theorem exists_147 (hx : ¬ Nat.Prime (6 * 147 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 147 :=
  (hx (by norm_num)).elim
private theorem exists_148 (hx : ¬ Nat.Prime (6 * 148 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 148 :=
  (hx (by norm_num)).elim
private theorem exists_149 (hx : ¬ Nat.Prime (6 * 149 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 149 :=
  ⟨2, 147, by norm_num, by norm_num, by norm_num⟩
private theorem exists_150 (hx : ¬ Nat.Prime (6 * 150 - 1)) : ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = 150 :=
  ⟨3, 147, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_1_20 (k : ℕ) (hlo : 1 ≤ k) (hhi : k ≤ 20) (hx : ¬ Nat.Prime (6 * k - 1)) :
    ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = k := by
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
private theorem exists_block_21_40 (k : ℕ) (hlo : 21 ≤ k) (hhi : k ≤ 40) (hx : ¬ Nat.Prime (6 * k - 1)) :
    ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = k := by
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
private theorem exists_block_41_60 (k : ℕ) (hlo : 41 ≤ k) (hhi : k ≤ 60) (hx : ¬ Nat.Prime (6 * k - 1)) :
    ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = k := by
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
private theorem exists_block_61_80 (k : ℕ) (hlo : 61 ≤ k) (hhi : k ≤ 80) (hx : ¬ Nat.Prime (6 * k - 1)) :
    ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = k := by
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
private theorem exists_block_81_100 (k : ℕ) (hlo : 81 ≤ k) (hhi : k ≤ 100) (hx : ¬ Nat.Prime (6 * k - 1)) :
    ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = k := by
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
private theorem exists_block_101_120 (k : ℕ) (hlo : 101 ≤ k) (hhi : k ≤ 120) (hx : ¬ Nat.Prime (6 * k - 1)) :
    ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = k := by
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
private theorem exists_block_121_140 (k : ℕ) (hlo : 121 ≤ k) (hhi : k ≤ 140) (hx : ¬ Nat.Prime (6 * k - 1)) :
    ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = k := by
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
private theorem exists_block_141_150 (k : ℕ) (hlo : 141 ≤ k) (hhi : k ≤ 150) (hx : ¬ Nat.Prime (6 * k - 1)) :
    ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = k := by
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

private theorem exists_of_range (k : ℕ) (hn : 0 < k) (hN : k ≤ 150) (hx : ¬ Nat.Prime (6 * k - 1)) :
    ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = k := by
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
  ∀ k : ℕ, 1 ≤ k → k ≤ 150 → ¬ Nat.Prime (6 * k - 1) → ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = k

def H2 : Prop :=
  ∀ k : ℕ, 150 < k → ¬ Nat.Prime (6 * k - 1) → ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = k

theorem H1_holds : H1 := by
  intro k hn hN hx
  exact exists_of_range k hn hN hx

theorem main : H1 → H2 → OMA.R_oeis_a152522_R1_H1_R1.H2 := by
  intro h1 h2 k hl hx
  rcases Nat.lt_or_ge 150 k with h | h
  · exact h2 k h hx
  · exact h1 k hl h hx

end OMA.R_oeis_a152522_R1_H1_R1_H2_R1
