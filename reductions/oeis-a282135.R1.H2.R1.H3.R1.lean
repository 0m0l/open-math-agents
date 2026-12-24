import OMAReductions.R_oeis_a282135_R1_H2_R1
import Mathlib

/-
  Every k with 1 ≤ k ≤ 200 and 3*k+2, 6*k+1 composite has a < b, a+b+1 = k with 6*a+5, 6*b+5 prime.
  The leftover is every k > 200.
-/

namespace OMA.R_oeis_a282135_R1_H2_R1_H3_R1

private theorem exists_1 (h1 : ¬ (3 * 1 + 2).Prime) (_ : ¬ (6 * 1 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 1 :=
  absurd (by norm_num) h1
private theorem exists_2 (_ : ¬ (3 * 2 + 2).Prime) (h2 : ¬ (6 * 2 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 2 :=
  absurd (by norm_num) h2
private theorem exists_3 (h1 : ¬ (3 * 3 + 2).Prime) (_ : ¬ (6 * 3 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 3 :=
  absurd (by norm_num) h1
private theorem exists_4 (_ : ¬ (3 * 4 + 2).Prime) (_ : ¬ (6 * 4 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 4 :=
  ⟨0, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5 (h1 : ¬ (3 * 5 + 2).Prime) (_ : ¬ (6 * 5 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 5 :=
  absurd (by norm_num) h1
private theorem exists_6 (_ : ¬ (3 * 6 + 2).Prime) (h2 : ¬ (6 * 6 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 6 :=
  absurd (by norm_num) h2
private theorem exists_7 (h1 : ¬ (3 * 7 + 2).Prime) (_ : ¬ (6 * 7 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 7 :=
  absurd (by norm_num) h1
private theorem exists_8 (_ : ¬ (3 * 8 + 2).Prime) (_ : ¬ (6 * 8 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 8 :=
  ⟨0, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9 (h1 : ¬ (3 * 9 + 2).Prime) (_ : ¬ (6 * 9 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 9 :=
  absurd (by norm_num) h1
private theorem exists_10 (_ : ¬ (3 * 10 + 2).Prime) (h2 : ¬ (6 * 10 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 10 :=
  absurd (by norm_num) h2
private theorem exists_11 (_ : ¬ (3 * 11 + 2).Prime) (h2 : ¬ (6 * 11 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 11 :=
  absurd (by norm_num) h2
private theorem exists_12 (_ : ¬ (3 * 12 + 2).Prime) (h2 : ¬ (6 * 12 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 12 :=
  absurd (by norm_num) h2
private theorem exists_13 (h1 : ¬ (3 * 13 + 2).Prime) (_ : ¬ (6 * 13 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 13 :=
  absurd (by norm_num) h1
private theorem exists_14 (_ : ¬ (3 * 14 + 2).Prime) (_ : ¬ (6 * 14 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 14 :=
  ⟨0, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_15 (h1 : ¬ (3 * 15 + 2).Prime) (_ : ¬ (6 * 15 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 15 :=
  absurd (by norm_num) h1
private theorem exists_16 (_ : ¬ (3 * 16 + 2).Prime) (h2 : ¬ (6 * 16 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 16 :=
  absurd (by norm_num) h2
private theorem exists_17 (h1 : ¬ (3 * 17 + 2).Prime) (_ : ¬ (6 * 17 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 17 :=
  absurd (by norm_num) h1
private theorem exists_18 (_ : ¬ (3 * 18 + 2).Prime) (h2 : ¬ (6 * 18 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 18 :=
  absurd (by norm_num) h2
private theorem exists_19 (h1 : ¬ (3 * 19 + 2).Prime) (_ : ¬ (6 * 19 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 19 :=
  absurd (by norm_num) h1
private theorem exists_20 (_ : ¬ (3 * 20 + 2).Prime) (_ : ¬ (6 * 20 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 20 :=
  ⟨1, 18, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_21 (_ : ¬ (3 * 21 + 2).Prime) (h2 : ¬ (6 * 21 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 21 :=
  absurd (by norm_num) h2
private theorem exists_22 (_ : ¬ (3 * 22 + 2).Prime) (_ : ¬ (6 * 22 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 22 :=
  ⟨0, 21, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_23 (h1 : ¬ (3 * 23 + 2).Prime) (_ : ¬ (6 * 23 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 23 :=
  absurd (by norm_num) h1
private theorem exists_24 (_ : ¬ (3 * 24 + 2).Prime) (_ : ¬ (6 * 24 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 24 :=
  ⟨1, 22, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_25 (_ : ¬ (3 * 25 + 2).Prime) (h2 : ¬ (6 * 25 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 25 :=
  absurd (by norm_num) h2
private theorem exists_26 (_ : ¬ (3 * 26 + 2).Prime) (h2 : ¬ (6 * 26 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 26 :=
  absurd (by norm_num) h2
private theorem exists_27 (h1 : ¬ (3 * 27 + 2).Prime) (_ : ¬ (6 * 27 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 27 :=
  absurd (by norm_num) h1
private theorem exists_28 (_ : ¬ (3 * 28 + 2).Prime) (_ : ¬ (6 * 28 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 28 :=
  ⟨0, 27, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_29 (h1 : ¬ (3 * 29 + 2).Prime) (_ : ¬ (6 * 29 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 29 :=
  absurd (by norm_num) h1
private theorem exists_30 (_ : ¬ (3 * 30 + 2).Prime) (h2 : ¬ (6 * 30 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 30 :=
  absurd (by norm_num) h2
private theorem exists_31 (_ : ¬ (3 * 31 + 2).Prime) (_ : ¬ (6 * 31 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 31 :=
  ⟨1, 29, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_32 (_ : ¬ (3 * 32 + 2).Prime) (h2 : ¬ (6 * 32 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 32 :=
  absurd (by norm_num) h2
private theorem exists_33 (h1 : ¬ (3 * 33 + 2).Prime) (_ : ¬ (6 * 33 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 33 :=
  absurd (by norm_num) h1
private theorem exists_34 (_ : ¬ (3 * 34 + 2).Prime) (_ : ¬ (6 * 34 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 34 :=
  ⟨1, 32, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_35 (h1 : ¬ (3 * 35 + 2).Prime) (_ : ¬ (6 * 35 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 35 :=
  absurd (by norm_num) h1
private theorem exists_36 (_ : ¬ (3 * 36 + 2).Prime) (_ : ¬ (6 * 36 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 36 :=
  ⟨3, 32, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_37 (h1 : ¬ (3 * 37 + 2).Prime) (_ : ¬ (6 * 37 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 37 :=
  absurd (by norm_num) h1
private theorem exists_38 (_ : ¬ (3 * 38 + 2).Prime) (h2 : ¬ (6 * 38 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 38 :=
  absurd (by norm_num) h2
private theorem exists_39 (_ : ¬ (3 * 39 + 2).Prime) (_ : ¬ (6 * 39 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 39 :=
  ⟨0, 38, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40 (_ : ¬ (3 * 40 + 2).Prime) (h2 : ¬ (6 * 40 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 40 :=
  absurd (by norm_num) h2
private theorem exists_41 (_ : ¬ (3 * 41 + 2).Prime) (_ : ¬ (6 * 41 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 41 :=
  ⟨1, 39, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_42 (_ : ¬ (3 * 42 + 2).Prime) (_ : ¬ (6 * 42 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 42 :=
  ⟨0, 41, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_43 (h1 : ¬ (3 * 43 + 2).Prime) (_ : ¬ (6 * 43 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 43 :=
  absurd (by norm_num) h1
private theorem exists_44 (_ : ¬ (3 * 44 + 2).Prime) (_ : ¬ (6 * 44 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 44 :=
  ⟨0, 43, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_45 (h1 : ¬ (3 * 45 + 2).Prime) (_ : ¬ (6 * 45 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 45 :=
  absurd (by norm_num) h1
private theorem exists_46 (_ : ¬ (3 * 46 + 2).Prime) (h2 : ¬ (6 * 46 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 46 :=
  absurd (by norm_num) h2
private theorem exists_47 (_ : ¬ (3 * 47 + 2).Prime) (h2 : ¬ (6 * 47 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 47 :=
  absurd (by norm_num) h2
private theorem exists_48 (_ : ¬ (3 * 48 + 2).Prime) (_ : ¬ (6 * 48 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 48 :=
  ⟨1, 46, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_49 (h1 : ¬ (3 * 49 + 2).Prime) (_ : ¬ (6 * 49 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 49 :=
  absurd (by norm_num) h1
private theorem exists_50 (_ : ¬ (3 * 50 + 2).Prime) (_ : ¬ (6 * 50 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 50 :=
  ⟨1, 48, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_51 (_ : ¬ (3 * 51 + 2).Prime) (h2 : ¬ (6 * 51 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 51 :=
  absurd (by norm_num) h2
private theorem exists_52 (_ : ¬ (3 * 52 + 2).Prime) (h2 : ¬ (6 * 52 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 52 :=
  absurd (by norm_num) h2
private theorem exists_53 (_ : ¬ (3 * 53 + 2).Prime) (_ : ¬ (6 * 53 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 53 :=
  ⟨0, 52, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_54 (_ : ¬ (3 * 54 + 2).Prime) (_ : ¬ (6 * 54 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 54 :=
  ⟨1, 52, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_55 (h1 : ¬ (3 * 55 + 2).Prime) (_ : ¬ (6 * 55 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 55 :=
  absurd (by norm_num) h1
private theorem exists_56 (_ : ¬ (3 * 56 + 2).Prime) (h2 : ¬ (6 * 56 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 56 :=
  absurd (by norm_num) h2
private theorem exists_57 (h1 : ¬ (3 * 57 + 2).Prime) (_ : ¬ (6 * 57 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 57 :=
  absurd (by norm_num) h1
private theorem exists_58 (_ : ¬ (3 * 58 + 2).Prime) (h2 : ¬ (6 * 58 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 58 :=
  absurd (by norm_num) h2
private theorem exists_59 (h1 : ¬ (3 * 59 + 2).Prime) (_ : ¬ (6 * 59 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 59 :=
  absurd (by norm_num) h1
private theorem exists_60 (_ : ¬ (3 * 60 + 2).Prime) (_ : ¬ (6 * 60 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 60 :=
  ⟨0, 59, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_61 (_ : ¬ (3 * 61 + 2).Prime) (h2 : ¬ (6 * 61 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 61 :=
  absurd (by norm_num) h2
private theorem exists_62 (_ : ¬ (3 * 62 + 2).Prime) (h2 : ¬ (6 * 62 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 62 :=
  absurd (by norm_num) h2
private theorem exists_63 (h1 : ¬ (3 * 63 + 2).Prime) (_ : ¬ (6 * 63 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 63 :=
  absurd (by norm_num) h1
private theorem exists_64 (_ : ¬ (3 * 64 + 2).Prime) (_ : ¬ (6 * 64 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 64 :=
  ⟨0, 63, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65 (h1 : ¬ (3 * 65 + 2).Prime) (_ : ¬ (6 * 65 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 65 :=
  absurd (by norm_num) h1
private theorem exists_66 (_ : ¬ (3 * 66 + 2).Prime) (h2 : ¬ (6 * 66 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 66 :=
  absurd (by norm_num) h2
private theorem exists_67 (_ : ¬ (3 * 67 + 2).Prime) (_ : ¬ (6 * 67 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 67 :=
  ⟨0, 66, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_68 (_ : ¬ (3 * 68 + 2).Prime) (h2 : ¬ (6 * 68 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 68 :=
  absurd (by norm_num) h2
private theorem exists_69 (_ : ¬ (3 * 69 + 2).Prime) (_ : ¬ (6 * 69 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 69 :=
  ⟨2, 66, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_70 (_ : ¬ (3 * 70 + 2).Prime) (h2 : ¬ (6 * 70 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 70 :=
  absurd (by norm_num) h2
private theorem exists_71 (_ : ¬ (3 * 71 + 2).Prime) (_ : ¬ (6 * 71 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 71 :=
  ⟨1, 69, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_72 (_ : ¬ (3 * 72 + 2).Prime) (h2 : ¬ (6 * 72 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 72 :=
  absurd (by norm_num) h2
private theorem exists_73 (_ : ¬ (3 * 73 + 2).Prime) (h2 : ¬ (6 * 73 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 73 :=
  absurd (by norm_num) h2
private theorem exists_74 (_ : ¬ (3 * 74 + 2).Prime) (_ : ¬ (6 * 74 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 74 :=
  ⟨0, 73, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_75 (h1 : ¬ (3 * 75 + 2).Prime) (_ : ¬ (6 * 75 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 75 :=
  absurd (by norm_num) h1
private theorem exists_76 (_ : ¬ (3 * 76 + 2).Prime) (h2 : ¬ (6 * 76 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 76 :=
  absurd (by norm_num) h2
private theorem exists_77 (h1 : ¬ (3 * 77 + 2).Prime) (_ : ¬ (6 * 77 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 77 :=
  absurd (by norm_num) h1
private theorem exists_78 (_ : ¬ (3 * 78 + 2).Prime) (_ : ¬ (6 * 78 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 78 :=
  ⟨0, 77, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_79 (h1 : ¬ (3 * 79 + 2).Prime) (_ : ¬ (6 * 79 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 79 :=
  absurd (by norm_num) h1
private theorem exists_80 (_ : ¬ (3 * 80 + 2).Prime) (_ : ¬ (6 * 80 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 80 :=
  ⟨0, 79, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_81 (_ : ¬ (3 * 81 + 2).Prime) (h2 : ¬ (6 * 81 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 81 :=
  absurd (by norm_num) h2
private theorem exists_82 (_ : ¬ (3 * 82 + 2).Prime) (_ : ¬ (6 * 82 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 82 :=
  ⟨0, 81, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_83 (h1 : ¬ (3 * 83 + 2).Prime) (_ : ¬ (6 * 83 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 83 :=
  absurd (by norm_num) h1
private theorem exists_84 (_ : ¬ (3 * 84 + 2).Prime) (_ : ¬ (6 * 84 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 84 :=
  ⟨0, 83, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_85 (h1 : ¬ (3 * 85 + 2).Prime) (_ : ¬ (6 * 85 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 85 :=
  absurd (by norm_num) h1
private theorem exists_86 (_ : ¬ (3 * 86 + 2).Prime) (_ : ¬ (6 * 86 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 86 :=
  ⟨1, 84, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_87 (h1 : ¬ (3 * 87 + 2).Prime) (_ : ¬ (6 * 87 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 87 :=
  absurd (by norm_num) h1
private theorem exists_88 (_ : ¬ (3 * 88 + 2).Prime) (_ : ¬ (6 * 88 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 88 :=
  ⟨1, 86, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_89 (h1 : ¬ (3 * 89 + 2).Prime) (_ : ¬ (6 * 89 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 89 :=
  absurd (by norm_num) h1
private theorem exists_90 (_ : ¬ (3 * 90 + 2).Prime) (h2 : ¬ (6 * 90 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 90 :=
  absurd (by norm_num) h2
private theorem exists_91 (_ : ¬ (3 * 91 + 2).Prime) (h2 : ¬ (6 * 91 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 91 :=
  absurd (by norm_num) h2
private theorem exists_92 (_ : ¬ (3 * 92 + 2).Prime) (_ : ¬ (6 * 92 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 92 :=
  ⟨7, 84, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_93 (h1 : ¬ (3 * 93 + 2).Prime) (_ : ¬ (6 * 93 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 93 :=
  absurd (by norm_num) h1
private theorem exists_94 (_ : ¬ (3 * 94 + 2).Prime) (_ : ¬ (6 * 94 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 94 :=
  ⟨0, 93, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_95 (_ : ¬ (3 * 95 + 2).Prime) (h2 : ¬ (6 * 95 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 95 :=
  absurd (by norm_num) h2
private theorem exists_96 (_ : ¬ (3 * 96 + 2).Prime) (h2 : ¬ (6 * 96 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 96 :=
  absurd (by norm_num) h2
private theorem exists_97 (h1 : ¬ (3 * 97 + 2).Prime) (_ : ¬ (6 * 97 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 97 :=
  absurd (by norm_num) h1
private theorem exists_98 (_ : ¬ (3 * 98 + 2).Prime) (_ : ¬ (6 * 98 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 98 :=
  ⟨0, 97, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_99 (_ : ¬ (3 * 99 + 2).Prime) (_ : ¬ (6 * 99 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 99 :=
  ⟨0, 98, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100 (_ : ¬ (3 * 100 + 2).Prime) (h2 : ¬ (6 * 100 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 100 :=
  absurd (by norm_num) h2
private theorem exists_101 (_ : ¬ (3 * 101 + 2).Prime) (h2 : ¬ (6 * 101 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 101 :=
  absurd (by norm_num) h2
private theorem exists_102 (_ : ¬ (3 * 102 + 2).Prime) (h2 : ¬ (6 * 102 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 102 :=
  absurd (by norm_num) h2
private theorem exists_103 (h1 : ¬ (3 * 103 + 2).Prime) (_ : ¬ (6 * 103 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 103 :=
  absurd (by norm_num) h1
private theorem exists_104 (_ : ¬ (3 * 104 + 2).Prime) (_ : ¬ (6 * 104 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 104 :=
  ⟨1, 102, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_105 (h1 : ¬ (3 * 105 + 2).Prime) (_ : ¬ (6 * 105 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 105 :=
  absurd (by norm_num) h1
private theorem exists_106 (_ : ¬ (3 * 106 + 2).Prime) (_ : ¬ (6 * 106 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 106 :=
  ⟨3, 102, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_107 (_ : ¬ (3 * 107 + 2).Prime) (h2 : ¬ (6 * 107 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 107 :=
  absurd (by norm_num) h2
private theorem exists_108 (_ : ¬ (3 * 108 + 2).Prime) (_ : ¬ (6 * 108 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 108 :=
  ⟨0, 107, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_109 (_ : ¬ (3 * 109 + 2).Prime) (_ : ¬ (6 * 109 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 109 :=
  ⟨0, 108, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_110 (_ : ¬ (3 * 110 + 2).Prime) (h2 : ¬ (6 * 110 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 110 :=
  absurd (by norm_num) h2
private theorem exists_111 (_ : ¬ (3 * 111 + 2).Prime) (_ : ¬ (6 * 111 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 111 :=
  ⟨1, 109, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_112 (_ : ¬ (3 * 112 + 2).Prime) (h2 : ¬ (6 * 112 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 112 :=
  absurd (by norm_num) h2
private theorem exists_113 (_ : ¬ (3 * 113 + 2).Prime) (_ : ¬ (6 * 113 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 113 :=
  ⟨0, 112, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_114 (_ : ¬ (3 * 114 + 2).Prime) (_ : ¬ (6 * 114 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 114 :=
  ⟨0, 113, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_115 (h1 : ¬ (3 * 115 + 2).Prime) (_ : ¬ (6 * 115 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 115 :=
  absurd (by norm_num) h1
private theorem exists_116 (_ : ¬ (3 * 116 + 2).Prime) (_ : ¬ (6 * 116 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 116 :=
  ⟨2, 113, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_117 (h1 : ¬ (3 * 117 + 2).Prime) (_ : ¬ (6 * 117 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 117 :=
  absurd (by norm_num) h1
private theorem exists_118 (_ : ¬ (3 * 118 + 2).Prime) (h2 : ¬ (6 * 118 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 118 :=
  absurd (by norm_num) h2
private theorem exists_119 (h1 : ¬ (3 * 119 + 2).Prime) (_ : ¬ (6 * 119 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 119 :=
  absurd (by norm_num) h1
private theorem exists_120 (_ : ¬ (3 * 120 + 2).Prime) (_ : ¬ (6 * 120 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 120 :=
  ⟨0, 119, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_121 (_ : ¬ (3 * 121 + 2).Prime) (h2 : ¬ (6 * 121 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 121 :=
  absurd (by norm_num) h2
private theorem exists_122 (_ : ¬ (3 * 122 + 2).Prime) (h2 : ¬ (6 * 122 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 122 :=
  absurd (by norm_num) h2
private theorem exists_123 (_ : ¬ (3 * 123 + 2).Prime) (h2 : ¬ (6 * 123 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 123 :=
  absurd (by norm_num) h2
private theorem exists_124 (_ : ¬ (3 * 124 + 2).Prime) (_ : ¬ (6 * 124 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 124 :=
  ⟨0, 123, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_125 (_ : ¬ (3 * 125 + 2).Prime) (h2 : ¬ (6 * 125 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 125 :=
  absurd (by norm_num) h2
private theorem exists_126 (_ : ¬ (3 * 126 + 2).Prime) (h2 : ¬ (6 * 126 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 126 :=
  absurd (by norm_num) h2
private theorem exists_127 (h1 : ¬ (3 * 127 + 2).Prime) (_ : ¬ (6 * 127 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 127 :=
  absurd (by norm_num) h1
private theorem exists_128 (_ : ¬ (3 * 128 + 2).Prime) (h2 : ¬ (6 * 128 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 128 :=
  absurd (by norm_num) h2
private theorem exists_129 (h1 : ¬ (3 * 129 + 2).Prime) (_ : ¬ (6 * 129 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 129 :=
  absurd (by norm_num) h1
private theorem exists_130 (_ : ¬ (3 * 130 + 2).Prime) (_ : ¬ (6 * 130 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 130 :=
  ⟨1, 128, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_131 (_ : ¬ (3 * 131 + 2).Prime) (h2 : ¬ (6 * 131 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 131 :=
  absurd (by norm_num) h2
private theorem exists_132 (_ : ¬ (3 * 132 + 2).Prime) (_ : ¬ (6 * 132 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 132 :=
  ⟨3, 128, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_133 (h1 : ¬ (3 * 133 + 2).Prime) (_ : ¬ (6 * 133 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 133 :=
  absurd (by norm_num) h1
private theorem exists_134 (_ : ¬ (3 * 134 + 2).Prime) (_ : ¬ (6 * 134 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 134 :=
  ⟨1, 132, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_135 (_ : ¬ (3 * 135 + 2).Prime) (h2 : ¬ (6 * 135 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 135 :=
  absurd (by norm_num) h2
private theorem exists_136 (_ : ¬ (3 * 136 + 2).Prime) (_ : ¬ (6 * 136 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 136 :=
  ⟨1, 134, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_137 (_ : ¬ (3 * 137 + 2).Prime) (h2 : ¬ (6 * 137 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 137 :=
  absurd (by norm_num) h2
private theorem exists_138 (_ : ¬ (3 * 138 + 2).Prime) (h2 : ¬ (6 * 138 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 138 :=
  absurd (by norm_num) h2
private theorem exists_139 (h1 : ¬ (3 * 139 + 2).Prime) (_ : ¬ (6 * 139 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 139 :=
  absurd (by norm_num) h1
private theorem exists_140 (_ : ¬ (3 * 140 + 2).Prime) (_ : ¬ (6 * 140 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 140 :=
  ⟨0, 139, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_141 (_ : ¬ (3 * 141 + 2).Prime) (_ : ¬ (6 * 141 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 141 :=
  ⟨1, 139, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_142 (_ : ¬ (3 * 142 + 2).Prime) (h2 : ¬ (6 * 142 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 142 :=
  absurd (by norm_num) h2
private theorem exists_143 (h1 : ¬ (3 * 143 + 2).Prime) (_ : ¬ (6 * 143 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 143 :=
  absurd (by norm_num) h1
private theorem exists_144 (_ : ¬ (3 * 144 + 2).Prime) (_ : ¬ (6 * 144 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 144 :=
  ⟨0, 143, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_145 (_ : ¬ (3 * 145 + 2).Prime) (_ : ¬ (6 * 145 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 145 :=
  ⟨1, 143, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_146 (_ : ¬ (3 * 146 + 2).Prime) (h2 : ¬ (6 * 146 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 146 :=
  absurd (by norm_num) h2
private theorem exists_147 (h1 : ¬ (3 * 147 + 2).Prime) (_ : ¬ (6 * 147 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 147 :=
  absurd (by norm_num) h1
private theorem exists_148 (_ : ¬ (3 * 148 + 2).Prime) (_ : ¬ (6 * 148 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 148 :=
  ⟨0, 147, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_149 (h1 : ¬ (3 * 149 + 2).Prime) (_ : ¬ (6 * 149 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 149 :=
  absurd (by norm_num) h1
private theorem exists_150 (_ : ¬ (3 * 150 + 2).Prime) (_ : ¬ (6 * 150 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 150 :=
  ⟨2, 147, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_151 (_ : ¬ (3 * 151 + 2).Prime) (h2 : ¬ (6 * 151 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 151 :=
  absurd (by norm_num) h2
private theorem exists_152 (_ : ¬ (3 * 152 + 2).Prime) (_ : ¬ (6 * 152 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 152 :=
  ⟨0, 151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_153 (h1 : ¬ (3 * 153 + 2).Prime) (_ : ¬ (6 * 153 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 153 :=
  absurd (by norm_num) h1
private theorem exists_154 (_ : ¬ (3 * 154 + 2).Prime) (_ : ¬ (6 * 154 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 154 :=
  ⟨2, 151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_155 (h1 : ¬ (3 * 155 + 2).Prime) (_ : ¬ (6 * 155 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 155 :=
  absurd (by norm_num) h1
private theorem exists_156 (_ : ¬ (3 * 156 + 2).Prime) (h2 : ¬ (6 * 156 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 156 :=
  absurd (by norm_num) h2
private theorem exists_157 (_ : ¬ (3 * 157 + 2).Prime) (_ : ¬ (6 * 157 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 157 :=
  ⟨0, 156, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_158 (_ : ¬ (3 * 158 + 2).Prime) (_ : ¬ (6 * 158 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 158 :=
  ⟨0, 157, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_159 (h1 : ¬ (3 * 159 + 2).Prime) (_ : ¬ (6 * 159 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 159 :=
  absurd (by norm_num) h1
private theorem exists_160 (_ : ¬ (3 * 160 + 2).Prime) (_ : ¬ (6 * 160 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 160 :=
  ⟨1, 158, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_161 (_ : ¬ (3 * 161 + 2).Prime) (h2 : ¬ (6 * 161 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 161 :=
  absurd (by norm_num) h2
private theorem exists_162 (_ : ¬ (3 * 162 + 2).Prime) (_ : ¬ (6 * 162 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 162 :=
  ⟨0, 161, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_163 (h1 : ¬ (3 * 163 + 2).Prime) (_ : ¬ (6 * 163 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 163 :=
  absurd (by norm_num) h1
private theorem exists_164 (_ : ¬ (3 * 164 + 2).Prime) (_ : ¬ (6 * 164 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 164 :=
  ⟨0, 163, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_165 (_ : ¬ (3 * 165 + 2).Prime) (h2 : ¬ (6 * 165 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 165 :=
  absurd (by norm_num) h2
private theorem exists_166 (_ : ¬ (3 * 166 + 2).Prime) (h2 : ¬ (6 * 166 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 166 :=
  absurd (by norm_num) h2
private theorem exists_167 (h1 : ¬ (3 * 167 + 2).Prime) (_ : ¬ (6 * 167 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 167 :=
  absurd (by norm_num) h1
private theorem exists_168 (_ : ¬ (3 * 168 + 2).Prime) (h2 : ¬ (6 * 168 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 168 :=
  absurd (by norm_num) h2
private theorem exists_169 (h1 : ¬ (3 * 169 + 2).Prime) (_ : ¬ (6 * 169 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 169 :=
  absurd (by norm_num) h1
private theorem exists_170 (_ : ¬ (3 * 170 + 2).Prime) (h2 : ¬ (6 * 170 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 170 :=
  absurd (by norm_num) h2
private theorem exists_171 (_ : ¬ (3 * 171 + 2).Prime) (_ : ¬ (6 * 171 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 171 :=
  ⟨1, 169, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_172 (_ : ¬ (3 * 172 + 2).Prime) (h2 : ¬ (6 * 172 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 172 :=
  absurd (by norm_num) h2
private theorem exists_173 (h1 : ¬ (3 * 173 + 2).Prime) (_ : ¬ (6 * 173 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 173 :=
  absurd (by norm_num) h1
private theorem exists_174 (_ : ¬ (3 * 174 + 2).Prime) (_ : ¬ (6 * 174 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 174 :=
  ⟨2, 171, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_175 (_ : ¬ (3 * 175 + 2).Prime) (h2 : ¬ (6 * 175 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 175 :=
  absurd (by norm_num) h2
private theorem exists_176 (_ : ¬ (3 * 176 + 2).Prime) (_ : ¬ (6 * 176 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 176 :=
  ⟨1, 174, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_177 (_ : ¬ (3 * 177 + 2).Prime) (h2 : ¬ (6 * 177 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 177 :=
  absurd (by norm_num) h2
private theorem exists_178 (_ : ¬ (3 * 178 + 2).Prime) (h2 : ¬ (6 * 178 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 178 :=
  absurd (by norm_num) h2
private theorem exists_179 (_ : ¬ (3 * 179 + 2).Prime) (_ : ¬ (6 * 179 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 179 :=
  ⟨2, 176, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_180 (_ : ¬ (3 * 180 + 2).Prime) (_ : ¬ (6 * 180 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 180 :=
  ⟨3, 176, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_181 (_ : ¬ (3 * 181 + 2).Prime) (h2 : ¬ (6 * 181 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 181 :=
  absurd (by norm_num) h2
private theorem exists_182 (_ : ¬ (3 * 182 + 2).Prime) (h2 : ¬ (6 * 182 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 182 :=
  absurd (by norm_num) h2
private theorem exists_183 (_ : ¬ (3 * 183 + 2).Prime) (_ : ¬ (6 * 183 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 183 :=
  ⟨0, 182, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_184 (_ : ¬ (3 * 184 + 2).Prime) (_ : ¬ (6 * 184 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 184 :=
  ⟨0, 183, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_185 (h1 : ¬ (3 * 185 + 2).Prime) (_ : ¬ (6 * 185 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 185 :=
  absurd (by norm_num) h1
private theorem exists_186 (_ : ¬ (3 * 186 + 2).Prime) (h2 : ¬ (6 * 186 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 186 :=
  absurd (by norm_num) h2
private theorem exists_187 (h1 : ¬ (3 * 187 + 2).Prime) (_ : ¬ (6 * 187 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 187 :=
  absurd (by norm_num) h1
private theorem exists_188 (_ : ¬ (3 * 188 + 2).Prime) (h2 : ¬ (6 * 188 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 188 :=
  absurd (by norm_num) h2
private theorem exists_189 (h1 : ¬ (3 * 189 + 2).Prime) (_ : ¬ (6 * 189 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 189 :=
  absurd (by norm_num) h1
private theorem exists_190 (_ : ¬ (3 * 190 + 2).Prime) (_ : ¬ (6 * 190 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 190 :=
  ⟨6, 183, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_191 (_ : ¬ (3 * 191 + 2).Prime) (_ : ¬ (6 * 191 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 191 :=
  ⟨6, 184, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_192 (_ : ¬ (3 * 192 + 2).Prime) (h2 : ¬ (6 * 192 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 192 :=
  absurd (by norm_num) h2
private theorem exists_193 (_ : ¬ (3 * 193 + 2).Prime) (_ : ¬ (6 * 193 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 193 :=
  ⟨1, 191, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_194 (_ : ¬ (3 * 194 + 2).Prime) (_ : ¬ (6 * 194 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 194 :=
  ⟨0, 193, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_195 (h1 : ¬ (3 * 195 + 2).Prime) (_ : ¬ (6 * 195 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 195 :=
  absurd (by norm_num) h1
private theorem exists_196 (_ : ¬ (3 * 196 + 2).Prime) (_ : ¬ (6 * 196 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 196 :=
  ⟨2, 193, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_197 (h1 : ¬ (3 * 197 + 2).Prime) (_ : ¬ (6 * 197 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 197 :=
  absurd (by norm_num) h1
private theorem exists_198 (_ : ¬ (3 * 198 + 2).Prime) (_ : ¬ (6 * 198 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 198 :=
  ⟨0, 197, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_199 (h1 : ¬ (3 * 199 + 2).Prime) (_ : ¬ (6 * 199 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 199 :=
  absurd (by norm_num) h1
private theorem exists_200 (_ : ¬ (3 * 200 + 2).Prime) (h2 : ¬ (6 * 200 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 200 :=
  absurd (by norm_num) h2
private theorem exists_block_1_20 (k : ℕ) (hlo : 1 ≤ k) (hhi : k ≤ 20) (hnp1 : ¬ (3 * k + 2).Prime) (hnp2 : ¬ (6 * k + 1).Prime) :
    ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = k := by
  interval_cases k
  · exact exists_1 hnp1 hnp2
  · exact exists_2 hnp1 hnp2
  · exact exists_3 hnp1 hnp2
  · exact exists_4 hnp1 hnp2
  · exact exists_5 hnp1 hnp2
  · exact exists_6 hnp1 hnp2
  · exact exists_7 hnp1 hnp2
  · exact exists_8 hnp1 hnp2
  · exact exists_9 hnp1 hnp2
  · exact exists_10 hnp1 hnp2
  · exact exists_11 hnp1 hnp2
  · exact exists_12 hnp1 hnp2
  · exact exists_13 hnp1 hnp2
  · exact exists_14 hnp1 hnp2
  · exact exists_15 hnp1 hnp2
  · exact exists_16 hnp1 hnp2
  · exact exists_17 hnp1 hnp2
  · exact exists_18 hnp1 hnp2
  · exact exists_19 hnp1 hnp2
  · exact exists_20 hnp1 hnp2
private theorem exists_block_21_40 (k : ℕ) (hlo : 21 ≤ k) (hhi : k ≤ 40) (hnp1 : ¬ (3 * k + 2).Prime) (hnp2 : ¬ (6 * k + 1).Prime) :
    ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = k := by
  interval_cases k
  · exact exists_21 hnp1 hnp2
  · exact exists_22 hnp1 hnp2
  · exact exists_23 hnp1 hnp2
  · exact exists_24 hnp1 hnp2
  · exact exists_25 hnp1 hnp2
  · exact exists_26 hnp1 hnp2
  · exact exists_27 hnp1 hnp2
  · exact exists_28 hnp1 hnp2
  · exact exists_29 hnp1 hnp2
  · exact exists_30 hnp1 hnp2
  · exact exists_31 hnp1 hnp2
  · exact exists_32 hnp1 hnp2
  · exact exists_33 hnp1 hnp2
  · exact exists_34 hnp1 hnp2
  · exact exists_35 hnp1 hnp2
  · exact exists_36 hnp1 hnp2
  · exact exists_37 hnp1 hnp2
  · exact exists_38 hnp1 hnp2
  · exact exists_39 hnp1 hnp2
  · exact exists_40 hnp1 hnp2
private theorem exists_block_41_60 (k : ℕ) (hlo : 41 ≤ k) (hhi : k ≤ 60) (hnp1 : ¬ (3 * k + 2).Prime) (hnp2 : ¬ (6 * k + 1).Prime) :
    ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = k := by
  interval_cases k
  · exact exists_41 hnp1 hnp2
  · exact exists_42 hnp1 hnp2
  · exact exists_43 hnp1 hnp2
  · exact exists_44 hnp1 hnp2
  · exact exists_45 hnp1 hnp2
  · exact exists_46 hnp1 hnp2
  · exact exists_47 hnp1 hnp2
  · exact exists_48 hnp1 hnp2
  · exact exists_49 hnp1 hnp2
  · exact exists_50 hnp1 hnp2
  · exact exists_51 hnp1 hnp2
  · exact exists_52 hnp1 hnp2
  · exact exists_53 hnp1 hnp2
  · exact exists_54 hnp1 hnp2
  · exact exists_55 hnp1 hnp2
  · exact exists_56 hnp1 hnp2
  · exact exists_57 hnp1 hnp2
  · exact exists_58 hnp1 hnp2
  · exact exists_59 hnp1 hnp2
  · exact exists_60 hnp1 hnp2
private theorem exists_block_61_80 (k : ℕ) (hlo : 61 ≤ k) (hhi : k ≤ 80) (hnp1 : ¬ (3 * k + 2).Prime) (hnp2 : ¬ (6 * k + 1).Prime) :
    ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = k := by
  interval_cases k
  · exact exists_61 hnp1 hnp2
  · exact exists_62 hnp1 hnp2
  · exact exists_63 hnp1 hnp2
  · exact exists_64 hnp1 hnp2
  · exact exists_65 hnp1 hnp2
  · exact exists_66 hnp1 hnp2
  · exact exists_67 hnp1 hnp2
  · exact exists_68 hnp1 hnp2
  · exact exists_69 hnp1 hnp2
  · exact exists_70 hnp1 hnp2
  · exact exists_71 hnp1 hnp2
  · exact exists_72 hnp1 hnp2
  · exact exists_73 hnp1 hnp2
  · exact exists_74 hnp1 hnp2
  · exact exists_75 hnp1 hnp2
  · exact exists_76 hnp1 hnp2
  · exact exists_77 hnp1 hnp2
  · exact exists_78 hnp1 hnp2
  · exact exists_79 hnp1 hnp2
  · exact exists_80 hnp1 hnp2
private theorem exists_block_81_100 (k : ℕ) (hlo : 81 ≤ k) (hhi : k ≤ 100) (hnp1 : ¬ (3 * k + 2).Prime) (hnp2 : ¬ (6 * k + 1).Prime) :
    ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = k := by
  interval_cases k
  · exact exists_81 hnp1 hnp2
  · exact exists_82 hnp1 hnp2
  · exact exists_83 hnp1 hnp2
  · exact exists_84 hnp1 hnp2
  · exact exists_85 hnp1 hnp2
  · exact exists_86 hnp1 hnp2
  · exact exists_87 hnp1 hnp2
  · exact exists_88 hnp1 hnp2
  · exact exists_89 hnp1 hnp2
  · exact exists_90 hnp1 hnp2
  · exact exists_91 hnp1 hnp2
  · exact exists_92 hnp1 hnp2
  · exact exists_93 hnp1 hnp2
  · exact exists_94 hnp1 hnp2
  · exact exists_95 hnp1 hnp2
  · exact exists_96 hnp1 hnp2
  · exact exists_97 hnp1 hnp2
  · exact exists_98 hnp1 hnp2
  · exact exists_99 hnp1 hnp2
  · exact exists_100 hnp1 hnp2
private theorem exists_block_101_120 (k : ℕ) (hlo : 101 ≤ k) (hhi : k ≤ 120) (hnp1 : ¬ (3 * k + 2).Prime) (hnp2 : ¬ (6 * k + 1).Prime) :
    ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = k := by
  interval_cases k
  · exact exists_101 hnp1 hnp2
  · exact exists_102 hnp1 hnp2
  · exact exists_103 hnp1 hnp2
  · exact exists_104 hnp1 hnp2
  · exact exists_105 hnp1 hnp2
  · exact exists_106 hnp1 hnp2
  · exact exists_107 hnp1 hnp2
  · exact exists_108 hnp1 hnp2
  · exact exists_109 hnp1 hnp2
  · exact exists_110 hnp1 hnp2
  · exact exists_111 hnp1 hnp2
  · exact exists_112 hnp1 hnp2
  · exact exists_113 hnp1 hnp2
  · exact exists_114 hnp1 hnp2
  · exact exists_115 hnp1 hnp2
  · exact exists_116 hnp1 hnp2
  · exact exists_117 hnp1 hnp2
  · exact exists_118 hnp1 hnp2
  · exact exists_119 hnp1 hnp2
  · exact exists_120 hnp1 hnp2
private theorem exists_block_121_140 (k : ℕ) (hlo : 121 ≤ k) (hhi : k ≤ 140) (hnp1 : ¬ (3 * k + 2).Prime) (hnp2 : ¬ (6 * k + 1).Prime) :
    ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = k := by
  interval_cases k
  · exact exists_121 hnp1 hnp2
  · exact exists_122 hnp1 hnp2
  · exact exists_123 hnp1 hnp2
  · exact exists_124 hnp1 hnp2
  · exact exists_125 hnp1 hnp2
  · exact exists_126 hnp1 hnp2
  · exact exists_127 hnp1 hnp2
  · exact exists_128 hnp1 hnp2
  · exact exists_129 hnp1 hnp2
  · exact exists_130 hnp1 hnp2
  · exact exists_131 hnp1 hnp2
  · exact exists_132 hnp1 hnp2
  · exact exists_133 hnp1 hnp2
  · exact exists_134 hnp1 hnp2
  · exact exists_135 hnp1 hnp2
  · exact exists_136 hnp1 hnp2
  · exact exists_137 hnp1 hnp2
  · exact exists_138 hnp1 hnp2
  · exact exists_139 hnp1 hnp2
  · exact exists_140 hnp1 hnp2
private theorem exists_block_141_160 (k : ℕ) (hlo : 141 ≤ k) (hhi : k ≤ 160) (hnp1 : ¬ (3 * k + 2).Prime) (hnp2 : ¬ (6 * k + 1).Prime) :
    ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = k := by
  interval_cases k
  · exact exists_141 hnp1 hnp2
  · exact exists_142 hnp1 hnp2
  · exact exists_143 hnp1 hnp2
  · exact exists_144 hnp1 hnp2
  · exact exists_145 hnp1 hnp2
  · exact exists_146 hnp1 hnp2
  · exact exists_147 hnp1 hnp2
  · exact exists_148 hnp1 hnp2
  · exact exists_149 hnp1 hnp2
  · exact exists_150 hnp1 hnp2
  · exact exists_151 hnp1 hnp2
  · exact exists_152 hnp1 hnp2
  · exact exists_153 hnp1 hnp2
  · exact exists_154 hnp1 hnp2
  · exact exists_155 hnp1 hnp2
  · exact exists_156 hnp1 hnp2
  · exact exists_157 hnp1 hnp2
  · exact exists_158 hnp1 hnp2
  · exact exists_159 hnp1 hnp2
  · exact exists_160 hnp1 hnp2
private theorem exists_block_161_180 (k : ℕ) (hlo : 161 ≤ k) (hhi : k ≤ 180) (hnp1 : ¬ (3 * k + 2).Prime) (hnp2 : ¬ (6 * k + 1).Prime) :
    ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = k := by
  interval_cases k
  · exact exists_161 hnp1 hnp2
  · exact exists_162 hnp1 hnp2
  · exact exists_163 hnp1 hnp2
  · exact exists_164 hnp1 hnp2
  · exact exists_165 hnp1 hnp2
  · exact exists_166 hnp1 hnp2
  · exact exists_167 hnp1 hnp2
  · exact exists_168 hnp1 hnp2
  · exact exists_169 hnp1 hnp2
  · exact exists_170 hnp1 hnp2
  · exact exists_171 hnp1 hnp2
  · exact exists_172 hnp1 hnp2
  · exact exists_173 hnp1 hnp2
  · exact exists_174 hnp1 hnp2
  · exact exists_175 hnp1 hnp2
  · exact exists_176 hnp1 hnp2
  · exact exists_177 hnp1 hnp2
  · exact exists_178 hnp1 hnp2
  · exact exists_179 hnp1 hnp2
  · exact exists_180 hnp1 hnp2
private theorem exists_block_181_200 (k : ℕ) (hlo : 181 ≤ k) (hhi : k ≤ 200) (hnp1 : ¬ (3 * k + 2).Prime) (hnp2 : ¬ (6 * k + 1).Prime) :
    ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = k := by
  interval_cases k
  · exact exists_181 hnp1 hnp2
  · exact exists_182 hnp1 hnp2
  · exact exists_183 hnp1 hnp2
  · exact exists_184 hnp1 hnp2
  · exact exists_185 hnp1 hnp2
  · exact exists_186 hnp1 hnp2
  · exact exists_187 hnp1 hnp2
  · exact exists_188 hnp1 hnp2
  · exact exists_189 hnp1 hnp2
  · exact exists_190 hnp1 hnp2
  · exact exists_191 hnp1 hnp2
  · exact exists_192 hnp1 hnp2
  · exact exists_193 hnp1 hnp2
  · exact exists_194 hnp1 hnp2
  · exact exists_195 hnp1 hnp2
  · exact exists_196 hnp1 hnp2
  · exact exists_197 hnp1 hnp2
  · exact exists_198 hnp1 hnp2
  · exact exists_199 hnp1 hnp2
  · exact exists_200 hnp1 hnp2

private theorem exists_of_range (k : ℕ) (hn : 0 < k) (hN : k ≤ 200) (hnp1 : ¬ (3 * k + 2).Prime) (hnp2 : ¬ (6 * k + 1).Prime) :
    ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = k := by
  rcases Nat.lt_or_ge k 21 with h21 | h21
  · exact exists_block_1_20 k (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h21) hnp1 hnp2
  rcases Nat.lt_or_ge k 41 with h41 | h41
  · exact exists_block_21_40 k h21 (Nat.lt_succ_iff.mp h41) hnp1 hnp2
  rcases Nat.lt_or_ge k 61 with h61 | h61
  · exact exists_block_41_60 k h41 (Nat.lt_succ_iff.mp h61) hnp1 hnp2
  rcases Nat.lt_or_ge k 81 with h81 | h81
  · exact exists_block_61_80 k h61 (Nat.lt_succ_iff.mp h81) hnp1 hnp2
  rcases Nat.lt_or_ge k 101 with h101 | h101
  · exact exists_block_81_100 k h81 (Nat.lt_succ_iff.mp h101) hnp1 hnp2
  rcases Nat.lt_or_ge k 121 with h121 | h121
  · exact exists_block_101_120 k h101 (Nat.lt_succ_iff.mp h121) hnp1 hnp2
  rcases Nat.lt_or_ge k 141 with h141 | h141
  · exact exists_block_121_140 k h121 (Nat.lt_succ_iff.mp h141) hnp1 hnp2
  rcases Nat.lt_or_ge k 161 with h161 | h161
  · exact exists_block_141_160 k h141 (Nat.lt_succ_iff.mp h161) hnp1 hnp2
  rcases Nat.lt_or_ge k 181 with h181 | h181
  · exact exists_block_161_180 k h161 (Nat.lt_succ_iff.mp h181) hnp1 hnp2
  exact exists_block_181_200 k h181 hN hnp1 hnp2

def H1 : Prop :=
  ∀ k : ℕ, 0 < k → k ≤ 200 → ¬ (3 * k + 2).Prime → ¬ (6 * k + 1).Prime → ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = k

def H2 : Prop :=
  ∀ k : ℕ, 200 < k → ¬ (3 * k + 2).Prime → ¬ (6 * k + 1).Prime → ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = k

theorem H1_holds : H1 := by
  intro k hk hN hnp1 hnp2
  exact exists_of_range k hk hN hnp1 hnp2

theorem main : H1 → H2 → OMA.R_oeis_a282135_R1_H2_R1.H3 := by
  intro h1 h2 k hk hnp1 hnp2
  rcases Nat.lt_or_ge 200 k with h | h
  · exact h2 k h hnp1 hnp2
  · exact h1 k (by omega) h hnp1 hnp2

end OMA.R_oeis_a282135_R1_H2_R1_H3_R1
