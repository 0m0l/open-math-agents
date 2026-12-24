import OMAReductions.R_oeis_a282135_R1_H2_R1
import Mathlib

/-
  Every k with 1 ≤ k ≤ 200 and 3*k+1, 6*k-1 composite has a < b, a+b = k with 6*a+1, 6*b+1 prime.
  The leftover is every k > 200.
-/

namespace OMA.R_oeis_a282135_R1_H2_R1_H2_R1

private theorem exists_1 (_ : ¬ (3 * 1 + 1).Prime) (h2 : ¬ (6 * 1 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 1 :=
  absurd (by norm_num) h2
private theorem exists_2 (h1 : ¬ (3 * 2 + 1).Prime) (_ : ¬ (6 * 2 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 2 :=
  absurd (by norm_num) h1
private theorem exists_3 (_ : ¬ (3 * 3 + 1).Prime) (h2 : ¬ (6 * 3 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 3 :=
  absurd (by norm_num) h2
private theorem exists_4 (h1 : ¬ (3 * 4 + 1).Prime) (_ : ¬ (6 * 4 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 4 :=
  absurd (by norm_num) h1
private theorem exists_5 (_ : ¬ (3 * 5 + 1).Prime) (h2 : ¬ (6 * 5 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 5 :=
  absurd (by norm_num) h2
private theorem exists_6 (h1 : ¬ (3 * 6 + 1).Prime) (_ : ¬ (6 * 6 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 6 :=
  absurd (by norm_num) h1
private theorem exists_7 (_ : ¬ (3 * 7 + 1).Prime) (h2 : ¬ (6 * 7 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 7 :=
  absurd (by norm_num) h2
private theorem exists_8 (_ : ¬ (3 * 8 + 1).Prime) (h2 : ¬ (6 * 8 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 8 :=
  absurd (by norm_num) h2
private theorem exists_9 (_ : ¬ (3 * 9 + 1).Prime) (h2 : ¬ (6 * 9 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 9 :=
  absurd (by norm_num) h2
private theorem exists_10 (h1 : ¬ (3 * 10 + 1).Prime) (_ : ¬ (6 * 10 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 10 :=
  absurd (by norm_num) h1
private theorem exists_11 (_ : ¬ (3 * 11 + 1).Prime) (_ : ¬ (6 * 11 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 11 :=
  ⟨1, 10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_12 (h1 : ¬ (3 * 12 + 1).Prime) (_ : ¬ (6 * 12 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 12 :=
  absurd (by norm_num) h1
private theorem exists_13 (_ : ¬ (3 * 13 + 1).Prime) (_ : ¬ (6 * 13 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 13 :=
  ⟨1, 12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_14 (h1 : ¬ (3 * 14 + 1).Prime) (_ : ¬ (6 * 14 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 14 :=
  absurd (by norm_num) h1
private theorem exists_15 (_ : ¬ (3 * 15 + 1).Prime) (h2 : ¬ (6 * 15 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 15 :=
  absurd (by norm_num) h2
private theorem exists_16 (_ : ¬ (3 * 16 + 1).Prime) (_ : ¬ (6 * 16 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 16 :=
  ⟨3, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17 (_ : ¬ (3 * 17 + 1).Prime) (h2 : ¬ (6 * 17 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 17 :=
  absurd (by norm_num) h2
private theorem exists_18 (_ : ¬ (3 * 18 + 1).Prime) (h2 : ¬ (6 * 18 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 18 :=
  absurd (by norm_num) h2
private theorem exists_19 (_ : ¬ (3 * 19 + 1).Prime) (h2 : ¬ (6 * 19 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 19 :=
  absurd (by norm_num) h2
private theorem exists_20 (h1 : ¬ (3 * 20 + 1).Prime) (_ : ¬ (6 * 20 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 20 :=
  absurd (by norm_num) h1
private theorem exists_21 (_ : ¬ (3 * 21 + 1).Prime) (_ : ¬ (6 * 21 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 21 :=
  ⟨3, 18, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_22 (h1 : ¬ (3 * 22 + 1).Prime) (_ : ¬ (6 * 22 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 22 :=
  absurd (by norm_num) h1
private theorem exists_23 (_ : ¬ (3 * 23 + 1).Prime) (h2 : ¬ (6 * 23 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 23 :=
  absurd (by norm_num) h2
private theorem exists_24 (h1 : ¬ (3 * 24 + 1).Prime) (_ : ¬ (6 * 24 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 24 :=
  absurd (by norm_num) h1
private theorem exists_25 (_ : ¬ (3 * 25 + 1).Prime) (h2 : ¬ (6 * 25 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 25 :=
  absurd (by norm_num) h2
private theorem exists_26 (h1 : ¬ (3 * 26 + 1).Prime) (_ : ¬ (6 * 26 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 26 :=
  absurd (by norm_num) h1
private theorem exists_27 (_ : ¬ (3 * 27 + 1).Prime) (_ : ¬ (6 * 27 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 27 :=
  ⟨1, 26, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_28 (_ : ¬ (3 * 28 + 1).Prime) (h2 : ¬ (6 * 28 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 28 :=
  absurd (by norm_num) h2
private theorem exists_29 (_ : ¬ (3 * 29 + 1).Prime) (h2 : ¬ (6 * 29 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 29 :=
  absurd (by norm_num) h2
private theorem exists_30 (_ : ¬ (3 * 30 + 1).Prime) (h2 : ¬ (6 * 30 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 30 :=
  absurd (by norm_num) h2
private theorem exists_31 (_ : ¬ (3 * 31 + 1).Prime) (_ : ¬ (6 * 31 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 31 :=
  ⟨1, 30, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_32 (h1 : ¬ (3 * 32 + 1).Prime) (_ : ¬ (6 * 32 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 32 :=
  absurd (by norm_num) h1
private theorem exists_33 (_ : ¬ (3 * 33 + 1).Prime) (h2 : ¬ (6 * 33 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 33 :=
  absurd (by norm_num) h2
private theorem exists_34 (h1 : ¬ (3 * 34 + 1).Prime) (_ : ¬ (6 * 34 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 34 :=
  absurd (by norm_num) h1
private theorem exists_35 (_ : ¬ (3 * 35 + 1).Prime) (_ : ¬ (6 * 35 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 35 :=
  ⟨2, 33, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_36 (h1 : ¬ (3 * 36 + 1).Prime) (_ : ¬ (6 * 36 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 36 :=
  absurd (by norm_num) h1
private theorem exists_37 (_ : ¬ (3 * 37 + 1).Prime) (_ : ¬ (6 * 37 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 37 :=
  ⟨2, 35, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_38 (_ : ¬ (3 * 38 + 1).Prime) (h2 : ¬ (6 * 38 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 38 :=
  absurd (by norm_num) h2
private theorem exists_39 (_ : ¬ (3 * 39 + 1).Prime) (h2 : ¬ (6 * 39 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 39 :=
  absurd (by norm_num) h2
private theorem exists_40 (_ : ¬ (3 * 40 + 1).Prime) (h2 : ¬ (6 * 40 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 40 :=
  absurd (by norm_num) h2
private theorem exists_41 (_ : ¬ (3 * 41 + 1).Prime) (_ : ¬ (6 * 41 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 41 :=
  ⟨1, 40, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_42 (h1 : ¬ (3 * 42 + 1).Prime) (_ : ¬ (6 * 42 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 42 :=
  absurd (by norm_num) h1
private theorem exists_43 (_ : ¬ (3 * 43 + 1).Prime) (h2 : ¬ (6 * 43 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 43 :=
  absurd (by norm_num) h2
private theorem exists_44 (_ : ¬ (3 * 44 + 1).Prime) (h2 : ¬ (6 * 44 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 44 :=
  absurd (by norm_num) h2
private theorem exists_45 (_ : ¬ (3 * 45 + 1).Prime) (h2 : ¬ (6 * 45 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 45 :=
  absurd (by norm_num) h2
private theorem exists_46 (h1 : ¬ (3 * 46 + 1).Prime) (_ : ¬ (6 * 46 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 46 :=
  absurd (by norm_num) h1
private theorem exists_47 (_ : ¬ (3 * 47 + 1).Prime) (h2 : ¬ (6 * 47 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 47 :=
  absurd (by norm_num) h2
private theorem exists_48 (_ : ¬ (3 * 48 + 1).Prime) (_ : ¬ (6 * 48 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 48 :=
  ⟨1, 47, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_49 (_ : ¬ (3 * 49 + 1).Prime) (h2 : ¬ (6 * 49 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 49 :=
  absurd (by norm_num) h2
private theorem exists_50 (h1 : ¬ (3 * 50 + 1).Prime) (_ : ¬ (6 * 50 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 50 :=
  absurd (by norm_num) h1
private theorem exists_51 (_ : ¬ (3 * 51 + 1).Prime) (_ : ¬ (6 * 51 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 51 :=
  ⟨5, 46, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_52 (h1 : ¬ (3 * 52 + 1).Prime) (_ : ¬ (6 * 52 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 52 :=
  absurd (by norm_num) h1
private theorem exists_53 (_ : ¬ (3 * 53 + 1).Prime) (h2 : ¬ (6 * 53 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 53 :=
  absurd (by norm_num) h2
private theorem exists_54 (h1 : ¬ (3 * 54 + 1).Prime) (_ : ¬ (6 * 54 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 54 :=
  absurd (by norm_num) h1
private theorem exists_55 (_ : ¬ (3 * 55 + 1).Prime) (_ : ¬ (6 * 55 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 55 :=
  ⟨3, 52, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_56 (_ : ¬ (3 * 56 + 1).Prime) (_ : ¬ (6 * 56 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 56 :=
  ⟨1, 55, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_57 (_ : ¬ (3 * 57 + 1).Prime) (_ : ¬ (6 * 57 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 57 :=
  ⟨1, 56, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_58 (_ : ¬ (3 * 58 + 1).Prime) (h2 : ¬ (6 * 58 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 58 :=
  absurd (by norm_num) h2
private theorem exists_59 (_ : ¬ (3 * 59 + 1).Prime) (h2 : ¬ (6 * 59 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 59 :=
  absurd (by norm_num) h2
private theorem exists_60 (h1 : ¬ (3 * 60 + 1).Prime) (_ : ¬ (6 * 60 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 60 :=
  absurd (by norm_num) h1
private theorem exists_61 (_ : ¬ (3 * 61 + 1).Prime) (_ : ¬ (6 * 61 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 61 :=
  ⟨3, 58, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_62 (_ : ¬ (3 * 62 + 1).Prime) (_ : ¬ (6 * 62 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 62 :=
  ⟨1, 61, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_63 (_ : ¬ (3 * 63 + 1).Prime) (_ : ¬ (6 * 63 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 63 :=
  ⟨1, 62, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_64 (h1 : ¬ (3 * 64 + 1).Prime) (_ : ¬ (6 * 64 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 64 :=
  absurd (by norm_num) h1
private theorem exists_65 (_ : ¬ (3 * 65 + 1).Prime) (h2 : ¬ (6 * 65 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 65 :=
  absurd (by norm_num) h2
private theorem exists_66 (h1 : ¬ (3 * 66 + 1).Prime) (_ : ¬ (6 * 66 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 66 :=
  absurd (by norm_num) h1
private theorem exists_67 (_ : ¬ (3 * 67 + 1).Prime) (h2 : ¬ (6 * 67 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 67 :=
  absurd (by norm_num) h2
private theorem exists_68 (_ : ¬ (3 * 68 + 1).Prime) (_ : ¬ (6 * 68 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 68 :=
  ⟨2, 66, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_69 (_ : ¬ (3 * 69 + 1).Prime) (_ : ¬ (6 * 69 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 69 :=
  ⟨1, 68, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_70 (h1 : ¬ (3 * 70 + 1).Prime) (_ : ¬ (6 * 70 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 70 :=
  absurd (by norm_num) h1
private theorem exists_71 (_ : ¬ (3 * 71 + 1).Prime) (_ : ¬ (6 * 71 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 71 :=
  ⟨1, 70, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_72 (_ : ¬ (3 * 72 + 1).Prime) (h2 : ¬ (6 * 72 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 72 :=
  absurd (by norm_num) h2
private theorem exists_73 (_ : ¬ (3 * 73 + 1).Prime) (_ : ¬ (6 * 73 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 73 :=
  ⟨1, 72, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_74 (h1 : ¬ (3 * 74 + 1).Prime) (_ : ¬ (6 * 74 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 74 :=
  absurd (by norm_num) h1
private theorem exists_75 (_ : ¬ (3 * 75 + 1).Prime) (h2 : ¬ (6 * 75 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 75 :=
  absurd (by norm_num) h2
private theorem exists_76 (h1 : ¬ (3 * 76 + 1).Prime) (_ : ¬ (6 * 76 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 76 :=
  absurd (by norm_num) h1
private theorem exists_77 (_ : ¬ (3 * 77 + 1).Prime) (h2 : ¬ (6 * 77 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 77 :=
  absurd (by norm_num) h2
private theorem exists_78 (_ : ¬ (3 * 78 + 1).Prime) (h2 : ¬ (6 * 78 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 78 :=
  absurd (by norm_num) h2
private theorem exists_79 (_ : ¬ (3 * 79 + 1).Prime) (_ : ¬ (6 * 79 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 79 :=
  ⟨2, 77, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80 (h1 : ¬ (3 * 80 + 1).Prime) (_ : ¬ (6 * 80 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 80 :=
  absurd (by norm_num) h1
private theorem exists_81 (_ : ¬ (3 * 81 + 1).Prime) (_ : ¬ (6 * 81 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 81 :=
  ⟨5, 76, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_82 (_ : ¬ (3 * 82 + 1).Prime) (h2 : ¬ (6 * 82 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 82 :=
  absurd (by norm_num) h2
private theorem exists_83 (_ : ¬ (3 * 83 + 1).Prime) (_ : ¬ (6 * 83 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 83 :=
  ⟨2, 81, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_84 (_ : ¬ (3 * 84 + 1).Prime) (h2 : ¬ (6 * 84 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 84 :=
  absurd (by norm_num) h2
private theorem exists_85 (_ : ¬ (3 * 85 + 1).Prime) (h2 : ¬ (6 * 85 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 85 :=
  absurd (by norm_num) h2
private theorem exists_86 (_ : ¬ (3 * 86 + 1).Prime) (_ : ¬ (6 * 86 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 86 :=
  ⟨3, 83, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_87 (_ : ¬ (3 * 87 + 1).Prime) (h2 : ¬ (6 * 87 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 87 :=
  absurd (by norm_num) h2
private theorem exists_88 (_ : ¬ (3 * 88 + 1).Prime) (_ : ¬ (6 * 88 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 88 :=
  ⟨1, 87, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_89 (_ : ¬ (3 * 89 + 1).Prime) (_ : ¬ (6 * 89 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 89 :=
  ⟨2, 87, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_90 (h1 : ¬ (3 * 90 + 1).Prime) (_ : ¬ (6 * 90 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 90 :=
  absurd (by norm_num) h1
private theorem exists_91 (_ : ¬ (3 * 91 + 1).Prime) (_ : ¬ (6 * 91 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 91 :=
  ⟨1, 90, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_92 (h1 : ¬ (3 * 92 + 1).Prime) (_ : ¬ (6 * 92 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 92 :=
  absurd (by norm_num) h1
private theorem exists_93 (_ : ¬ (3 * 93 + 1).Prime) (h2 : ¬ (6 * 93 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 93 :=
  absurd (by norm_num) h2
private theorem exists_94 (h1 : ¬ (3 * 94 + 1).Prime) (_ : ¬ (6 * 94 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 94 :=
  absurd (by norm_num) h1
private theorem exists_95 (_ : ¬ (3 * 95 + 1).Prime) (h2 : ¬ (6 * 95 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 95 :=
  absurd (by norm_num) h2
private theorem exists_96 (_ : ¬ (3 * 96 + 1).Prime) (_ : ¬ (6 * 96 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 96 :=
  ⟨1, 95, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_97 (_ : ¬ (3 * 97 + 1).Prime) (_ : ¬ (6 * 97 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 97 :=
  ⟨1, 96, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_98 (_ : ¬ (3 * 98 + 1).Prime) (h2 : ¬ (6 * 98 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 98 :=
  absurd (by norm_num) h2
private theorem exists_99 (_ : ¬ (3 * 99 + 1).Prime) (h2 : ¬ (6 * 99 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 99 :=
  absurd (by norm_num) h2
private theorem exists_100 (_ : ¬ (3 * 100 + 1).Prime) (h2 : ¬ (6 * 100 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 100 :=
  absurd (by norm_num) h2
private theorem exists_101 (_ : ¬ (3 * 101 + 1).Prime) (_ : ¬ (6 * 101 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 101 :=
  ⟨1, 100, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_102 (h1 : ¬ (3 * 102 + 1).Prime) (_ : ¬ (6 * 102 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 102 :=
  absurd (by norm_num) h1
private theorem exists_103 (_ : ¬ (3 * 103 + 1).Prime) (h2 : ¬ (6 * 103 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 103 :=
  absurd (by norm_num) h2
private theorem exists_104 (h1 : ¬ (3 * 104 + 1).Prime) (_ : ¬ (6 * 104 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 104 :=
  absurd (by norm_num) h1
private theorem exists_105 (_ : ¬ (3 * 105 + 1).Prime) (_ : ¬ (6 * 105 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 105 :=
  ⟨2, 103, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_106 (_ : ¬ (3 * 106 + 1).Prime) (_ : ¬ (6 * 106 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 106 :=
  ⟨1, 105, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_107 (_ : ¬ (3 * 107 + 1).Prime) (h2 : ¬ (6 * 107 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 107 :=
  absurd (by norm_num) h2
private theorem exists_108 (_ : ¬ (3 * 108 + 1).Prime) (h2 : ¬ (6 * 108 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 108 :=
  absurd (by norm_num) h2
private theorem exists_109 (_ : ¬ (3 * 109 + 1).Prime) (h2 : ¬ (6 * 109 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 109 :=
  absurd (by norm_num) h2
private theorem exists_110 (h1 : ¬ (3 * 110 + 1).Prime) (_ : ¬ (6 * 110 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 110 :=
  absurd (by norm_num) h1
private theorem exists_111 (_ : ¬ (3 * 111 + 1).Prime) (_ : ¬ (6 * 111 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 111 :=
  ⟨1, 110, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_112 (h1 : ¬ (3 * 112 + 1).Prime) (_ : ¬ (6 * 112 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 112 :=
  absurd (by norm_num) h1
private theorem exists_113 (_ : ¬ (3 * 113 + 1).Prime) (h2 : ¬ (6 * 113 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 113 :=
  absurd (by norm_num) h2
private theorem exists_114 (_ : ¬ (3 * 114 + 1).Prime) (h2 : ¬ (6 * 114 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 114 :=
  absurd (by norm_num) h2
private theorem exists_115 (_ : ¬ (3 * 115 + 1).Prime) (_ : ¬ (6 * 115 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 115 :=
  ⟨3, 112, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_116 (h1 : ¬ (3 * 116 + 1).Prime) (_ : ¬ (6 * 116 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 116 :=
  absurd (by norm_num) h1
private theorem exists_117 (_ : ¬ (3 * 117 + 1).Prime) (h2 : ¬ (6 * 117 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 117 :=
  absurd (by norm_num) h2
private theorem exists_118 (_ : ¬ (3 * 118 + 1).Prime) (_ : ¬ (6 * 118 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 118 :=
  ⟨3, 115, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_119 (_ : ¬ (3 * 119 + 1).Prime) (_ : ¬ (6 * 119 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 119 :=
  ⟨1, 118, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_120 (_ : ¬ (3 * 120 + 1).Prime) (h2 : ¬ (6 * 120 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 120 :=
  absurd (by norm_num) h2
private theorem exists_121 (_ : ¬ (3 * 121 + 1).Prime) (_ : ¬ (6 * 121 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 121 :=
  ⟨3, 118, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_122 (h1 : ¬ (3 * 122 + 1).Prime) (_ : ¬ (6 * 122 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 122 :=
  absurd (by norm_num) h1
private theorem exists_123 (_ : ¬ (3 * 123 + 1).Prime) (_ : ¬ (6 * 123 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 123 :=
  ⟨1, 122, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_124 (h1 : ¬ (3 * 124 + 1).Prime) (_ : ¬ (6 * 124 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 124 :=
  absurd (by norm_num) h1
private theorem exists_125 (_ : ¬ (3 * 125 + 1).Prime) (_ : ¬ (6 * 125 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 125 :=
  ⟨2, 123, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_126 (h1 : ¬ (3 * 126 + 1).Prime) (_ : ¬ (6 * 126 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 126 :=
  absurd (by norm_num) h1
private theorem exists_127 (_ : ¬ (3 * 127 + 1).Prime) (h2 : ¬ (6 * 127 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 127 :=
  absurd (by norm_num) h2
private theorem exists_128 (_ : ¬ (3 * 128 + 1).Prime) (_ : ¬ (6 * 128 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 128 :=
  ⟨2, 126, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_129 (_ : ¬ (3 * 129 + 1).Prime) (h2 : ¬ (6 * 129 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 129 :=
  absurd (by norm_num) h2
private theorem exists_130 (_ : ¬ (3 * 130 + 1).Prime) (_ : ¬ (6 * 130 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 130 :=
  ⟨2, 128, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_131 (_ : ¬ (3 * 131 + 1).Prime) (_ : ¬ (6 * 131 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 131 :=
  ⟨3, 128, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_132 (h1 : ¬ (3 * 132 + 1).Prime) (_ : ¬ (6 * 132 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 132 :=
  absurd (by norm_num) h1
private theorem exists_133 (_ : ¬ (3 * 133 + 1).Prime) (h2 : ¬ (6 * 133 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 133 :=
  absurd (by norm_num) h2
private theorem exists_134 (_ : ¬ (3 * 134 + 1).Prime) (_ : ¬ (6 * 134 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 134 :=
  ⟨3, 131, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_135 (_ : ¬ (3 * 135 + 1).Prime) (h2 : ¬ (6 * 135 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 135 :=
  absurd (by norm_num) h2
private theorem exists_136 (h1 : ¬ (3 * 136 + 1).Prime) (_ : ¬ (6 * 136 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 136 :=
  absurd (by norm_num) h1
private theorem exists_137 (_ : ¬ (3 * 137 + 1).Prime) (h2 : ¬ (6 * 137 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 137 :=
  absurd (by norm_num) h2
private theorem exists_138 (_ : ¬ (3 * 138 + 1).Prime) (h2 : ¬ (6 * 138 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 138 :=
  absurd (by norm_num) h2
private theorem exists_139 (_ : ¬ (3 * 139 + 1).Prime) (_ : ¬ (6 * 139 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 139 :=
  ⟨1, 138, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_140 (h1 : ¬ (3 * 140 + 1).Prime) (_ : ¬ (6 * 140 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 140 :=
  absurd (by norm_num) h1
private theorem exists_141 (_ : ¬ (3 * 141 + 1).Prime) (_ : ¬ (6 * 141 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 141 :=
  ⟨3, 138, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_142 (_ : ¬ (3 * 142 + 1).Prime) (_ : ¬ (6 * 142 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 142 :=
  ⟨5, 137, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_143 (_ : ¬ (3 * 143 + 1).Prime) (h2 : ¬ (6 * 143 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 143 :=
  absurd (by norm_num) h2
private theorem exists_144 (h1 : ¬ (3 * 144 + 1).Prime) (_ : ¬ (6 * 144 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 144 :=
  absurd (by norm_num) h1
private theorem exists_145 (_ : ¬ (3 * 145 + 1).Prime) (_ : ¬ (6 * 145 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 145 :=
  ⟨2, 143, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_146 (h1 : ¬ (3 * 146 + 1).Prime) (_ : ¬ (6 * 146 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 146 :=
  absurd (by norm_num) h1
private theorem exists_147 (_ : ¬ (3 * 147 + 1).Prime) (h2 : ¬ (6 * 147 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 147 :=
  absurd (by norm_num) h2
private theorem exists_148 (_ : ¬ (3 * 148 + 1).Prime) (h2 : ¬ (6 * 148 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 148 :=
  absurd (by norm_num) h2
private theorem exists_149 (_ : ¬ (3 * 149 + 1).Prime) (_ : ¬ (6 * 149 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 149 :=
  ⟨2, 147, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_150 (_ : ¬ (3 * 150 + 1).Prime) (_ : ¬ (6 * 150 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 150 :=
  ⟨3, 147, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_151 (_ : ¬ (3 * 151 + 1).Prime) (_ : ¬ (6 * 151 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 151 :=
  ⟨5, 146, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_152 (h1 : ¬ (3 * 152 + 1).Prime) (_ : ¬ (6 * 152 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 152 :=
  absurd (by norm_num) h1
private theorem exists_153 (_ : ¬ (3 * 153 + 1).Prime) (_ : ¬ (6 * 153 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 153 :=
  ⟨2, 151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_154 (h1 : ¬ (3 * 154 + 1).Prime) (_ : ¬ (6 * 154 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 154 :=
  absurd (by norm_num) h1
private theorem exists_155 (_ : ¬ (3 * 155 + 1).Prime) (h2 : ¬ (6 * 155 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 155 :=
  absurd (by norm_num) h2
private theorem exists_156 (_ : ¬ (3 * 156 + 1).Prime) (_ : ¬ (6 * 156 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 156 :=
  ⟨3, 153, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_157 (_ : ¬ (3 * 157 + 1).Prime) (h2 : ¬ (6 * 157 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 157 :=
  absurd (by norm_num) h2
private theorem exists_158 (_ : ¬ (3 * 158 + 1).Prime) (h2 : ¬ (6 * 158 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 158 :=
  absurd (by norm_num) h2
private theorem exists_159 (_ : ¬ (3 * 159 + 1).Prime) (h2 : ¬ (6 * 159 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 159 :=
  absurd (by norm_num) h2
private theorem exists_160 (_ : ¬ (3 * 160 + 1).Prime) (_ : ¬ (6 * 160 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 160 :=
  ⟨7, 153, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_161 (_ : ¬ (3 * 161 + 1).Prime) (_ : ¬ (6 * 161 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 161 :=
  ⟨5, 156, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_162 (h1 : ¬ (3 * 162 + 1).Prime) (_ : ¬ (6 * 162 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 162 :=
  absurd (by norm_num) h1
private theorem exists_163 (_ : ¬ (3 * 163 + 1).Prime) (h2 : ¬ (6 * 163 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 163 :=
  absurd (by norm_num) h2
private theorem exists_164 (_ : ¬ (3 * 164 + 1).Prime) (h2 : ¬ (6 * 164 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 164 :=
  absurd (by norm_num) h2
private theorem exists_165 (_ : ¬ (3 * 165 + 1).Prime) (_ : ¬ (6 * 165 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 165 :=
  ⟨12, 153, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_166 (h1 : ¬ (3 * 166 + 1).Prime) (_ : ¬ (6 * 166 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 166 :=
  absurd (by norm_num) h1
private theorem exists_167 (_ : ¬ (3 * 167 + 1).Prime) (_ : ¬ (6 * 167 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 167 :=
  ⟨1, 166, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_168 (_ : ¬ (3 * 168 + 1).Prime) (_ : ¬ (6 * 168 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 168 :=
  ⟨2, 166, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_169 (_ : ¬ (3 * 169 + 1).Prime) (h2 : ¬ (6 * 169 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 169 :=
  absurd (by norm_num) h2
private theorem exists_170 (_ : ¬ (3 * 170 + 1).Prime) (h2 : ¬ (6 * 170 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 170 :=
  absurd (by norm_num) h2
private theorem exists_171 (_ : ¬ (3 * 171 + 1).Prime) (_ : ¬ (6 * 171 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 171 :=
  ⟨1, 170, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_172 (_ : ¬ (3 * 172 + 1).Prime) (h2 : ¬ (6 * 172 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 172 :=
  absurd (by norm_num) h2
private theorem exists_173 (_ : ¬ (3 * 173 + 1).Prime) (_ : ¬ (6 * 173 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 173 :=
  ⟨1, 172, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_174 (h1 : ¬ (3 * 174 + 1).Prime) (_ : ¬ (6 * 174 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 174 :=
  absurd (by norm_num) h1
private theorem exists_175 (_ : ¬ (3 * 175 + 1).Prime) (h2 : ¬ (6 * 175 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 175 :=
  absurd (by norm_num) h2
private theorem exists_176 (_ : ¬ (3 * 176 + 1).Prime) (_ : ¬ (6 * 176 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 176 :=
  ⟨1, 175, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_177 (_ : ¬ (3 * 177 + 1).Prime) (h2 : ¬ (6 * 177 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 177 :=
  absurd (by norm_num) h2
private theorem exists_178 (_ : ¬ (3 * 178 + 1).Prime) (_ : ¬ (6 * 178 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 178 :=
  ⟨1, 177, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_179 (_ : ¬ (3 * 179 + 1).Prime) (_ : ¬ (6 * 179 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 179 :=
  ⟨1, 178, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_180 (h1 : ¬ (3 * 180 + 1).Prime) (_ : ¬ (6 * 180 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 180 :=
  absurd (by norm_num) h1
private theorem exists_181 (_ : ¬ (3 * 181 + 1).Prime) (_ : ¬ (6 * 181 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 181 :=
  ⟨3, 178, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_182 (h1 : ¬ (3 * 182 + 1).Prime) (_ : ¬ (6 * 182 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 182 :=
  absurd (by norm_num) h1
private theorem exists_183 (_ : ¬ (3 * 183 + 1).Prime) (h2 : ¬ (6 * 183 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 183 :=
  absurd (by norm_num) h2
private theorem exists_184 (_ : ¬ (3 * 184 + 1).Prime) (h2 : ¬ (6 * 184 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 184 :=
  absurd (by norm_num) h2
private theorem exists_185 (_ : ¬ (3 * 185 + 1).Prime) (h2 : ¬ (6 * 185 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 185 :=
  absurd (by norm_num) h2
private theorem exists_186 (_ : ¬ (3 * 186 + 1).Prime) (_ : ¬ (6 * 186 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 186 :=
  ⟨5, 181, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_187 (_ : ¬ (3 * 187 + 1).Prime) (_ : ¬ (6 * 187 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 187 :=
  ⟨1, 186, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_188 (_ : ¬ (3 * 188 + 1).Prime) (_ : ¬ (6 * 188 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 188 :=
  ⟨1, 187, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_189 (_ : ¬ (3 * 189 + 1).Prime) (_ : ¬ (6 * 189 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 189 :=
  ⟨1, 188, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_190 (h1 : ¬ (3 * 190 + 1).Prime) (_ : ¬ (6 * 190 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 190 :=
  absurd (by norm_num) h1
private theorem exists_191 (_ : ¬ (3 * 191 + 1).Prime) (_ : ¬ (6 * 191 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 191 :=
  ⟨3, 188, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_192 (h1 : ¬ (3 * 192 + 1).Prime) (_ : ¬ (6 * 192 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 192 :=
  absurd (by norm_num) h1
private theorem exists_193 (_ : ¬ (3 * 193 + 1).Prime) (_ : ¬ (6 * 193 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 193 :=
  ⟨1, 192, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_194 (_ : ¬ (3 * 194 + 1).Prime) (h2 : ¬ (6 * 194 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 194 :=
  absurd (by norm_num) h2
private theorem exists_195 (_ : ¬ (3 * 195 + 1).Prime) (_ : ¬ (6 * 195 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 195 :=
  ⟨3, 192, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_196 (_ : ¬ (3 * 196 + 1).Prime) (_ : ¬ (6 * 196 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 196 :=
  ⟨1, 195, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_197 (_ : ¬ (3 * 197 + 1).Prime) (h2 : ¬ (6 * 197 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 197 :=
  absurd (by norm_num) h2
private theorem exists_198 (_ : ¬ (3 * 198 + 1).Prime) (h2 : ¬ (6 * 198 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 198 :=
  absurd (by norm_num) h2
private theorem exists_199 (_ : ¬ (3 * 199 + 1).Prime) (h2 : ¬ (6 * 199 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 199 :=
  absurd (by norm_num) h2
private theorem exists_200 (h1 : ¬ (3 * 200 + 1).Prime) (_ : ¬ (6 * 200 - 1).Prime) : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = 200 :=
  absurd (by norm_num) h1
private theorem exists_block_1_20 (k : ℕ) (hlo : 1 ≤ k) (hhi : k ≤ 20) (hnp1 : ¬ (3 * k + 1).Prime) (hnp2 : ¬ (6 * k - 1).Prime) :
    ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = k := by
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
private theorem exists_block_21_40 (k : ℕ) (hlo : 21 ≤ k) (hhi : k ≤ 40) (hnp1 : ¬ (3 * k + 1).Prime) (hnp2 : ¬ (6 * k - 1).Prime) :
    ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = k := by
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
private theorem exists_block_41_60 (k : ℕ) (hlo : 41 ≤ k) (hhi : k ≤ 60) (hnp1 : ¬ (3 * k + 1).Prime) (hnp2 : ¬ (6 * k - 1).Prime) :
    ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = k := by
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
private theorem exists_block_61_80 (k : ℕ) (hlo : 61 ≤ k) (hhi : k ≤ 80) (hnp1 : ¬ (3 * k + 1).Prime) (hnp2 : ¬ (6 * k - 1).Prime) :
    ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = k := by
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
private theorem exists_block_81_100 (k : ℕ) (hlo : 81 ≤ k) (hhi : k ≤ 100) (hnp1 : ¬ (3 * k + 1).Prime) (hnp2 : ¬ (6 * k - 1).Prime) :
    ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = k := by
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
private theorem exists_block_101_120 (k : ℕ) (hlo : 101 ≤ k) (hhi : k ≤ 120) (hnp1 : ¬ (3 * k + 1).Prime) (hnp2 : ¬ (6 * k - 1).Prime) :
    ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = k := by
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
private theorem exists_block_121_140 (k : ℕ) (hlo : 121 ≤ k) (hhi : k ≤ 140) (hnp1 : ¬ (3 * k + 1).Prime) (hnp2 : ¬ (6 * k - 1).Prime) :
    ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = k := by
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
private theorem exists_block_141_160 (k : ℕ) (hlo : 141 ≤ k) (hhi : k ≤ 160) (hnp1 : ¬ (3 * k + 1).Prime) (hnp2 : ¬ (6 * k - 1).Prime) :
    ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = k := by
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
private theorem exists_block_161_180 (k : ℕ) (hlo : 161 ≤ k) (hhi : k ≤ 180) (hnp1 : ¬ (3 * k + 1).Prime) (hnp2 : ¬ (6 * k - 1).Prime) :
    ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = k := by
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
private theorem exists_block_181_200 (k : ℕ) (hlo : 181 ≤ k) (hhi : k ≤ 200) (hnp1 : ¬ (3 * k + 1).Prime) (hnp2 : ¬ (6 * k - 1).Prime) :
    ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = k := by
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

private theorem exists_of_range (k : ℕ) (hn : 0 < k) (hN : k ≤ 200) (hnp1 : ¬ (3 * k + 1).Prime) (hnp2 : ¬ (6 * k - 1).Prime) :
    ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = k := by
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
  ∀ k : ℕ, 0 < k → k ≤ 200 → ¬ (3 * k + 1).Prime → ¬ (6 * k - 1).Prime → ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = k

def H2 : Prop :=
  ∀ k : ℕ, 200 < k → ¬ (3 * k + 1).Prime → ¬ (6 * k - 1).Prime → ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = k

theorem H1_holds : H1 := by
  intro k hk hN hnp1 hnp2
  exact exists_of_range k hk hN hnp1 hnp2

theorem main : H1 → H2 → OMA.R_oeis_a282135_R1_H2_R1.H2 := by
  intro h1 h2 k hk hnp1 hnp2
  rcases Nat.lt_or_ge 200 k with h | h
  · exact h2 k h hnp1 hnp2
  · exact h1 k (by omega) h hnp1 hnp2

end OMA.R_oeis_a282135_R1_H2_R1_H2_R1
