import OMAReductions.R_OeisA105020_conjecture_R1_H2_R1
import Mathlib

/-
  Every k with 0 < k ≤ 200 and 6*k+1, 12*k-1 composite has a < b, a+b+2 = 2*k with 6*a+7, 6*b+7 prime.
  The leftover is every k > 200.
-/

namespace OMA.R_OeisA105020_conjecture_R1_H2_R1_H2_R1

private theorem exists_1 (h1 : ¬ (6 * 1 + 1).Prime) (_ : ¬ (12 * 1 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 1 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h1
private theorem exists_2 (h1 : ¬ (6 * 2 + 1).Prime) (_ : ¬ (12 * 2 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 2 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h1
private theorem exists_3 (h1 : ¬ (6 * 3 + 1).Prime) (_ : ¬ (12 * 3 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 3 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h1
private theorem exists_4 (_ : ¬ (6 * 4 + 1).Prime) (h2 : ¬ (12 * 4 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 4 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h2
private theorem exists_5 (h1 : ¬ (6 * 5 + 1).Prime) (_ : ¬ (12 * 5 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 5 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h1
private theorem exists_6 (h1 : ¬ (6 * 6 + 1).Prime) (_ : ¬ (12 * 6 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 6 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h1
private theorem exists_7 (h1 : ¬ (6 * 7 + 1).Prime) (_ : ¬ (12 * 7 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 7 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h1
private theorem exists_8 (_ : ¬ (6 * 8 + 1).Prime) (_ : ¬ (12 * 8 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 8 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨2, 12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9 (_ : ¬ (6 * 9 + 1).Prime) (h2 : ¬ (12 * 9 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 9 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h2
private theorem exists_10 (h1 : ¬ (6 * 10 + 1).Prime) (_ : ¬ (12 * 10 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 10 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h1
private theorem exists_11 (h1 : ¬ (6 * 11 + 1).Prime) (_ : ¬ (12 * 11 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 11 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h1
private theorem exists_12 (h1 : ¬ (6 * 12 + 1).Prime) (_ : ¬ (12 * 12 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 12 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h1
private theorem exists_13 (h1 : ¬ (6 * 13 + 1).Prime) (_ : ¬ (12 * 13 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 13 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h1
private theorem exists_14 (_ : ¬ (6 * 14 + 1).Prime) (h2 : ¬ (12 * 14 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 14 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h2
private theorem exists_15 (_ : ¬ (6 * 15 + 1).Prime) (h2 : ¬ (12 * 15 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 15 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h2
private theorem exists_16 (h1 : ¬ (6 * 16 + 1).Prime) (_ : ¬ (12 * 16 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 16 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h1
private theorem exists_17 (h1 : ¬ (6 * 17 + 1).Prime) (_ : ¬ (12 * 17 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 17 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h1
private theorem exists_18 (h1 : ¬ (6 * 18 + 1).Prime) (_ : ¬ (12 * 18 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 18 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h1
private theorem exists_19 (_ : ¬ (6 * 19 + 1).Prime) (h2 : ¬ (12 * 19 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 19 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h2
private theorem exists_20 (_ : ¬ (6 * 20 + 1).Prime) (h2 : ¬ (12 * 20 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 20 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h2
private theorem exists_21 (h1 : ¬ (6 * 21 + 1).Prime) (_ : ¬ (12 * 21 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 21 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h1
private theorem exists_22 (_ : ¬ (6 * 22 + 1).Prime) (h2 : ¬ (12 * 22 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 22 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h2
private theorem exists_23 (h1 : ¬ (6 * 23 + 1).Prime) (_ : ¬ (12 * 23 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 23 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h1
private theorem exists_24 (_ : ¬ (6 * 24 + 1).Prime) (_ : ¬ (12 * 24 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 24 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨0, 46, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_25 (h1 : ¬ (6 * 25 + 1).Prime) (_ : ¬ (12 * 25 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 25 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h1
private theorem exists_26 (h1 : ¬ (6 * 26 + 1).Prime) (_ : ¬ (12 * 26 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 26 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h1
private theorem exists_27 (h1 : ¬ (6 * 27 + 1).Prime) (_ : ¬ (12 * 27 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 27 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h1
private theorem exists_28 (_ : ¬ (6 * 28 + 1).Prime) (_ : ¬ (12 * 28 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 28 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨0, 54, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_29 (_ : ¬ (6 * 29 + 1).Prime) (h2 : ¬ (12 * 29 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 29 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h2
private theorem exists_30 (h1 : ¬ (6 * 30 + 1).Prime) (_ : ¬ (12 * 30 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 30 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h1
private theorem exists_31 (_ : ¬ (6 * 31 + 1).Prime) (_ : ¬ (12 * 31 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 31 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨0, 60, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_32 (h1 : ¬ (6 * 32 + 1).Prime) (_ : ¬ (12 * 32 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 32 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h1
private theorem exists_33 (h1 : ¬ (6 * 33 + 1).Prime) (_ : ¬ (12 * 33 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 33 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h1
private theorem exists_34 (_ : ¬ (6 * 34 + 1).Prime) (_ : ¬ (12 * 34 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 34 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨1, 65, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_35 (h1 : ¬ (6 * 35 + 1).Prime) (_ : ¬ (12 * 35 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 35 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h1
private theorem exists_36 (_ : ¬ (6 * 36 + 1).Prime) (h2 : ¬ (12 * 36 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 36 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h2
private theorem exists_37 (h1 : ¬ (6 * 37 + 1).Prime) (_ : ¬ (12 * 37 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 37 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h1
private theorem exists_38 (h1 : ¬ (6 * 38 + 1).Prime) (_ : ¬ (12 * 38 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 38 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h1
private theorem exists_39 (_ : ¬ (6 * 39 + 1).Prime) (h2 : ¬ (12 * 39 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 39 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h2
private theorem exists_40 (h1 : ¬ (6 * 40 + 1).Prime) (_ : ¬ (12 * 40 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 40 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h1
private theorem exists_41 (_ : ¬ (6 * 41 + 1).Prime) (h2 : ¬ (12 * 41 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 41 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h2
private theorem exists_42 (_ : ¬ (6 * 42 + 1).Prime) (h2 : ¬ (12 * 42 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 42 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h2
private theorem exists_43 (_ : ¬ (6 * 43 + 1).Prime) (_ : ¬ (12 * 43 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 43 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨2, 82, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_44 (_ : ¬ (6 * 44 + 1).Prime) (_ : ¬ (12 * 44 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 44 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨0, 86, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_45 (h1 : ¬ (6 * 45 + 1).Prime) (_ : ¬ (12 * 45 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 45 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h1
private theorem exists_46 (h1 : ¬ (6 * 46 + 1).Prime) (_ : ¬ (12 * 46 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 46 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h1
private theorem exists_47 (h1 : ¬ (6 * 47 + 1).Prime) (_ : ¬ (12 * 47 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 47 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h1
private theorem exists_48 (_ : ¬ (6 * 48 + 1).Prime) (_ : ¬ (12 * 48 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 48 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨0, 94, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_49 (_ : ¬ (6 * 49 + 1).Prime) (h2 : ¬ (12 * 49 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 49 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h2
private theorem exists_50 (_ : ¬ (6 * 50 + 1).Prime) (h2 : ¬ (12 * 50 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 50 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h2
private theorem exists_51 (h1 : ¬ (6 * 51 + 1).Prime) (_ : ¬ (12 * 51 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 51 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h1
private theorem exists_52 (h1 : ¬ (6 * 52 + 1).Prime) (_ : ¬ (12 * 52 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 52 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h1
private theorem exists_53 (_ : ¬ (6 * 53 + 1).Prime) (_ : ¬ (12 * 53 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 53 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨0, 104, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_54 (_ : ¬ (6 * 54 + 1).Prime) (h2 : ¬ (12 * 54 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 54 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h2
private theorem exists_55 (h1 : ¬ (6 * 55 + 1).Prime) (_ : ¬ (12 * 55 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 55 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h1
private theorem exists_56 (h1 : ¬ (6 * 56 + 1).Prime) (_ : ¬ (12 * 56 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 56 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h1
private theorem exists_57 (_ : ¬ (6 * 57 + 1).Prime) (h2 : ¬ (12 * 57 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 57 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h2
private theorem exists_58 (h1 : ¬ (6 * 58 + 1).Prime) (_ : ¬ (12 * 58 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 58 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h1
private theorem exists_59 (_ : ¬ (6 * 59 + 1).Prime) (_ : ¬ (12 * 59 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 59 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨2, 114, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_60 (_ : ¬ (6 * 60 + 1).Prime) (h2 : ¬ (12 * 60 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 60 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h2
private theorem exists_61 (h1 : ¬ (6 * 61 + 1).Prime) (_ : ¬ (12 * 61 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 61 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h1
private theorem exists_62 (h1 : ¬ (6 * 62 + 1).Prime) (_ : ¬ (12 * 62 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 62 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h1
private theorem exists_63 (h1 : ¬ (6 * 63 + 1).Prime) (_ : ¬ (12 * 63 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 63 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h1
private theorem exists_64 (_ : ¬ (6 * 64 + 1).Prime) (_ : ¬ (12 * 64 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 64 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨1, 125, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65 (_ : ¬ (6 * 65 + 1).Prime) (_ : ¬ (12 * 65 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 65 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨1, 127, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_66 (h1 : ¬ (6 * 66 + 1).Prime) (_ : ¬ (12 * 66 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 66 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h1
private theorem exists_67 (_ : ¬ (6 * 67 + 1).Prime) (_ : ¬ (12 * 67 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 67 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨2, 130, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_68 (h1 : ¬ (6 * 68 + 1).Prime) (_ : ¬ (12 * 68 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 68 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h1
private theorem exists_69 (_ : ¬ (6 * 69 + 1).Prime) (h2 : ¬ (12 * 69 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 69 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h2
private theorem exists_70 (h1 : ¬ (6 * 70 + 1).Prime) (_ : ¬ (12 * 70 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 70 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h1
private theorem exists_71 (_ : ¬ (6 * 71 + 1).Prime) (_ : ¬ (12 * 71 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 71 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨4, 136, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_72 (h1 : ¬ (6 * 72 + 1).Prime) (_ : ¬ (12 * 72 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 72 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h1
private theorem exists_73 (h1 : ¬ (6 * 73 + 1).Prime) (_ : ¬ (12 * 73 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 73 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h1
private theorem exists_74 (_ : ¬ (6 * 74 + 1).Prime) (h2 : ¬ (12 * 74 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 74 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h2
private theorem exists_75 (_ : ¬ (6 * 75 + 1).Prime) (_ : ¬ (12 * 75 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 75 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨2, 146, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_76 (h1 : ¬ (6 * 76 + 1).Prime) (_ : ¬ (12 * 76 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 76 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h1
private theorem exists_77 (h1 : ¬ (6 * 77 + 1).Prime) (_ : ¬ (12 * 77 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 77 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h1
private theorem exists_78 (_ : ¬ (6 * 78 + 1).Prime) (_ : ¬ (12 * 78 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 78 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨2, 152, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_79 (_ : ¬ (6 * 79 + 1).Prime) (h2 : ¬ (12 * 79 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 79 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h2
private theorem exists_80 (_ : ¬ (6 * 80 + 1).Prime) (_ : ¬ (12 * 80 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 80 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨6, 152, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_81 (h1 : ¬ (6 * 81 + 1).Prime) (_ : ¬ (12 * 81 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 81 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h1
private theorem exists_82 (_ : ¬ (6 * 82 + 1).Prime) (h2 : ¬ (12 * 82 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 82 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h2
private theorem exists_83 (h1 : ¬ (6 * 83 + 1).Prime) (_ : ¬ (12 * 83 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 83 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h1
private theorem exists_84 (_ : ¬ (6 * 84 + 1).Prime) (_ : ¬ (12 * 84 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 84 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨1, 165, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_85 (_ : ¬ (6 * 85 + 1).Prime) (h2 : ¬ (12 * 85 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 85 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h2
private theorem exists_86 (_ : ¬ (6 * 86 + 1).Prime) (h2 : ¬ (12 * 86 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 86 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h2
private theorem exists_87 (h1 : ¬ (6 * 87 + 1).Prime) (_ : ¬ (12 * 87 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 87 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h1
private theorem exists_88 (_ : ¬ (6 * 88 + 1).Prime) (_ : ¬ (12 * 88 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 88 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨0, 174, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_89 (_ : ¬ (6 * 89 + 1).Prime) (_ : ¬ (12 * 89 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 89 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨0, 176, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_90 (h1 : ¬ (6 * 90 + 1).Prime) (_ : ¬ (12 * 90 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 90 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h1
private theorem exists_91 (h1 : ¬ (6 * 91 + 1).Prime) (_ : ¬ (12 * 91 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 91 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h1
private theorem exists_92 (_ : ¬ (6 * 92 + 1).Prime) (h2 : ¬ (12 * 92 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 92 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h2
private theorem exists_93 (_ : ¬ (6 * 93 + 1).Prime) (_ : ¬ (12 * 93 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 93 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨4, 180, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_94 (_ : ¬ (6 * 94 + 1).Prime) (_ : ¬ (12 * 94 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 94 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨0, 186, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_95 (h1 : ¬ (6 * 95 + 1).Prime) (_ : ¬ (12 * 95 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 95 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h1
private theorem exists_96 (h1 : ¬ (6 * 96 + 1).Prime) (_ : ¬ (12 * 96 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 96 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h1
private theorem exists_97 (_ : ¬ (6 * 97 + 1).Prime) (h2 : ¬ (12 * 97 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 97 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h2
private theorem exists_98 (_ : ¬ (6 * 98 + 1).Prime) (_ : ¬ (12 * 98 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 98 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨0, 194, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_99 (_ : ¬ (6 * 99 + 1).Prime) (h2 : ¬ (12 * 99 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 99 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h2
private theorem exists_100 (h1 : ¬ (6 * 100 + 1).Prime) (_ : ¬ (12 * 100 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 100 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h1
private theorem exists_101 (h1 : ¬ (6 * 101 + 1).Prime) (_ : ¬ (12 * 101 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 101 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h1
private theorem exists_102 (h1 : ¬ (6 * 102 + 1).Prime) (_ : ¬ (12 * 102 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 102 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h1
private theorem exists_103 (h1 : ¬ (6 * 103 + 1).Prime) (_ : ¬ (12 * 103 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 103 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h1
private theorem exists_104 (_ : ¬ (6 * 104 + 1).Prime) (_ : ¬ (12 * 104 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 104 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨1, 205, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_105 (h1 : ¬ (6 * 105 + 1).Prime) (_ : ¬ (12 * 105 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 105 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h1
private theorem exists_106 (_ : ¬ (6 * 106 + 1).Prime) (_ : ¬ (12 * 106 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 106 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨5, 205, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_107 (h1 : ¬ (6 * 107 + 1).Prime) (_ : ¬ (12 * 107 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 107 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h1
private theorem exists_108 (_ : ¬ (6 * 108 + 1).Prime) (_ : ¬ (12 * 108 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 108 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨0, 214, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_109 (_ : ¬ (6 * 109 + 1).Prime) (h2 : ¬ (12 * 109 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 109 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h2
private theorem exists_110 (h1 : ¬ (6 * 110 + 1).Prime) (_ : ¬ (12 * 110 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 110 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h1
private theorem exists_111 (_ : ¬ (6 * 111 + 1).Prime) (_ : ¬ (12 * 111 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 111 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨0, 220, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_112 (h1 : ¬ (6 * 112 + 1).Prime) (_ : ¬ (12 * 112 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 112 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h1
private theorem exists_113 (_ : ¬ (6 * 113 + 1).Prime) (_ : ¬ (12 * 113 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 113 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨4, 220, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_114 (_ : ¬ (6 * 114 + 1).Prime) (h2 : ¬ (12 * 114 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 114 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h2
private theorem exists_115 (h1 : ¬ (6 * 115 + 1).Prime) (_ : ¬ (12 * 115 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 115 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h1
private theorem exists_116 (_ : ¬ (6 * 116 + 1).Prime) (_ : ¬ (12 * 116 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 116 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨1, 229, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_117 (_ : ¬ (6 * 117 + 1).Prime) (_ : ¬ (12 * 117 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 117 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨0, 232, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_118 (h1 : ¬ (6 * 118 + 1).Prime) (_ : ¬ (12 * 118 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 118 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h1
private theorem exists_119 (_ : ¬ (6 * 119 + 1).Prime) (h2 : ¬ (12 * 119 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 119 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h2
private theorem exists_120 (_ : ¬ (6 * 120 + 1).Prime) (h2 : ¬ (12 * 120 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 120 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h2
private theorem exists_121 (h1 : ¬ (6 * 121 + 1).Prime) (_ : ¬ (12 * 121 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 121 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h1
private theorem exists_122 (h1 : ¬ (6 * 122 + 1).Prime) (_ : ¬ (12 * 122 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 122 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h1
private theorem exists_123 (h1 : ¬ (6 * 123 + 1).Prime) (_ : ¬ (12 * 123 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 123 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h1
private theorem exists_124 (_ : ¬ (6 * 124 + 1).Prime) (h2 : ¬ (12 * 124 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 124 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h2
private theorem exists_125 (h1 : ¬ (6 * 125 + 1).Prime) (_ : ¬ (12 * 125 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 125 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h1
private theorem exists_126 (h1 : ¬ (6 * 126 + 1).Prime) (_ : ¬ (12 * 126 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 126 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h1
private theorem exists_127 (_ : ¬ (6 * 127 + 1).Prime) (h2 : ¬ (12 * 127 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 127 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h2
private theorem exists_128 (h1 : ¬ (6 * 128 + 1).Prime) (_ : ¬ (12 * 128 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 128 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h1
private theorem exists_129 (_ : ¬ (6 * 129 + 1).Prime) (_ : ¬ (12 * 129 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 129 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨0, 256, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_130 (_ : ¬ (6 * 130 + 1).Prime) (h2 : ¬ (12 * 130 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 130 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h2
private theorem exists_131 (h1 : ¬ (6 * 131 + 1).Prime) (_ : ¬ (12 * 131 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 131 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h1
private theorem exists_132 (_ : ¬ (6 * 132 + 1).Prime) (h2 : ¬ (12 * 132 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 132 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h2
private theorem exists_133 (_ : ¬ (6 * 133 + 1).Prime) (_ : ¬ (12 * 133 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 133 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨2, 262, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_134 (_ : ¬ (6 * 134 + 1).Prime) (h2 : ¬ (12 * 134 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 134 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h2
private theorem exists_135 (h1 : ¬ (6 * 135 + 1).Prime) (_ : ¬ (12 * 135 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 135 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h1
private theorem exists_136 (_ : ¬ (6 * 136 + 1).Prime) (_ : ¬ (12 * 136 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 136 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨0, 270, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_137 (h1 : ¬ (6 * 137 + 1).Prime) (_ : ¬ (12 * 137 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 137 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h1
private theorem exists_138 (h1 : ¬ (6 * 138 + 1).Prime) (_ : ¬ (12 * 138 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 138 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h1
private theorem exists_139 (_ : ¬ (6 * 139 + 1).Prime) (h2 : ¬ (12 * 139 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 139 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h2
private theorem exists_140 (_ : ¬ (6 * 140 + 1).Prime) (_ : ¬ (12 * 140 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 140 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨1, 277, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_141 (_ : ¬ (6 * 141 + 1).Prime) (_ : ¬ (12 * 141 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 141 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨4, 276, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_142 (h1 : ¬ (6 * 142 + 1).Prime) (_ : ¬ (12 * 142 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 142 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h1
private theorem exists_143 (h1 : ¬ (6 * 143 + 1).Prime) (_ : ¬ (12 * 143 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 143 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h1
private theorem exists_144 (_ : ¬ (6 * 144 + 1).Prime) (_ : ¬ (12 * 144 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 144 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨0, 286, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_145 (_ : ¬ (6 * 145 + 1).Prime) (_ : ¬ (12 * 145 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 145 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨2, 286, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_146 (h1 : ¬ (6 * 146 + 1).Prime) (_ : ¬ (12 * 146 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 146 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h1
private theorem exists_147 (h1 : ¬ (6 * 147 + 1).Prime) (_ : ¬ (12 * 147 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 147 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h1
private theorem exists_148 (_ : ¬ (6 * 148 + 1).Prime) (_ : ¬ (12 * 148 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 148 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨2, 292, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_149 (_ : ¬ (6 * 149 + 1).Prime) (h2 : ¬ (12 * 149 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 149 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h2
private theorem exists_150 (_ : ¬ (6 * 150 + 1).Prime) (_ : ¬ (12 * 150 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 150 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨1, 297, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_151 (h1 : ¬ (6 * 151 + 1).Prime) (_ : ¬ (12 * 151 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 151 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h1
private theorem exists_152 (_ : ¬ (6 * 152 + 1).Prime) (h2 : ¬ (12 * 152 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 152 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h2
private theorem exists_153 (h1 : ¬ (6 * 153 + 1).Prime) (_ : ¬ (12 * 153 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 153 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h1
private theorem exists_154 (_ : ¬ (6 * 154 + 1).Prime) (h2 : ¬ (12 * 154 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 154 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h2
private theorem exists_155 (_ : ¬ (6 * 155 + 1).Prime) (_ : ¬ (12 * 155 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 155 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨4, 304, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_156 (h1 : ¬ (6 * 156 + 1).Prime) (_ : ¬ (12 * 156 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 156 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h1
private theorem exists_157 (_ : ¬ (6 * 157 + 1).Prime) (_ : ¬ (12 * 157 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 157 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨0, 312, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_158 (_ : ¬ (6 * 158 + 1).Prime) (_ : ¬ (12 * 158 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 158 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨2, 312, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_159 (_ : ¬ (6 * 159 + 1).Prime) (h2 : ¬ (12 * 159 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 159 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h2
private theorem exists_160 (_ : ¬ (6 * 160 + 1).Prime) (_ : ¬ (12 * 160 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 160 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨6, 312, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_161 (h1 : ¬ (6 * 161 + 1).Prime) (_ : ¬ (12 * 161 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 161 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h1
private theorem exists_162 (_ : ¬ (6 * 162 + 1).Prime) (_ : ¬ (12 * 162 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 162 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨1, 321, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_163 (_ : ¬ (6 * 163 + 1).Prime) (_ : ¬ (12 * 163 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 163 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨0, 324, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_164 (_ : ¬ (6 * 164 + 1).Prime) (_ : ¬ (12 * 164 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 164 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨2, 324, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_165 (h1 : ¬ (6 * 165 + 1).Prime) (_ : ¬ (12 * 165 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 165 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h1
private theorem exists_166 (h1 : ¬ (6 * 166 + 1).Prime) (_ : ¬ (12 * 166 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 166 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h1
private theorem exists_167 (_ : ¬ (6 * 167 + 1).Prime) (h2 : ¬ (12 * 167 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 167 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h2
private theorem exists_168 (h1 : ¬ (6 * 168 + 1).Prime) (_ : ¬ (12 * 168 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 168 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h1
private theorem exists_169 (_ : ¬ (6 * 169 + 1).Prime) (h2 : ¬ (12 * 169 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 169 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h2
private theorem exists_170 (h1 : ¬ (6 * 170 + 1).Prime) (_ : ¬ (12 * 170 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 170 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h1
private theorem exists_171 (_ : ¬ (6 * 171 + 1).Prime) (_ : ¬ (12 * 171 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 171 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨5, 335, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_172 (h1 : ¬ (6 * 172 + 1).Prime) (_ : ¬ (12 * 172 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 172 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h1
private theorem exists_173 (h1 : ¬ (6 * 173 + 1).Prime) (_ : ¬ (12 * 173 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 173 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h1
private theorem exists_174 (_ : ¬ (6 * 174 + 1).Prime) (h2 : ¬ (12 * 174 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 174 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h2
private theorem exists_175 (h1 : ¬ (6 * 175 + 1).Prime) (_ : ¬ (12 * 175 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 175 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h1
private theorem exists_176 (_ : ¬ (6 * 176 + 1).Prime) (h2 : ¬ (12 * 176 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 176 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h2
private theorem exists_177 (h1 : ¬ (6 * 177 + 1).Prime) (_ : ¬ (12 * 177 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 177 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h1
private theorem exists_178 (h1 : ¬ (6 * 178 + 1).Prime) (_ : ¬ (12 * 178 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 178 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h1
private theorem exists_179 (_ : ¬ (6 * 179 + 1).Prime) (_ : ¬ (12 * 179 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 179 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨0, 356, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_180 (_ : ¬ (6 * 180 + 1).Prime) (_ : ¬ (12 * 180 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 180 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨2, 356, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_181 (h1 : ¬ (6 * 181 + 1).Prime) (_ : ¬ (12 * 181 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 181 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h1
private theorem exists_182 (h1 : ¬ (6 * 182 + 1).Prime) (_ : ¬ (12 * 182 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 182 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h1
private theorem exists_183 (_ : ¬ (6 * 183 + 1).Prime) (_ : ¬ (12 * 183 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 183 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨2, 362, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_184 (_ : ¬ (6 * 184 + 1).Prime) (h2 : ¬ (12 * 184 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 184 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h2
private theorem exists_185 (_ : ¬ (6 * 185 + 1).Prime) (_ : ¬ (12 * 185 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 185 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨2, 366, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_186 (h1 : ¬ (6 * 186 + 1).Prime) (_ : ¬ (12 * 186 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 186 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h1
private theorem exists_187 (h1 : ¬ (6 * 187 + 1).Prime) (_ : ¬ (12 * 187 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 187 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h1
private theorem exists_188 (h1 : ¬ (6 * 188 + 1).Prime) (_ : ¬ (12 * 188 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 188 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h1
private theorem exists_189 (_ : ¬ (6 * 189 + 1).Prime) (h2 : ¬ (12 * 189 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 189 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h2
private theorem exists_190 (_ : ¬ (6 * 190 + 1).Prime) (_ : ¬ (12 * 190 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 190 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨1, 377, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_191 (_ : ¬ (6 * 191 + 1).Prime) (_ : ¬ (12 * 191 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 191 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨0, 380, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_192 (h1 : ¬ (6 * 192 + 1).Prime) (_ : ¬ (12 * 192 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 192 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h1
private theorem exists_193 (_ : ¬ (6 * 193 + 1).Prime) (_ : ¬ (12 * 193 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 193 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨0, 384, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_194 (_ : ¬ (6 * 194 + 1).Prime) (_ : ¬ (12 * 194 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 194 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨2, 384, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_195 (h1 : ¬ (6 * 195 + 1).Prime) (_ : ¬ (12 * 195 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 195 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h1
private theorem exists_196 (_ : ¬ (6 * 196 + 1).Prime) (h2 : ¬ (12 * 196 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 196 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h2
private theorem exists_197 (_ : ¬ (6 * 197 + 1).Prime) (_ : ¬ (12 * 197 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 197 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨2, 390, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_198 (_ : ¬ (6 * 198 + 1).Prime) (_ : ¬ (12 * 198 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 198 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨0, 394, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_199 (_ : ¬ (6 * 199 + 1).Prime) (_ : ¬ (12 * 199 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 199 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨0, 396, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_200 (h1 : ¬ (6 * 200 + 1).Prime) (_ : ¬ (12 * 200 - 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 200 ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  absurd (by norm_num) h1
private theorem exists_block_1_20 (k : ℕ) (hlo : 1 ≤ k) (hhi : k ≤ 20) (hnp1 : ¬ (6 * k + 1).Prime) (hnp2 : ¬ (12 * k - 1).Prime) :
    ∃ a b : ℕ, a + b + 2 = 2 * k ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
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
private theorem exists_block_21_40 (k : ℕ) (hlo : 21 ≤ k) (hhi : k ≤ 40) (hnp1 : ¬ (6 * k + 1).Prime) (hnp2 : ¬ (12 * k - 1).Prime) :
    ∃ a b : ℕ, a + b + 2 = 2 * k ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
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
private theorem exists_block_41_60 (k : ℕ) (hlo : 41 ≤ k) (hhi : k ≤ 60) (hnp1 : ¬ (6 * k + 1).Prime) (hnp2 : ¬ (12 * k - 1).Prime) :
    ∃ a b : ℕ, a + b + 2 = 2 * k ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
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
private theorem exists_block_61_80 (k : ℕ) (hlo : 61 ≤ k) (hhi : k ≤ 80) (hnp1 : ¬ (6 * k + 1).Prime) (hnp2 : ¬ (12 * k - 1).Prime) :
    ∃ a b : ℕ, a + b + 2 = 2 * k ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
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
private theorem exists_block_81_100 (k : ℕ) (hlo : 81 ≤ k) (hhi : k ≤ 100) (hnp1 : ¬ (6 * k + 1).Prime) (hnp2 : ¬ (12 * k - 1).Prime) :
    ∃ a b : ℕ, a + b + 2 = 2 * k ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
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
private theorem exists_block_101_120 (k : ℕ) (hlo : 101 ≤ k) (hhi : k ≤ 120) (hnp1 : ¬ (6 * k + 1).Prime) (hnp2 : ¬ (12 * k - 1).Prime) :
    ∃ a b : ℕ, a + b + 2 = 2 * k ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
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
private theorem exists_block_121_140 (k : ℕ) (hlo : 121 ≤ k) (hhi : k ≤ 140) (hnp1 : ¬ (6 * k + 1).Prime) (hnp2 : ¬ (12 * k - 1).Prime) :
    ∃ a b : ℕ, a + b + 2 = 2 * k ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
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
private theorem exists_block_141_160 (k : ℕ) (hlo : 141 ≤ k) (hhi : k ≤ 160) (hnp1 : ¬ (6 * k + 1).Prime) (hnp2 : ¬ (12 * k - 1).Prime) :
    ∃ a b : ℕ, a + b + 2 = 2 * k ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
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
private theorem exists_block_161_180 (k : ℕ) (hlo : 161 ≤ k) (hhi : k ≤ 180) (hnp1 : ¬ (6 * k + 1).Prime) (hnp2 : ¬ (12 * k - 1).Prime) :
    ∃ a b : ℕ, a + b + 2 = 2 * k ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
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
private theorem exists_block_181_200 (k : ℕ) (hlo : 181 ≤ k) (hhi : k ≤ 200) (hnp1 : ¬ (6 * k + 1).Prime) (hnp2 : ¬ (12 * k - 1).Prime) :
    ∃ a b : ℕ, a + b + 2 = 2 * k ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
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

private theorem exists_of_range (k : ℕ) (hn : 0 < k) (hN : k ≤ 200) (hnp1 : ¬ (6 * k + 1).Prime) (hnp2 : ¬ (12 * k - 1).Prime) :
    ∃ a b : ℕ, a + b + 2 = 2 * k ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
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
  ∀ k : ℕ, 0 < k → k ≤ 200 → ¬ (6 * k + 1).Prime → ¬ (12 * k - 1).Prime → ∃ a b : ℕ, a + b + 2 = 2 * k ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime

def H2 : Prop :=
  ∀ k : ℕ, 200 < k → ¬ (6 * k + 1).Prime → ¬ (12 * k - 1).Prime → ∃ a b : ℕ, a + b + 2 = 2 * k ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime

theorem H1_holds : H1 := by
  intro k hk hN hnp1 hnp2
  exact exists_of_range k hk hN hnp1 hnp2

theorem main : H1 → H2 → OMA.R_OeisA105020_conjecture_R1_H2_R1.H2 := by
  intro h1 h2 k hk hnp1 hnp2
  rcases Nat.lt_or_ge 200 k with h | h
  · exact h2 k h hnp1 hnp2
  · exact h1 k hk h hnp1 hnp2

end OMA.R_OeisA105020_conjecture_R1_H2_R1_H2_R1
