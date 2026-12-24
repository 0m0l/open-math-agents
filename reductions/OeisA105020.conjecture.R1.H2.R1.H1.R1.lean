import OMAReductions.R_OeisA105020_conjecture_R1_H2_R1
import Mathlib

/-
  Every k with 0 < k ≤ 200 and 12*k+1 composite has a + b + 2 = 2*k with 6*a+7 and 6*b+11 prime.
  The leftover is every k > 200.
-/

namespace OMA.R_OeisA105020_conjecture_R1_H2_R1_H1_R1

private theorem exists_1 (hnp : ¬ (12 * 1 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 1 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) hnp
private theorem exists_2 (_ : ¬ (12 * 2 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 2 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  ⟨0, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3 (hnp : ¬ (12 * 3 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 3 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) hnp
private theorem exists_4 (_ : ¬ (12 * 4 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 4 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  ⟨0, 6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5 (hnp : ¬ (12 * 5 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 5 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) hnp
private theorem exists_6 (hnp : ¬ (12 * 6 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 6 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) hnp
private theorem exists_7 (_ : ¬ (12 * 7 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 7 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  ⟨0, 12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8 (hnp : ¬ (12 * 8 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 8 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) hnp
private theorem exists_9 (hnp : ¬ (12 * 9 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 9 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) hnp
private theorem exists_10 (_ : ¬ (12 * 10 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 10 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  ⟨1, 17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_11 (_ : ¬ (12 * 11 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 11 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  ⟨0, 20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_12 (_ : ¬ (12 * 12 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 12 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  ⟨1, 21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_13 (hnp : ¬ (12 * 13 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 13 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) hnp
private theorem exists_14 (_ : ¬ (12 * 14 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 14 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  ⟨0, 26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_15 (hnp : ¬ (12 * 15 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 15 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) hnp
private theorem exists_16 (hnp : ¬ (12 * 16 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 16 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) hnp
private theorem exists_17 (_ : ¬ (12 * 17 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 17 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  ⟨1, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18 (_ : ¬ (12 * 18 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 18 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  ⟨4, 30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_19 (hnp : ¬ (12 * 19 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 19 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) hnp
private theorem exists_20 (hnp : ¬ (12 * 20 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 20 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) hnp
private theorem exists_21 (_ : ¬ (12 * 21 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 21 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  ⟨0, 40, by norm_num, by norm_num, by norm_num⟩
private theorem exists_22 (_ : ¬ (12 * 22 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 22 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  ⟨0, 42, by norm_num, by norm_num, by norm_num⟩
private theorem exists_23 (hnp : ¬ (12 * 23 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 23 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) hnp
private theorem exists_24 (_ : ¬ (12 * 24 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 24 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  ⟨1, 45, by norm_num, by norm_num, by norm_num⟩
private theorem exists_25 (_ : ¬ (12 * 25 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 25 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  ⟨1, 47, by norm_num, by norm_num, by norm_num⟩
private theorem exists_26 (hnp : ¬ (12 * 26 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 26 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) hnp
private theorem exists_27 (_ : ¬ (12 * 27 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 27 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  ⟨1, 51, by norm_num, by norm_num, by norm_num⟩
private theorem exists_28 (hnp : ¬ (12 * 28 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 28 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) hnp
private theorem exists_29 (hnp : ¬ (12 * 29 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 29 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) hnp
private theorem exists_30 (_ : ¬ (12 * 30 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 30 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  ⟨0, 58, by norm_num, by norm_num, by norm_num⟩
private theorem exists_31 (hnp : ¬ (12 * 31 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 31 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) hnp
private theorem exists_32 (_ : ¬ (12 * 32 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 32 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  ⟨0, 62, by norm_num, by norm_num, by norm_num⟩
private theorem exists_33 (hnp : ¬ (12 * 33 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 33 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) hnp
private theorem exists_34 (hnp : ¬ (12 * 34 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 34 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) hnp
private theorem exists_35 (hnp : ¬ (12 * 35 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 35 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) hnp
private theorem exists_36 (hnp : ¬ (12 * 36 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 36 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) hnp
private theorem exists_37 (_ : ¬ (12 * 37 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 37 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  ⟨0, 72, by norm_num, by norm_num, by norm_num⟩
private theorem exists_38 (hnp : ¬ (12 * 38 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 38 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) hnp
private theorem exists_39 (_ : ¬ (12 * 39 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 39 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  ⟨0, 76, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40 (_ : ¬ (12 * 40 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 40 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  ⟨0, 78, by norm_num, by norm_num, by norm_num⟩
private theorem exists_41 (_ : ¬ (12 * 41 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 41 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  ⟨0, 80, by norm_num, by norm_num, by norm_num⟩
private theorem exists_42 (_ : ¬ (12 * 42 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 42 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  ⟨0, 82, by norm_num, by norm_num, by norm_num⟩
private theorem exists_43 (_ : ¬ (12 * 43 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 43 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  ⟨1, 83, by norm_num, by norm_num, by norm_num⟩
private theorem exists_44 (_ : ¬ (12 * 44 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 44 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  ⟨1, 85, by norm_num, by norm_num, by norm_num⟩
private theorem exists_45 (hnp : ¬ (12 * 45 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 45 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) hnp
private theorem exists_46 (_ : ¬ (12 * 46 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 46 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  ⟨5, 85, by norm_num, by norm_num, by norm_num⟩
private theorem exists_47 (_ : ¬ (12 * 47 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 47 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  ⟨0, 92, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48 (hnp : ¬ (12 * 48 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 48 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) hnp
private theorem exists_49 (_ : ¬ (12 * 49 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 49 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  ⟨0, 96, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50 (hnp : ¬ (12 * 50 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 50 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) hnp
private theorem exists_51 (hnp : ¬ (12 * 51 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 51 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) hnp
private theorem exists_52 (_ : ¬ (12 * 52 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 52 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  ⟨1, 101, by norm_num, by norm_num, by norm_num⟩
private theorem exists_53 (_ : ¬ (12 * 53 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 53 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  ⟨6, 98, by norm_num, by norm_num, by norm_num⟩
private theorem exists_54 (_ : ¬ (12 * 54 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 54 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  ⟨0, 106, by norm_num, by norm_num, by norm_num⟩
private theorem exists_55 (hnp : ¬ (12 * 55 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 55 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) hnp
private theorem exists_56 (hnp : ¬ (12 * 56 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 56 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) hnp
private theorem exists_57 (_ : ¬ (12 * 57 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 57 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  ⟨0, 112, by norm_num, by norm_num, by norm_num⟩
private theorem exists_58 (_ : ¬ (12 * 58 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 58 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  ⟨2, 112, by norm_num, by norm_num, by norm_num⟩
private theorem exists_59 (hnp : ¬ (12 * 59 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 59 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) hnp
private theorem exists_60 (_ : ¬ (12 * 60 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 60 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  ⟨0, 118, by norm_num, by norm_num, by norm_num⟩
private theorem exists_61 (hnp : ¬ (12 * 61 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 61 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) hnp
private theorem exists_62 (_ : ¬ (12 * 62 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 62 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  ⟨0, 122, by norm_num, by norm_num, by norm_num⟩
private theorem exists_63 (hnp : ¬ (12 * 63 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 63 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) hnp
private theorem exists_64 (hnp : ¬ (12 * 64 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 64 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) hnp
private theorem exists_65 (_ : ¬ (12 * 65 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 65 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  ⟨1, 127, by norm_num, by norm_num, by norm_num⟩
private theorem exists_66 (_ : ¬ (12 * 66 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 66 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  ⟨5, 125, by norm_num, by norm_num, by norm_num⟩
private theorem exists_67 (_ : ¬ (12 * 67 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 67 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  ⟨1, 131, by norm_num, by norm_num, by norm_num⟩
private theorem exists_68 (_ : ¬ (12 * 68 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 68 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  ⟨1, 133, by norm_num, by norm_num, by norm_num⟩
private theorem exists_69 (hnp : ¬ (12 * 69 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 69 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) hnp
private theorem exists_70 (_ : ¬ (12 * 70 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 70 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  ⟨0, 138, by norm_num, by norm_num, by norm_num⟩
private theorem exists_71 (hnp : ¬ (12 * 71 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 71 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) hnp
private theorem exists_72 (_ : ¬ (12 * 72 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 72 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  ⟨0, 142, by norm_num, by norm_num, by norm_num⟩
private theorem exists_73 (hnp : ¬ (12 * 73 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 73 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) hnp
private theorem exists_74 (_ : ¬ (12 * 74 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 74 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  ⟨0, 146, by norm_num, by norm_num, by norm_num⟩
private theorem exists_75 (_ : ¬ (12 * 75 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 75 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  ⟨2, 146, by norm_num, by norm_num, by norm_num⟩
private theorem exists_76 (_ : ¬ (12 * 76 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 76 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  ⟨0, 150, by norm_num, by norm_num, by norm_num⟩
private theorem exists_77 (_ : ¬ (12 * 77 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 77 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  ⟨2, 150, by norm_num, by norm_num, by norm_num⟩
private theorem exists_78 (hnp : ¬ (12 * 78 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 78 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) hnp
private theorem exists_79 (_ : ¬ (12 * 79 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 79 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  ⟨0, 156, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80 (_ : ¬ (12 * 80 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 80 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  ⟨1, 157, by norm_num, by norm_num, by norm_num⟩
private theorem exists_81 (_ : ¬ (12 * 81 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 81 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  ⟨0, 160, by norm_num, by norm_num, by norm_num⟩
private theorem exists_82 (_ : ¬ (12 * 82 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 82 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  ⟨0, 162, by norm_num, by norm_num, by norm_num⟩
private theorem exists_83 (hnp : ¬ (12 * 83 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 83 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) hnp
private theorem exists_84 (hnp : ¬ (12 * 84 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 84 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) hnp
private theorem exists_85 (hnp : ¬ (12 * 85 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 85 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) hnp
private theorem exists_86 (hnp : ¬ (12 * 86 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 86 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) hnp
private theorem exists_87 (_ : ¬ (12 * 87 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 87 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  ⟨2, 170, by norm_num, by norm_num, by norm_num⟩
private theorem exists_88 (_ : ¬ (12 * 88 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 88 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  ⟨1, 173, by norm_num, by norm_num, by norm_num⟩
private theorem exists_89 (hnp : ¬ (12 * 89 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 89 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) hnp
private theorem exists_90 (_ : ¬ (12 * 90 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 90 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  ⟨5, 173, by norm_num, by norm_num, by norm_num⟩
private theorem exists_91 (hnp : ¬ (12 * 91 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 91 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) hnp
private theorem exists_92 (_ : ¬ (12 * 92 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 92 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  ⟨0, 182, by norm_num, by norm_num, by norm_num⟩
private theorem exists_93 (hnp : ¬ (12 * 93 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 93 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) hnp
private theorem exists_94 (hnp : ¬ (12 * 94 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 94 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) hnp
private theorem exists_95 (_ : ¬ (12 * 95 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 95 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  ⟨5, 183, by norm_num, by norm_num, by norm_num⟩
private theorem exists_96 (hnp : ¬ (12 * 96 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 96 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) hnp
private theorem exists_97 (_ : ¬ (12 * 97 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 97 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  ⟨0, 192, by norm_num, by norm_num, by norm_num⟩
private theorem exists_98 (_ : ¬ (12 * 98 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 98 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  ⟨2, 192, by norm_num, by norm_num, by norm_num⟩
private theorem exists_99 (_ : ¬ (12 * 99 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 99 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  ⟨0, 196, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100 (hnp : ¬ (12 * 100 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 100 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) hnp
private theorem exists_101 (hnp : ¬ (12 * 101 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 101 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) hnp
private theorem exists_102 (_ : ¬ (12 * 102 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 102 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  ⟨0, 202, by norm_num, by norm_num, by norm_num⟩
private theorem exists_103 (hnp : ¬ (12 * 103 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 103 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) hnp
private theorem exists_104 (hnp : ¬ (12 * 104 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 104 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) hnp
private theorem exists_105 (_ : ¬ (12 * 105 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 105 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  ⟨0, 208, by norm_num, by norm_num, by norm_num⟩
private theorem exists_106 (_ : ¬ (12 * 106 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 106 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  ⟨2, 208, by norm_num, by norm_num, by norm_num⟩
private theorem exists_107 (_ : ¬ (12 * 107 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 107 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  ⟨0, 212, by norm_num, by norm_num, by norm_num⟩
private theorem exists_108 (hnp : ¬ (12 * 108 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 108 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) hnp
private theorem exists_109 (_ : ¬ (12 * 109 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 109 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  ⟨0, 216, by norm_num, by norm_num, by norm_num⟩
private theorem exists_110 (hnp : ¬ (12 * 110 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 110 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) hnp
private theorem exists_111 (_ : ¬ (12 * 111 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 111 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  ⟨2, 218, by norm_num, by norm_num, by norm_num⟩
private theorem exists_112 (_ : ¬ (12 * 112 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 112 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  ⟨4, 218, by norm_num, by norm_num, by norm_num⟩
private theorem exists_113 (_ : ¬ (12 * 113 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 113 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  ⟨6, 218, by norm_num, by norm_num, by norm_num⟩
private theorem exists_114 (_ : ¬ (12 * 114 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 114 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  ⟨0, 226, by norm_num, by norm_num, by norm_num⟩
private theorem exists_115 (hnp : ¬ (12 * 115 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 115 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) hnp
private theorem exists_116 (_ : ¬ (12 * 116 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 116 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  ⟨4, 226, by norm_num, by norm_num, by norm_num⟩
private theorem exists_117 (_ : ¬ (12 * 117 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 117 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  ⟨5, 227, by norm_num, by norm_num, by norm_num⟩
private theorem exists_118 (_ : ¬ (12 * 118 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 118 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  ⟨1, 233, by norm_num, by norm_num, by norm_num⟩
private theorem exists_119 (hnp : ¬ (12 * 119 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 119 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) hnp
private theorem exists_120 (_ : ¬ (12 * 120 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 120 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  ⟨0, 238, by norm_num, by norm_num, by norm_num⟩
private theorem exists_121 (hnp : ¬ (12 * 121 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 121 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) hnp
private theorem exists_122 (_ : ¬ (12 * 122 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 122 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  ⟨2, 240, by norm_num, by norm_num, by norm_num⟩
private theorem exists_123 (_ : ¬ (12 * 123 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 123 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  ⟨4, 240, by norm_num, by norm_num, by norm_num⟩
private theorem exists_124 (hnp : ¬ (12 * 124 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 124 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) hnp
private theorem exists_125 (_ : ¬ (12 * 125 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 125 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  ⟨0, 248, by norm_num, by norm_num, by norm_num⟩
private theorem exists_126 (_ : ¬ (12 * 126 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 126 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  ⟨0, 250, by norm_num, by norm_num, by norm_num⟩
private theorem exists_127 (_ : ¬ (12 * 127 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 127 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  ⟨0, 252, by norm_num, by norm_num, by norm_num⟩
private theorem exists_128 (_ : ¬ (12 * 128 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 128 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  ⟨2, 252, by norm_num, by norm_num, by norm_num⟩
private theorem exists_129 (hnp : ¬ (12 * 129 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 129 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) hnp
private theorem exists_130 (_ : ¬ (12 * 130 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 130 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  ⟨0, 258, by norm_num, by norm_num, by norm_num⟩
private theorem exists_131 (_ : ¬ (12 * 131 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 131 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  ⟨0, 260, by norm_num, by norm_num, by norm_num⟩
private theorem exists_132 (_ : ¬ (12 * 132 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 132 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  ⟨0, 262, by norm_num, by norm_num, by norm_num⟩
private theorem exists_133 (hnp : ¬ (12 * 133 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 133 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) hnp
private theorem exists_134 (hnp : ¬ (12 * 134 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 134 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) hnp
private theorem exists_135 (hnp : ¬ (12 * 135 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 135 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) hnp
private theorem exists_136 (_ : ¬ (12 * 136 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 136 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  ⟨2, 268, by norm_num, by norm_num, by norm_num⟩
private theorem exists_137 (_ : ¬ (12 * 137 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 137 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  ⟨1, 271, by norm_num, by norm_num, by norm_num⟩
private theorem exists_138 (hnp : ¬ (12 * 138 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 138 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) hnp
private theorem exists_139 (hnp : ¬ (12 * 139 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 139 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) hnp
private theorem exists_140 (_ : ¬ (12 * 140 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 140 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  ⟨2, 276, by norm_num, by norm_num, by norm_num⟩
private theorem exists_141 (hnp : ¬ (12 * 141 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 141 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) hnp
private theorem exists_142 (_ : ¬ (12 * 142 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 142 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  ⟨1, 281, by norm_num, by norm_num, by norm_num⟩
private theorem exists_143 (_ : ¬ (12 * 143 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 143 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  ⟨1, 283, by norm_num, by norm_num, by norm_num⟩
private theorem exists_144 (_ : ¬ (12 * 144 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 144 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  ⟨1, 285, by norm_num, by norm_num, by norm_num⟩
private theorem exists_145 (hnp : ¬ (12 * 145 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 145 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) hnp
private theorem exists_146 (hnp : ¬ (12 * 146 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 146 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) hnp
private theorem exists_147 (_ : ¬ (12 * 147 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 147 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  ⟨5, 287, by norm_num, by norm_num, by norm_num⟩
private theorem exists_148 (hnp : ¬ (12 * 148 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 148 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) hnp
private theorem exists_149 (hnp : ¬ (12 * 149 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 149 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) hnp
private theorem exists_150 (hnp : ¬ (12 * 150 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 150 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) hnp
private theorem exists_151 (_ : ¬ (12 * 151 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 151 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  ⟨0, 300, by norm_num, by norm_num, by norm_num⟩
private theorem exists_152 (_ : ¬ (12 * 152 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 152 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  ⟨0, 302, by norm_num, by norm_num, by norm_num⟩
private theorem exists_153 (_ : ¬ (12 * 153 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 153 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  ⟨2, 302, by norm_num, by norm_num, by norm_num⟩
private theorem exists_154 (_ : ¬ (12 * 154 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 154 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  ⟨0, 306, by norm_num, by norm_num, by norm_num⟩
private theorem exists_155 (hnp : ¬ (12 * 155 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 155 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) hnp
private theorem exists_156 (hnp : ¬ (12 * 156 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 156 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) hnp
private theorem exists_157 (_ : ¬ (12 * 157 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 157 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  ⟨1, 311, by norm_num, by norm_num, by norm_num⟩
private theorem exists_158 (_ : ¬ (12 * 158 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 158 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  ⟨1, 313, by norm_num, by norm_num, by norm_num⟩
private theorem exists_159 (_ : ¬ (12 * 159 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 159 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  ⟨0, 316, by norm_num, by norm_num, by norm_num⟩
private theorem exists_160 (_ : ¬ (12 * 160 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 160 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  ⟨1, 317, by norm_num, by norm_num, by norm_num⟩
private theorem exists_161 (hnp : ¬ (12 * 161 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 161 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) hnp
private theorem exists_162 (_ : ¬ (12 * 162 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 162 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  ⟨2, 320, by norm_num, by norm_num, by norm_num⟩
private theorem exists_163 (_ : ¬ (12 * 163 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 163 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  ⟨1, 323, by norm_num, by norm_num, by norm_num⟩
private theorem exists_164 (_ : ¬ (12 * 164 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 164 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  ⟨6, 320, by norm_num, by norm_num, by norm_num⟩
private theorem exists_165 (_ : ¬ (12 * 165 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 165 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  ⟨0, 328, by norm_num, by norm_num, by norm_num⟩
private theorem exists_166 (hnp : ¬ (12 * 166 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 166 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) hnp
private theorem exists_167 (_ : ¬ (12 * 167 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 167 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  ⟨0, 332, by norm_num, by norm_num, by norm_num⟩
private theorem exists_168 (hnp : ¬ (12 * 168 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 168 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) hnp
private theorem exists_169 (hnp : ¬ (12 * 169 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 169 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) hnp
private theorem exists_170 (_ : ¬ (12 * 170 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 170 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  ⟨0, 338, by norm_num, by norm_num, by norm_num⟩
private theorem exists_171 (hnp : ¬ (12 * 171 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 171 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) hnp
private theorem exists_172 (_ : ¬ (12 * 172 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 172 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  ⟨0, 342, by norm_num, by norm_num, by norm_num⟩
private theorem exists_173 (_ : ¬ (12 * 173 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 173 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  ⟨1, 343, by norm_num, by norm_num, by norm_num⟩
private theorem exists_174 (hnp : ¬ (12 * 174 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 174 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) hnp
private theorem exists_175 (_ : ¬ (12 * 175 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 175 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  ⟨0, 348, by norm_num, by norm_num, by norm_num⟩
private theorem exists_176 (hnp : ¬ (12 * 176 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 176 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) hnp
private theorem exists_177 (_ : ¬ (12 * 177 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 177 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  ⟨2, 350, by norm_num, by norm_num, by norm_num⟩
private theorem exists_178 (hnp : ¬ (12 * 178 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 178 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) hnp
private theorem exists_179 (_ : ¬ (12 * 179 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 179 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  ⟨1, 355, by norm_num, by norm_num, by norm_num⟩
private theorem exists_180 (hnp : ¬ (12 * 180 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 180 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) hnp
private theorem exists_181 (_ : ¬ (12 * 181 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 181 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  ⟨5, 355, by norm_num, by norm_num, by norm_num⟩
private theorem exists_182 (_ : ¬ (12 * 182 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 182 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  ⟨5, 357, by norm_num, by norm_num, by norm_num⟩
private theorem exists_183 (_ : ¬ (12 * 183 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 183 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  ⟨9, 355, by norm_num, by norm_num, by norm_num⟩
private theorem exists_184 (_ : ¬ (12 * 184 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 184 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  ⟨0, 366, by norm_num, by norm_num, by norm_num⟩
private theorem exists_185 (hnp : ¬ (12 * 185 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 185 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) hnp
private theorem exists_186 (_ : ¬ (12 * 186 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 186 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  ⟨4, 366, by norm_num, by norm_num, by norm_num⟩
private theorem exists_187 (_ : ¬ (12 * 187 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 187 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  ⟨0, 372, by norm_num, by norm_num, by norm_num⟩
private theorem exists_188 (_ : ¬ (12 * 188 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 188 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  ⟨2, 372, by norm_num, by norm_num, by norm_num⟩
private theorem exists_189 (hnp : ¬ (12 * 189 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 189 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) hnp
private theorem exists_190 (hnp : ¬ (12 * 190 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 190 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) hnp
private theorem exists_191 (hnp : ¬ (12 * 191 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 191 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) hnp
private theorem exists_192 (_ : ¬ (12 * 192 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 192 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  ⟨1, 381, by norm_num, by norm_num, by norm_num⟩
private theorem exists_193 (_ : ¬ (12 * 193 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 193 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  ⟨1, 383, by norm_num, by norm_num, by norm_num⟩
private theorem exists_194 (_ : ¬ (12 * 194 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 194 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  ⟨5, 381, by norm_num, by norm_num, by norm_num⟩
private theorem exists_195 (hnp : ¬ (12 * 195 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 195 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) hnp
private theorem exists_196 (_ : ¬ (12 * 196 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 196 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  ⟨0, 390, by norm_num, by norm_num, by norm_num⟩
private theorem exists_197 (_ : ¬ (12 * 197 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 197 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  ⟨1, 391, by norm_num, by norm_num, by norm_num⟩
private theorem exists_198 (hnp : ¬ (12 * 198 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 198 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) hnp
private theorem exists_199 (hnp : ¬ (12 * 199 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 199 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) hnp
private theorem exists_200 (_ : ¬ (12 * 200 + 1).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 200 ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime :=
  ⟨0, 398, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_1_20 (k : ℕ) (hlo : 1 ≤ k) (hhi : k ≤ 20) (hnp : ¬ (12 * k + 1).Prime) :
    ∃ a b : ℕ, a + b + 2 = 2 * k ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime := by
  interval_cases k
  · exact exists_1 hnp
  · exact exists_2 hnp
  · exact exists_3 hnp
  · exact exists_4 hnp
  · exact exists_5 hnp
  · exact exists_6 hnp
  · exact exists_7 hnp
  · exact exists_8 hnp
  · exact exists_9 hnp
  · exact exists_10 hnp
  · exact exists_11 hnp
  · exact exists_12 hnp
  · exact exists_13 hnp
  · exact exists_14 hnp
  · exact exists_15 hnp
  · exact exists_16 hnp
  · exact exists_17 hnp
  · exact exists_18 hnp
  · exact exists_19 hnp
  · exact exists_20 hnp
private theorem exists_block_21_40 (k : ℕ) (hlo : 21 ≤ k) (hhi : k ≤ 40) (hnp : ¬ (12 * k + 1).Prime) :
    ∃ a b : ℕ, a + b + 2 = 2 * k ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime := by
  interval_cases k
  · exact exists_21 hnp
  · exact exists_22 hnp
  · exact exists_23 hnp
  · exact exists_24 hnp
  · exact exists_25 hnp
  · exact exists_26 hnp
  · exact exists_27 hnp
  · exact exists_28 hnp
  · exact exists_29 hnp
  · exact exists_30 hnp
  · exact exists_31 hnp
  · exact exists_32 hnp
  · exact exists_33 hnp
  · exact exists_34 hnp
  · exact exists_35 hnp
  · exact exists_36 hnp
  · exact exists_37 hnp
  · exact exists_38 hnp
  · exact exists_39 hnp
  · exact exists_40 hnp
private theorem exists_block_41_60 (k : ℕ) (hlo : 41 ≤ k) (hhi : k ≤ 60) (hnp : ¬ (12 * k + 1).Prime) :
    ∃ a b : ℕ, a + b + 2 = 2 * k ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime := by
  interval_cases k
  · exact exists_41 hnp
  · exact exists_42 hnp
  · exact exists_43 hnp
  · exact exists_44 hnp
  · exact exists_45 hnp
  · exact exists_46 hnp
  · exact exists_47 hnp
  · exact exists_48 hnp
  · exact exists_49 hnp
  · exact exists_50 hnp
  · exact exists_51 hnp
  · exact exists_52 hnp
  · exact exists_53 hnp
  · exact exists_54 hnp
  · exact exists_55 hnp
  · exact exists_56 hnp
  · exact exists_57 hnp
  · exact exists_58 hnp
  · exact exists_59 hnp
  · exact exists_60 hnp
private theorem exists_block_61_80 (k : ℕ) (hlo : 61 ≤ k) (hhi : k ≤ 80) (hnp : ¬ (12 * k + 1).Prime) :
    ∃ a b : ℕ, a + b + 2 = 2 * k ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime := by
  interval_cases k
  · exact exists_61 hnp
  · exact exists_62 hnp
  · exact exists_63 hnp
  · exact exists_64 hnp
  · exact exists_65 hnp
  · exact exists_66 hnp
  · exact exists_67 hnp
  · exact exists_68 hnp
  · exact exists_69 hnp
  · exact exists_70 hnp
  · exact exists_71 hnp
  · exact exists_72 hnp
  · exact exists_73 hnp
  · exact exists_74 hnp
  · exact exists_75 hnp
  · exact exists_76 hnp
  · exact exists_77 hnp
  · exact exists_78 hnp
  · exact exists_79 hnp
  · exact exists_80 hnp
private theorem exists_block_81_100 (k : ℕ) (hlo : 81 ≤ k) (hhi : k ≤ 100) (hnp : ¬ (12 * k + 1).Prime) :
    ∃ a b : ℕ, a + b + 2 = 2 * k ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime := by
  interval_cases k
  · exact exists_81 hnp
  · exact exists_82 hnp
  · exact exists_83 hnp
  · exact exists_84 hnp
  · exact exists_85 hnp
  · exact exists_86 hnp
  · exact exists_87 hnp
  · exact exists_88 hnp
  · exact exists_89 hnp
  · exact exists_90 hnp
  · exact exists_91 hnp
  · exact exists_92 hnp
  · exact exists_93 hnp
  · exact exists_94 hnp
  · exact exists_95 hnp
  · exact exists_96 hnp
  · exact exists_97 hnp
  · exact exists_98 hnp
  · exact exists_99 hnp
  · exact exists_100 hnp
private theorem exists_block_101_120 (k : ℕ) (hlo : 101 ≤ k) (hhi : k ≤ 120) (hnp : ¬ (12 * k + 1).Prime) :
    ∃ a b : ℕ, a + b + 2 = 2 * k ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime := by
  interval_cases k
  · exact exists_101 hnp
  · exact exists_102 hnp
  · exact exists_103 hnp
  · exact exists_104 hnp
  · exact exists_105 hnp
  · exact exists_106 hnp
  · exact exists_107 hnp
  · exact exists_108 hnp
  · exact exists_109 hnp
  · exact exists_110 hnp
  · exact exists_111 hnp
  · exact exists_112 hnp
  · exact exists_113 hnp
  · exact exists_114 hnp
  · exact exists_115 hnp
  · exact exists_116 hnp
  · exact exists_117 hnp
  · exact exists_118 hnp
  · exact exists_119 hnp
  · exact exists_120 hnp
private theorem exists_block_121_140 (k : ℕ) (hlo : 121 ≤ k) (hhi : k ≤ 140) (hnp : ¬ (12 * k + 1).Prime) :
    ∃ a b : ℕ, a + b + 2 = 2 * k ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime := by
  interval_cases k
  · exact exists_121 hnp
  · exact exists_122 hnp
  · exact exists_123 hnp
  · exact exists_124 hnp
  · exact exists_125 hnp
  · exact exists_126 hnp
  · exact exists_127 hnp
  · exact exists_128 hnp
  · exact exists_129 hnp
  · exact exists_130 hnp
  · exact exists_131 hnp
  · exact exists_132 hnp
  · exact exists_133 hnp
  · exact exists_134 hnp
  · exact exists_135 hnp
  · exact exists_136 hnp
  · exact exists_137 hnp
  · exact exists_138 hnp
  · exact exists_139 hnp
  · exact exists_140 hnp
private theorem exists_block_141_160 (k : ℕ) (hlo : 141 ≤ k) (hhi : k ≤ 160) (hnp : ¬ (12 * k + 1).Prime) :
    ∃ a b : ℕ, a + b + 2 = 2 * k ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime := by
  interval_cases k
  · exact exists_141 hnp
  · exact exists_142 hnp
  · exact exists_143 hnp
  · exact exists_144 hnp
  · exact exists_145 hnp
  · exact exists_146 hnp
  · exact exists_147 hnp
  · exact exists_148 hnp
  · exact exists_149 hnp
  · exact exists_150 hnp
  · exact exists_151 hnp
  · exact exists_152 hnp
  · exact exists_153 hnp
  · exact exists_154 hnp
  · exact exists_155 hnp
  · exact exists_156 hnp
  · exact exists_157 hnp
  · exact exists_158 hnp
  · exact exists_159 hnp
  · exact exists_160 hnp
private theorem exists_block_161_180 (k : ℕ) (hlo : 161 ≤ k) (hhi : k ≤ 180) (hnp : ¬ (12 * k + 1).Prime) :
    ∃ a b : ℕ, a + b + 2 = 2 * k ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime := by
  interval_cases k
  · exact exists_161 hnp
  · exact exists_162 hnp
  · exact exists_163 hnp
  · exact exists_164 hnp
  · exact exists_165 hnp
  · exact exists_166 hnp
  · exact exists_167 hnp
  · exact exists_168 hnp
  · exact exists_169 hnp
  · exact exists_170 hnp
  · exact exists_171 hnp
  · exact exists_172 hnp
  · exact exists_173 hnp
  · exact exists_174 hnp
  · exact exists_175 hnp
  · exact exists_176 hnp
  · exact exists_177 hnp
  · exact exists_178 hnp
  · exact exists_179 hnp
  · exact exists_180 hnp
private theorem exists_block_181_200 (k : ℕ) (hlo : 181 ≤ k) (hhi : k ≤ 200) (hnp : ¬ (12 * k + 1).Prime) :
    ∃ a b : ℕ, a + b + 2 = 2 * k ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime := by
  interval_cases k
  · exact exists_181 hnp
  · exact exists_182 hnp
  · exact exists_183 hnp
  · exact exists_184 hnp
  · exact exists_185 hnp
  · exact exists_186 hnp
  · exact exists_187 hnp
  · exact exists_188 hnp
  · exact exists_189 hnp
  · exact exists_190 hnp
  · exact exists_191 hnp
  · exact exists_192 hnp
  · exact exists_193 hnp
  · exact exists_194 hnp
  · exact exists_195 hnp
  · exact exists_196 hnp
  · exact exists_197 hnp
  · exact exists_198 hnp
  · exact exists_199 hnp
  · exact exists_200 hnp

private theorem exists_of_range (k : ℕ) (hn : 0 < k) (hN : k ≤ 200) (hnp : ¬ (12 * k + 1).Prime) :
    ∃ a b : ℕ, a + b + 2 = 2 * k ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime := by
  rcases Nat.lt_or_ge k 21 with h21 | h21
  · exact exists_block_1_20 k (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h21) hnp
  rcases Nat.lt_or_ge k 41 with h41 | h41
  · exact exists_block_21_40 k h21 (Nat.lt_succ_iff.mp h41) hnp
  rcases Nat.lt_or_ge k 61 with h61 | h61
  · exact exists_block_41_60 k h41 (Nat.lt_succ_iff.mp h61) hnp
  rcases Nat.lt_or_ge k 81 with h81 | h81
  · exact exists_block_61_80 k h61 (Nat.lt_succ_iff.mp h81) hnp
  rcases Nat.lt_or_ge k 101 with h101 | h101
  · exact exists_block_81_100 k h81 (Nat.lt_succ_iff.mp h101) hnp
  rcases Nat.lt_or_ge k 121 with h121 | h121
  · exact exists_block_101_120 k h101 (Nat.lt_succ_iff.mp h121) hnp
  rcases Nat.lt_or_ge k 141 with h141 | h141
  · exact exists_block_121_140 k h121 (Nat.lt_succ_iff.mp h141) hnp
  rcases Nat.lt_or_ge k 161 with h161 | h161
  · exact exists_block_141_160 k h141 (Nat.lt_succ_iff.mp h161) hnp
  rcases Nat.lt_or_ge k 181 with h181 | h181
  · exact exists_block_161_180 k h161 (Nat.lt_succ_iff.mp h181) hnp
  exact exists_block_181_200 k h181 hN hnp

def H1 : Prop :=
  ∀ k : ℕ, 0 < k → k ≤ 200 → ¬ (12 * k + 1).Prime → ∃ a b : ℕ, a + b + 2 = 2 * k ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime

def H2 : Prop :=
  ∀ k : ℕ, 200 < k → ¬ (12 * k + 1).Prime → ∃ a b : ℕ, a + b + 2 = 2 * k ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime

theorem H1_holds : H1 := by
  intro k hk hN hnp
  exact exists_of_range k hk hN hnp

theorem main : H1 → H2 → OMA.R_OeisA105020_conjecture_R1_H2_R1.H1 := by
  intro h1 h2 k hk hnp
  rcases Nat.lt_or_ge 200 k with h | h
  · exact h2 k h hnp
  · exact h1 k hk h hnp

end OMA.R_OeisA105020_conjecture_R1_H2_R1_H1_R1
