import OMAReductions.R_oeis_a343974_R1_H2_R1
import Mathlib

/-
  Explicit witnesses for n ≤ 200 of H2 of oeis-a343974.R1.H2.R1.
  The leftover is the same statement for n > 200.
-/

namespace OMA.R_oeis_a343974_R1_H2_R1_H2_R1

private theorem exists_0 (hnp : ¬ (6 * 0 + 7).Prime) : ∃ a b : ℕ, a + b = 0 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1 (hnp : ¬ (6 * 1 + 7).Prime) : ∃ a b : ℕ, a + b = 1 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_2 (hnp : ¬ (6 * 2 + 7).Prime) : ∃ a b : ℕ, a + b = 2 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_3 (hnp : ¬ (6 * 3 + 7).Prime) : ∃ a b : ℕ, a + b = 3 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4 (hnp : ¬ (6 * 4 + 7).Prime) : ∃ a b : ℕ, a + b = 4 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_5 (hnp : ¬ (6 * 5 + 7).Prime) : ∃ a b : ℕ, a + b = 5 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_6 (hnp : ¬ (6 * 6 + 7).Prime) : ∃ a b : ℕ, a + b = 6 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_7 (hnp : ¬ (6 * 7 + 7).Prime) : ∃ a b : ℕ, a + b = 7 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8 (hnp : ¬ (6 * 8 + 7).Prime) : ∃ a b : ℕ, a + b = 8 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9 (hnp : ¬ (6 * 9 + 7).Prime) : ∃ a b : ℕ, a + b = 9 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_10 (hnp : ¬ (6 * 10 + 7).Prime) : ∃ a b : ℕ, a + b = 10 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_11 (hnp : ¬ (6 * 11 + 7).Prime) : ∃ a b : ℕ, a + b = 11 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_12 (hnp : ¬ (6 * 12 + 7).Prime) : ∃ a b : ℕ, a + b = 12 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_13 (hnp : ¬ (6 * 13 + 7).Prime) : ∃ a b : ℕ, a + b = 13 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_14 (hnp : ¬ (6 * 14 + 7).Prime) : ∃ a b : ℕ, a + b = 14 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 14, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_15 (hnp : ¬ (6 * 15 + 7).Prime) : ∃ a b : ℕ, a + b = 15 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_16 (hnp : ¬ (6 * 16 + 7).Prime) : ∃ a b : ℕ, a + b = 16 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_17 (hnp : ¬ (6 * 17 + 7).Prime) : ∃ a b : ℕ, a + b = 17 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_18 (hnp : ¬ (6 * 18 + 7).Prime) : ∃ a b : ℕ, a + b = 18 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 18, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_19 (hnp : ¬ (6 * 19 + 7).Prime) : ∃ a b : ℕ, a + b = 19 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 18, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20 (hnp : ¬ (6 * 20 + 7).Prime) : ∃ a b : ℕ, a + b = 20 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_21 (hnp : ¬ (6 * 21 + 7).Prime) : ∃ a b : ℕ, a + b = 21 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 21, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_22 (hnp : ¬ (6 * 22 + 7).Prime) : ∃ a b : ℕ, a + b = 22 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_23 (hnp : ¬ (6 * 23 + 7).Prime) : ∃ a b : ℕ, a + b = 23 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 22, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_24 (hnp : ¬ (6 * 24 + 7).Prime) : ∃ a b : ℕ, a + b = 24 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_25 (hnp : ¬ (6 * 25 + 7).Prime) : ∃ a b : ℕ, a + b = 25 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_26 (hnp : ¬ (6 * 26 + 7).Prime) : ∃ a b : ℕ, a + b = 26 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_27 (hnp : ¬ (6 * 27 + 7).Prime) : ∃ a b : ℕ, a + b = 27 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 27, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_28 (hnp : ¬ (6 * 28 + 7).Prime) : ∃ a b : ℕ, a + b = 28 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 28, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_29 (hnp : ¬ (6 * 29 + 7).Prime) : ∃ a b : ℕ, a + b = 29 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_30 (hnp : ¬ (6 * 30 + 7).Prime) : ∃ a b : ℕ, a + b = 30 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 29, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_31 (hnp : ¬ (6 * 31 + 7).Prime) : ∃ a b : ℕ, a + b = 31 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_32 (hnp : ¬ (6 * 32 + 7).Prime) : ∃ a b : ℕ, a + b = 32 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_33 (hnp : ¬ (6 * 33 + 7).Prime) : ∃ a b : ℕ, a + b = 33 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 32, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_34 (hnp : ¬ (6 * 34 + 7).Prime) : ∃ a b : ℕ, a + b = 34 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_35 (hnp : ¬ (6 * 35 + 7).Prime) : ∃ a b : ℕ, a + b = 35 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨4, 31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_36 (hnp : ¬ (6 * 36 + 7).Prime) : ∃ a b : ℕ, a + b = 36 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_37 (hnp : ¬ (6 * 37 + 7).Prime) : ∃ a b : ℕ, a + b = 37 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_38 (hnp : ¬ (6 * 38 + 7).Prime) : ∃ a b : ℕ, a + b = 38 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 38, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_39 (hnp : ¬ (6 * 39 + 7).Prime) : ∃ a b : ℕ, a + b = 39 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_40 (hnp : ¬ (6 * 40 + 7).Prime) : ∃ a b : ℕ, a + b = 40 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 39, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_41 (hnp : ¬ (6 * 41 + 7).Prime) : ∃ a b : ℕ, a + b = 41 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 41, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_42 (hnp : ¬ (6 * 42 + 7).Prime) : ∃ a b : ℕ, a + b = 42 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 42, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_43 (hnp : ¬ (6 * 43 + 7).Prime) : ∃ a b : ℕ, a + b = 43 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 43, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_44 (hnp : ¬ (6 * 44 + 7).Prime) : ∃ a b : ℕ, a + b = 44 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_45 (hnp : ¬ (6 * 45 + 7).Prime) : ∃ a b : ℕ, a + b = 45 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_46 (hnp : ¬ (6 * 46 + 7).Prime) : ∃ a b : ℕ, a + b = 46 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_47 (hnp : ¬ (6 * 47 + 7).Prime) : ∃ a b : ℕ, a + b = 47 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 46, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48 (hnp : ¬ (6 * 48 + 7).Prime) : ∃ a b : ℕ, a + b = 48 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 48, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_49 (hnp : ¬ (6 * 49 + 7).Prime) : ∃ a b : ℕ, a + b = 49 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 48, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50 (hnp : ¬ (6 * 50 + 7).Prime) : ∃ a b : ℕ, a + b = 50 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_51 (hnp : ¬ (6 * 51 + 7).Prime) : ∃ a b : ℕ, a + b = 51 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_52 (hnp : ¬ (6 * 52 + 7).Prime) : ∃ a b : ℕ, a + b = 52 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 52, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_53 (hnp : ¬ (6 * 53 + 7).Prime) : ∃ a b : ℕ, a + b = 53 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 52, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_54 (hnp : ¬ (6 * 54 + 7).Prime) : ∃ a b : ℕ, a + b = 54 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_55 (hnp : ¬ (6 * 55 + 7).Prime) : ∃ a b : ℕ, a + b = 55 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_56 (hnp : ¬ (6 * 56 + 7).Prime) : ∃ a b : ℕ, a + b = 56 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨4, 52, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_57 (hnp : ¬ (6 * 57 + 7).Prime) : ∃ a b : ℕ, a + b = 57 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_58 (hnp : ¬ (6 * 58 + 7).Prime) : ∃ a b : ℕ, a + b = 58 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 58, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_59 (hnp : ¬ (6 * 59 + 7).Prime) : ∃ a b : ℕ, a + b = 59 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 59, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_60 (hnp : ¬ (6 * 60 + 7).Prime) : ∃ a b : ℕ, a + b = 60 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_61 (hnp : ¬ (6 * 61 + 7).Prime) : ∃ a b : ℕ, a + b = 61 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_62 (hnp : ¬ (6 * 62 + 7).Prime) : ∃ a b : ℕ, a + b = 62 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_63 (hnp : ¬ (6 * 63 + 7).Prime) : ∃ a b : ℕ, a + b = 63 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 63, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_64 (hnp : ¬ (6 * 64 + 7).Prime) : ∃ a b : ℕ, a + b = 64 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 64, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65 (hnp : ¬ (6 * 65 + 7).Prime) : ∃ a b : ℕ, a + b = 65 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_66 (hnp : ¬ (6 * 66 + 7).Prime) : ∃ a b : ℕ, a + b = 66 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 66, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_67 (hnp : ¬ (6 * 67 + 7).Prime) : ∃ a b : ℕ, a + b = 67 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_68 (hnp : ¬ (6 * 68 + 7).Prime) : ∃ a b : ℕ, a + b = 68 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 66, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_69 (hnp : ¬ (6 * 69 + 7).Prime) : ∃ a b : ℕ, a + b = 69 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_70 (hnp : ¬ (6 * 70 + 7).Prime) : ∃ a b : ℕ, a + b = 70 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 69, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_71 (hnp : ¬ (6 * 71 + 7).Prime) : ∃ a b : ℕ, a + b = 71 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_72 (hnp : ¬ (6 * 72 + 7).Prime) : ∃ a b : ℕ, a + b = 72 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_73 (hnp : ¬ (6 * 73 + 7).Prime) : ∃ a b : ℕ, a + b = 73 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 73, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_74 (hnp : ¬ (6 * 74 + 7).Prime) : ∃ a b : ℕ, a + b = 74 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 74, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_75 (hnp : ¬ (6 * 75 + 7).Prime) : ∃ a b : ℕ, a + b = 75 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_76 (hnp : ¬ (6 * 76 + 7).Prime) : ∃ a b : ℕ, a + b = 76 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_77 (hnp : ¬ (6 * 77 + 7).Prime) : ∃ a b : ℕ, a + b = 77 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 77, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_78 (hnp : ¬ (6 * 78 + 7).Prime) : ∃ a b : ℕ, a + b = 78 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 77, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_79 (hnp : ¬ (6 * 79 + 7).Prime) : ∃ a b : ℕ, a + b = 79 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 79, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80 (hnp : ¬ (6 * 80 + 7).Prime) : ∃ a b : ℕ, a + b = 80 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_81 (hnp : ¬ (6 * 81 + 7).Prime) : ∃ a b : ℕ, a + b = 81 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 81, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_82 (hnp : ¬ (6 * 82 + 7).Prime) : ∃ a b : ℕ, a + b = 82 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_83 (hnp : ¬ (6 * 83 + 7).Prime) : ∃ a b : ℕ, a + b = 83 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 83, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_84 (hnp : ¬ (6 * 84 + 7).Prime) : ∃ a b : ℕ, a + b = 84 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 84, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_85 (hnp : ¬ (6 * 85 + 7).Prime) : ∃ a b : ℕ, a + b = 85 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 84, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_86 (hnp : ¬ (6 * 86 + 7).Prime) : ∃ a b : ℕ, a + b = 86 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_87 (hnp : ¬ (6 * 87 + 7).Prime) : ∃ a b : ℕ, a + b = 87 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 86, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_88 (hnp : ¬ (6 * 88 + 7).Prime) : ∃ a b : ℕ, a + b = 88 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 86, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_89 (hnp : ¬ (6 * 89 + 7).Prime) : ∃ a b : ℕ, a + b = 89 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_90 (hnp : ¬ (6 * 90 + 7).Prime) : ∃ a b : ℕ, a + b = 90 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_91 (hnp : ¬ (6 * 91 + 7).Prime) : ∃ a b : ℕ, a + b = 91 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨17, 74, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_92 (hnp : ¬ (6 * 92 + 7).Prime) : ∃ a b : ℕ, a + b = 92 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 92, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_93 (hnp : ¬ (6 * 93 + 7).Prime) : ∃ a b : ℕ, a + b = 93 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 93, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_94 (hnp : ¬ (6 * 94 + 7).Prime) : ∃ a b : ℕ, a + b = 94 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_95 (hnp : ¬ (6 * 95 + 7).Prime) : ∃ a b : ℕ, a + b = 95 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_96 (hnp : ¬ (6 * 96 + 7).Prime) : ∃ a b : ℕ, a + b = 96 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 94, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_97 (hnp : ¬ (6 * 97 + 7).Prime) : ∃ a b : ℕ, a + b = 97 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 97, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_98 (hnp : ¬ (6 * 98 + 7).Prime) : ∃ a b : ℕ, a + b = 98 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 98, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_99 (hnp : ¬ (6 * 99 + 7).Prime) : ∃ a b : ℕ, a + b = 99 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_100 (hnp : ¬ (6 * 100 + 7).Prime) : ∃ a b : ℕ, a + b = 100 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_101 (hnp : ¬ (6 * 101 + 7).Prime) : ∃ a b : ℕ, a + b = 101 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_102 (hnp : ¬ (6 * 102 + 7).Prime) : ∃ a b : ℕ, a + b = 102 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_103 (hnp : ¬ (6 * 103 + 7).Prime) : ∃ a b : ℕ, a + b = 103 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 102, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_104 (hnp : ¬ (6 * 104 + 7).Prime) : ∃ a b : ℕ, a + b = 104 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_105 (hnp : ¬ (6 * 105 + 7).Prime) : ∃ a b : ℕ, a + b = 105 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨6, 99, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_106 (hnp : ¬ (6 * 106 + 7).Prime) : ∃ a b : ℕ, a + b = 106 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_107 (hnp : ¬ (6 * 107 + 7).Prime) : ∃ a b : ℕ, a + b = 107 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 107, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_108 (hnp : ¬ (6 * 108 + 7).Prime) : ∃ a b : ℕ, a + b = 108 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 108, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_109 (hnp : ¬ (6 * 109 + 7).Prime) : ∃ a b : ℕ, a + b = 109 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_110 (hnp : ¬ (6 * 110 + 7).Prime) : ∃ a b : ℕ, a + b = 110 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 109, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_111 (hnp : ¬ (6 * 111 + 7).Prime) : ∃ a b : ℕ, a + b = 111 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_112 (hnp : ¬ (6 * 112 + 7).Prime) : ∃ a b : ℕ, a + b = 112 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 112, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_113 (hnp : ¬ (6 * 113 + 7).Prime) : ∃ a b : ℕ, a + b = 113 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 113, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_114 (hnp : ¬ (6 * 114 + 7).Prime) : ∃ a b : ℕ, a + b = 114 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_115 (hnp : ¬ (6 * 115 + 7).Prime) : ∃ a b : ℕ, a + b = 115 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 113, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_116 (hnp : ¬ (6 * 116 + 7).Prime) : ∃ a b : ℕ, a + b = 116 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 116, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_117 (hnp : ¬ (6 * 117 + 7).Prime) : ∃ a b : ℕ, a + b = 117 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_118 (hnp : ¬ (6 * 118 + 7).Prime) : ∃ a b : ℕ, a + b = 118 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 116, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_119 (hnp : ¬ (6 * 119 + 7).Prime) : ∃ a b : ℕ, a + b = 119 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 119, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_120 (hnp : ¬ (6 * 120 + 7).Prime) : ∃ a b : ℕ, a + b = 120 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_121 (hnp : ¬ (6 * 121 + 7).Prime) : ∃ a b : ℕ, a + b = 121 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_122 (hnp : ¬ (6 * 122 + 7).Prime) : ∃ a b : ℕ, a + b = 122 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_123 (hnp : ¬ (6 * 123 + 7).Prime) : ∃ a b : ℕ, a + b = 123 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 123, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_124 (hnp : ¬ (6 * 124 + 7).Prime) : ∃ a b : ℕ, a + b = 124 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_125 (hnp : ¬ (6 * 125 + 7).Prime) : ∃ a b : ℕ, a + b = 125 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_126 (hnp : ¬ (6 * 126 + 7).Prime) : ∃ a b : ℕ, a + b = 126 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 126, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_127 (hnp : ¬ (6 * 127 + 7).Prime) : ∃ a b : ℕ, a + b = 127 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_128 (hnp : ¬ (6 * 128 + 7).Prime) : ∃ a b : ℕ, a + b = 128 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 128, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_129 (hnp : ¬ (6 * 129 + 7).Prime) : ∃ a b : ℕ, a + b = 129 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 128, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_130 (hnp : ¬ (6 * 130 + 7).Prime) : ∃ a b : ℕ, a + b = 130 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_131 (hnp : ¬ (6 * 131 + 7).Prime) : ∃ a b : ℕ, a + b = 131 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨22, 109, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_132 (hnp : ¬ (6 * 132 + 7).Prime) : ∃ a b : ℕ, a + b = 132 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 132, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_133 (hnp : ¬ (6 * 133 + 7).Prime) : ∃ a b : ℕ, a + b = 133 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 132, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_134 (hnp : ¬ (6 * 134 + 7).Prime) : ∃ a b : ℕ, a + b = 134 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_135 (hnp : ¬ (6 * 135 + 7).Prime) : ∃ a b : ℕ, a + b = 135 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 134, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_136 (hnp : ¬ (6 * 136 + 7).Prime) : ∃ a b : ℕ, a + b = 136 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_137 (hnp : ¬ (6 * 137 + 7).Prime) : ∃ a b : ℕ, a + b = 137 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_138 (hnp : ¬ (6 * 138 + 7).Prime) : ∃ a b : ℕ, a + b = 138 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 137, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_139 (hnp : ¬ (6 * 139 + 7).Prime) : ∃ a b : ℕ, a + b = 139 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 139, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_140 (hnp : ¬ (6 * 140 + 7).Prime) : ∃ a b : ℕ, a + b = 140 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 139, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_141 (hnp : ¬ (6 * 141 + 7).Prime) : ∃ a b : ℕ, a + b = 141 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_142 (hnp : ¬ (6 * 142 + 7).Prime) : ∃ a b : ℕ, a + b = 142 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_143 (hnp : ¬ (6 * 143 + 7).Prime) : ∃ a b : ℕ, a + b = 143 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 143, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_144 (hnp : ¬ (6 * 144 + 7).Prime) : ∃ a b : ℕ, a + b = 144 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 143, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_145 (hnp : ¬ (6 * 145 + 7).Prime) : ∃ a b : ℕ, a + b = 145 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_146 (hnp : ¬ (6 * 146 + 7).Prime) : ∃ a b : ℕ, a + b = 146 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_147 (hnp : ¬ (6 * 147 + 7).Prime) : ∃ a b : ℕ, a + b = 147 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 147, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_148 (hnp : ¬ (6 * 148 + 7).Prime) : ∃ a b : ℕ, a + b = 148 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 147, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_149 (hnp : ¬ (6 * 149 + 7).Prime) : ∃ a b : ℕ, a + b = 149 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 147, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_150 (hnp : ¬ (6 * 150 + 7).Prime) : ∃ a b : ℕ, a + b = 150 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_151 (hnp : ¬ (6 * 151 + 7).Prime) : ∃ a b : ℕ, a + b = 151 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_152 (hnp : ¬ (6 * 152 + 7).Prime) : ∃ a b : ℕ, a + b = 152 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_153 (hnp : ¬ (6 * 153 + 7).Prime) : ∃ a b : ℕ, a + b = 153 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_154 (hnp : ¬ (6 * 154 + 7).Prime) : ∃ a b : ℕ, a + b = 154 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 154, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_155 (hnp : ¬ (6 * 155 + 7).Prime) : ∃ a b : ℕ, a + b = 155 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_156 (hnp : ¬ (6 * 156 + 7).Prime) : ∃ a b : ℕ, a + b = 156 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 156, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_157 (hnp : ¬ (6 * 157 + 7).Prime) : ∃ a b : ℕ, a + b = 157 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 157, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_158 (hnp : ¬ (6 * 158 + 7).Prime) : ∃ a b : ℕ, a + b = 158 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 158, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_159 (hnp : ¬ (6 * 159 + 7).Prime) : ∃ a b : ℕ, a + b = 159 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 158, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_160 (hnp : ¬ (6 * 160 + 7).Prime) : ∃ a b : ℕ, a + b = 160 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_161 (hnp : ¬ (6 * 161 + 7).Prime) : ∃ a b : ℕ, a + b = 161 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 161, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_162 (hnp : ¬ (6 * 162 + 7).Prime) : ∃ a b : ℕ, a + b = 162 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 162, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_163 (hnp : ¬ (6 * 163 + 7).Prime) : ∃ a b : ℕ, a + b = 163 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 163, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_164 (hnp : ¬ (6 * 164 + 7).Prime) : ∃ a b : ℕ, a + b = 164 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_165 (hnp : ¬ (6 * 165 + 7).Prime) : ∃ a b : ℕ, a + b = 165 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_166 (hnp : ¬ (6 * 166 + 7).Prime) : ∃ a b : ℕ, a + b = 166 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨4, 162, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_167 (hnp : ¬ (6 * 167 + 7).Prime) : ∃ a b : ℕ, a + b = 167 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_168 (hnp : ¬ (6 * 168 + 7).Prime) : ∃ a b : ℕ, a + b = 168 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 168, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_169 (hnp : ¬ (6 * 169 + 7).Prime) : ∃ a b : ℕ, a + b = 169 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_170 (hnp : ¬ (6 * 170 + 7).Prime) : ∃ a b : ℕ, a + b = 170 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 169, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_171 (hnp : ¬ (6 * 171 + 7).Prime) : ∃ a b : ℕ, a + b = 171 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_172 (hnp : ¬ (6 * 172 + 7).Prime) : ∃ a b : ℕ, a + b = 172 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_173 (hnp : ¬ (6 * 173 + 7).Prime) : ∃ a b : ℕ, a + b = 173 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 171, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_174 (hnp : ¬ (6 * 174 + 7).Prime) : ∃ a b : ℕ, a + b = 174 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_175 (hnp : ¬ (6 * 175 + 7).Prime) : ∃ a b : ℕ, a + b = 175 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 174, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_176 (hnp : ¬ (6 * 176 + 7).Prime) : ∃ a b : ℕ, a + b = 176 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_177 (hnp : ¬ (6 * 177 + 7).Prime) : ∃ a b : ℕ, a + b = 177 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_178 (hnp : ¬ (6 * 178 + 7).Prime) : ∃ a b : ℕ, a + b = 178 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 176, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_179 (hnp : ¬ (6 * 179 + 7).Prime) : ∃ a b : ℕ, a + b = 179 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨11, 168, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_180 (hnp : ¬ (6 * 180 + 7).Prime) : ∃ a b : ℕ, a + b = 180 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_181 (hnp : ¬ (6 * 181 + 7).Prime) : ∃ a b : ℕ, a + b = 181 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_182 (hnp : ¬ (6 * 182 + 7).Prime) : ∃ a b : ℕ, a + b = 182 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 182, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_183 (hnp : ¬ (6 * 183 + 7).Prime) : ∃ a b : ℕ, a + b = 183 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 183, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_184 (hnp : ¬ (6 * 184 + 7).Prime) : ∃ a b : ℕ, a + b = 184 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 184, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_185 (hnp : ¬ (6 * 185 + 7).Prime) : ∃ a b : ℕ, a + b = 185 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_186 (hnp : ¬ (6 * 186 + 7).Prime) : ∃ a b : ℕ, a + b = 186 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_187 (hnp : ¬ (6 * 187 + 7).Prime) : ∃ a b : ℕ, a + b = 187 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_188 (hnp : ¬ (6 * 188 + 7).Prime) : ∃ a b : ℕ, a + b = 188 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨4, 184, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_189 (hnp : ¬ (6 * 189 + 7).Prime) : ∃ a b : ℕ, a + b = 189 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨6, 183, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_190 (hnp : ¬ (6 * 190 + 7).Prime) : ∃ a b : ℕ, a + b = 190 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨6, 184, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_191 (hnp : ¬ (6 * 191 + 7).Prime) : ∃ a b : ℕ, a + b = 191 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_192 (hnp : ¬ (6 * 192 + 7).Prime) : ∃ a b : ℕ, a + b = 192 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 191, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_193 (hnp : ¬ (6 * 193 + 7).Prime) : ∃ a b : ℕ, a + b = 193 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 193, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_194 (hnp : ¬ (6 * 194 + 7).Prime) : ∃ a b : ℕ, a + b = 194 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_195 (hnp : ¬ (6 * 195 + 7).Prime) : ∃ a b : ℕ, a + b = 195 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 193, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_196 (hnp : ¬ (6 * 196 + 7).Prime) : ∃ a b : ℕ, a + b = 196 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 196, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_197 (hnp : ¬ (6 * 197 + 7).Prime) : ∃ a b : ℕ, a + b = 197 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 197, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_198 (hnp : ¬ (6 * 198 + 7).Prime) : ∃ a b : ℕ, a + b = 198 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 198, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_199 (hnp : ¬ (6 * 199 + 7).Prime) : ∃ a b : ℕ, a + b = 199 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_200 (hnp : ¬ (6 * 200 + 7).Prime) : ∃ a b : ℕ, a + b = 200 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 198, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_0_19 (n : ℕ) (hlo : 0 ≤ n) (hhi : n ≤ 19) (hnp : ¬ (6 * n + 7).Prime) :
    ∃ a b : ℕ, a + b = n ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime := by
  interval_cases n
  · exact exists_0 hnp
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
private theorem exists_block_20_39 (n : ℕ) (hlo : 20 ≤ n) (hhi : n ≤ 39) (hnp : ¬ (6 * n + 7).Prime) :
    ∃ a b : ℕ, a + b = n ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime := by
  interval_cases n
  · exact exists_20 hnp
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
private theorem exists_block_40_59 (n : ℕ) (hlo : 40 ≤ n) (hhi : n ≤ 59) (hnp : ¬ (6 * n + 7).Prime) :
    ∃ a b : ℕ, a + b = n ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime := by
  interval_cases n
  · exact exists_40 hnp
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
private theorem exists_block_60_79 (n : ℕ) (hlo : 60 ≤ n) (hhi : n ≤ 79) (hnp : ¬ (6 * n + 7).Prime) :
    ∃ a b : ℕ, a + b = n ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime := by
  interval_cases n
  · exact exists_60 hnp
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
private theorem exists_block_80_99 (n : ℕ) (hlo : 80 ≤ n) (hhi : n ≤ 99) (hnp : ¬ (6 * n + 7).Prime) :
    ∃ a b : ℕ, a + b = n ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime := by
  interval_cases n
  · exact exists_80 hnp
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
private theorem exists_block_100_119 (n : ℕ) (hlo : 100 ≤ n) (hhi : n ≤ 119) (hnp : ¬ (6 * n + 7).Prime) :
    ∃ a b : ℕ, a + b = n ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime := by
  interval_cases n
  · exact exists_100 hnp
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
private theorem exists_block_120_139 (n : ℕ) (hlo : 120 ≤ n) (hhi : n ≤ 139) (hnp : ¬ (6 * n + 7).Prime) :
    ∃ a b : ℕ, a + b = n ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime := by
  interval_cases n
  · exact exists_120 hnp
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
private theorem exists_block_140_159 (n : ℕ) (hlo : 140 ≤ n) (hhi : n ≤ 159) (hnp : ¬ (6 * n + 7).Prime) :
    ∃ a b : ℕ, a + b = n ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime := by
  interval_cases n
  · exact exists_140 hnp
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
private theorem exists_block_160_179 (n : ℕ) (hlo : 160 ≤ n) (hhi : n ≤ 179) (hnp : ¬ (6 * n + 7).Prime) :
    ∃ a b : ℕ, a + b = n ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime := by
  interval_cases n
  · exact exists_160 hnp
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
private theorem exists_block_180_199 (n : ℕ) (hlo : 180 ≤ n) (hhi : n ≤ 199) (hnp : ¬ (6 * n + 7).Prime) :
    ∃ a b : ℕ, a + b = n ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime := by
  interval_cases n
  · exact exists_180 hnp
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
private theorem exists_block_200_200 (n : ℕ) (hlo : 200 ≤ n) (hhi : n ≤ 200) (hnp : ¬ (6 * n + 7).Prime) :
    ∃ a b : ℕ, a + b = n ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime := by
  interval_cases n
  · exact exists_200 hnp

private theorem exists_of_range (n : ℕ) (hlo : 0 ≤ n) (hN : n ≤ 200) (hnp : ¬ (6 * n + 7).Prime) :
    ∃ a b : ℕ, a + b = n ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime := by
  rcases Nat.lt_or_ge n 20 with h20 | h20
  · exact exists_block_0_19 n hlo (Nat.lt_succ_iff.mp h20) hnp
  rcases Nat.lt_or_ge n 40 with h40 | h40
  · exact exists_block_20_39 n h20 (Nat.lt_succ_iff.mp h40) hnp
  rcases Nat.lt_or_ge n 60 with h60 | h60
  · exact exists_block_40_59 n h40 (Nat.lt_succ_iff.mp h60) hnp
  rcases Nat.lt_or_ge n 80 with h80 | h80
  · exact exists_block_60_79 n h60 (Nat.lt_succ_iff.mp h80) hnp
  rcases Nat.lt_or_ge n 100 with h100 | h100
  · exact exists_block_80_99 n h80 (Nat.lt_succ_iff.mp h100) hnp
  rcases Nat.lt_or_ge n 120 with h120 | h120
  · exact exists_block_100_119 n h100 (Nat.lt_succ_iff.mp h120) hnp
  rcases Nat.lt_or_ge n 140 with h140 | h140
  · exact exists_block_120_139 n h120 (Nat.lt_succ_iff.mp h140) hnp
  rcases Nat.lt_or_ge n 160 with h160 | h160
  · exact exists_block_140_159 n h140 (Nat.lt_succ_iff.mp h160) hnp
  rcases Nat.lt_or_ge n 180 with h180 | h180
  · exact exists_block_160_179 n h160 (Nat.lt_succ_iff.mp h180) hnp
  rcases Nat.lt_or_ge n 200 with h200 | h200
  · exact exists_block_180_199 n h180 (Nat.lt_succ_iff.mp h200) hnp
  exact exists_block_200_200 n h200 hN hnp

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 200 → ¬ (6 * n + 7).Prime → ∃ a b : ℕ, a + b = n ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime

def H2 : Prop :=
  ∀ n : ℕ, 200 < n → ¬ (6 * n + 7).Prime → ∃ a b : ℕ, a + b = n ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime

theorem H1_holds : H1 := by
  intro n hhi hnp
  exact exists_of_range n (Nat.zero_le n) hhi hnp

theorem main : H1 → H2 → OMA.R_oeis_a343974_R1_H2_R1.H2 := by
  intro h1 h2 n hnp
  rcases Nat.lt_or_ge 200 n with h | h
  · exact h2 n h hnp
  · exact h1 n h hnp

end OMA.R_oeis_a343974_R1_H2_R1_H2_R1
