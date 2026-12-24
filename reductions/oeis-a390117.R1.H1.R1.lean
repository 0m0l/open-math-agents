import OMAReductions.R_oeis_a390117_R1
import Mathlib

/-
  Every n with 1 ≤ n ≤ 150: unless n = 19, some 0 < k with k^2 ≤ n has 2kn + 1 prime.
  The leftover is every n > 150.
-/

namespace OMA.R_oeis_a390117_R1_H1_R1

private theorem exists_1 (h19 : 1 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 1 ∧ (2 * k * 1 + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2 (h19 : 2 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 2 ∧ (2 * k * 2 + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3 (h19 : 3 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 3 ∧ (2 * k * 3 + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4 (h19 : 4 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 4 ∧ (2 * k * 4 + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5 (h19 : 5 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 5 ∧ (2 * k * 5 + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6 (h19 : 6 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 6 ∧ (2 * k * 6 + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_7 (h19 : 7 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 7 ∧ (2 * k * 7 + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8 (h19 : 8 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 8 ∧ (2 * k * 8 + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9 (h19 : 9 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 9 ∧ (2 * k * 9 + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10 (h19 : 10 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 10 ∧ (2 * k * 10 + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_11 (h19 : 11 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 11 ∧ (2 * k * 11 + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_12 (h19 : 12 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 12 ∧ (2 * k * 12 + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_13 (h19 : 13 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 13 ∧ (2 * k * 13 + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_14 (h19 : 14 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 14 ∧ (2 * k * 14 + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_15 (h19 : 15 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 15 ∧ (2 * k * 15 + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16 (h19 : 16 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 16 ∧ (2 * k * 16 + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17 (h19 : 17 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 17 ∧ (2 * k * 17 + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18 (h19 : 18 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 18 ∧ (2 * k * 18 + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_19 (h19 : 19 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 19 ∧ (2 * k * 19 + 1).Prime :=
  absurd h19 (by decide)
private theorem exists_20 (h19 : 20 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 20 ∧ (2 * k * 20 + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_21 (h19 : 21 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 21 ∧ (2 * k * 21 + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_22 (h19 : 22 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 22 ∧ (2 * k * 22 + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_23 (h19 : 23 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 23 ∧ (2 * k * 23 + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_24 (h19 : 24 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 24 ∧ (2 * k * 24 + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_25 (h19 : 25 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 25 ∧ (2 * k * 25 + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_26 (h19 : 26 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 26 ∧ (2 * k * 26 + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_27 (h19 : 27 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 27 ∧ (2 * k * 27 + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_28 (h19 : 28 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 28 ∧ (2 * k * 28 + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_29 (h19 : 29 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 29 ∧ (2 * k * 29 + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_30 (h19 : 30 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 30 ∧ (2 * k * 30 + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_31 (h19 : 31 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 31 ∧ (2 * k * 31 + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_32 (h19 : 32 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 32 ∧ (2 * k * 32 + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_33 (h19 : 33 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 33 ∧ (2 * k * 33 + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_34 (h19 : 34 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 34 ∧ (2 * k * 34 + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_35 (h19 : 35 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 35 ∧ (2 * k * 35 + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_36 (h19 : 36 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 36 ∧ (2 * k * 36 + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_37 (h19 : 37 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 37 ∧ (2 * k * 37 + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_38 (h19 : 38 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 38 ∧ (2 * k * 38 + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_39 (h19 : 39 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 39 ∧ (2 * k * 39 + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40 (h19 : 40 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 40 ∧ (2 * k * 40 + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_41 (h19 : 41 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 41 ∧ (2 * k * 41 + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_42 (h19 : 42 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 42 ∧ (2 * k * 42 + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_43 (h19 : 43 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 43 ∧ (2 * k * 43 + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_44 (h19 : 44 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 44 ∧ (2 * k * 44 + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_45 (h19 : 45 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 45 ∧ (2 * k * 45 + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_46 (h19 : 46 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 46 ∧ (2 * k * 46 + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_47 (h19 : 47 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 47 ∧ (2 * k * 47 + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48 (h19 : 48 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 48 ∧ (2 * k * 48 + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_49 (h19 : 49 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 49 ∧ (2 * k * 49 + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50 (h19 : 50 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 50 ∧ (2 * k * 50 + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_51 (h19 : 51 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 51 ∧ (2 * k * 51 + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_52 (h19 : 52 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 52 ∧ (2 * k * 52 + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_53 (h19 : 53 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 53 ∧ (2 * k * 53 + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_54 (h19 : 54 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 54 ∧ (2 * k * 54 + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_55 (h19 : 55 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 55 ∧ (2 * k * 55 + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_56 (h19 : 56 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 56 ∧ (2 * k * 56 + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_57 (h19 : 57 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 57 ∧ (2 * k * 57 + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_58 (h19 : 58 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 58 ∧ (2 * k * 58 + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_59 (h19 : 59 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 59 ∧ (2 * k * 59 + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_60 (h19 : 60 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 60 ∧ (2 * k * 60 + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_61 (h19 : 61 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 61 ∧ (2 * k * 61 + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_62 (h19 : 62 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 62 ∧ (2 * k * 62 + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_63 (h19 : 63 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 63 ∧ (2 * k * 63 + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_64 (h19 : 64 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 64 ∧ (2 * k * 64 + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65 (h19 : 65 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 65 ∧ (2 * k * 65 + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_66 (h19 : 66 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 66 ∧ (2 * k * 66 + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_67 (h19 : 67 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 67 ∧ (2 * k * 67 + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_68 (h19 : 68 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 68 ∧ (2 * k * 68 + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_69 (h19 : 69 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 69 ∧ (2 * k * 69 + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_70 (h19 : 70 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 70 ∧ (2 * k * 70 + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_71 (h19 : 71 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 71 ∧ (2 * k * 71 + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_72 (h19 : 72 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 72 ∧ (2 * k * 72 + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_73 (h19 : 73 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 73 ∧ (2 * k * 73 + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_74 (h19 : 74 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 74 ∧ (2 * k * 74 + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_75 (h19 : 75 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 75 ∧ (2 * k * 75 + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_76 (h19 : 76 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 76 ∧ (2 * k * 76 + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_77 (h19 : 77 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 77 ∧ (2 * k * 77 + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_78 (h19 : 78 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 78 ∧ (2 * k * 78 + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_79 (h19 : 79 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 79 ∧ (2 * k * 79 + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80 (h19 : 80 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 80 ∧ (2 * k * 80 + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_81 (h19 : 81 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 81 ∧ (2 * k * 81 + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_82 (h19 : 82 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 82 ∧ (2 * k * 82 + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_83 (h19 : 83 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 83 ∧ (2 * k * 83 + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_84 (h19 : 84 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 84 ∧ (2 * k * 84 + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_85 (h19 : 85 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 85 ∧ (2 * k * 85 + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_86 (h19 : 86 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 86 ∧ (2 * k * 86 + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_87 (h19 : 87 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 87 ∧ (2 * k * 87 + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_88 (h19 : 88 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 88 ∧ (2 * k * 88 + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_89 (h19 : 89 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 89 ∧ (2 * k * 89 + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_90 (h19 : 90 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 90 ∧ (2 * k * 90 + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_91 (h19 : 91 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 91 ∧ (2 * k * 91 + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_92 (h19 : 92 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 92 ∧ (2 * k * 92 + 1).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_93 (h19 : 93 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 93 ∧ (2 * k * 93 + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_94 (h19 : 94 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 94 ∧ (2 * k * 94 + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_95 (h19 : 95 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 95 ∧ (2 * k * 95 + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_96 (h19 : 96 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 96 ∧ (2 * k * 96 + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_97 (h19 : 97 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 97 ∧ (2 * k * 97 + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_98 (h19 : 98 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 98 ∧ (2 * k * 98 + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_99 (h19 : 99 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 99 ∧ (2 * k * 99 + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100 (h19 : 100 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 100 ∧ (2 * k * 100 + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_101 (h19 : 101 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 101 ∧ (2 * k * 101 + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_102 (h19 : 102 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 102 ∧ (2 * k * 102 + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_103 (h19 : 103 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 103 ∧ (2 * k * 103 + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_104 (h19 : 104 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 104 ∧ (2 * k * 104 + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_105 (h19 : 105 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 105 ∧ (2 * k * 105 + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_106 (h19 : 106 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 106 ∧ (2 * k * 106 + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_107 (h19 : 107 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 107 ∧ (2 * k * 107 + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_108 (h19 : 108 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 108 ∧ (2 * k * 108 + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_109 (h19 : 109 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 109 ∧ (2 * k * 109 + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_110 (h19 : 110 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 110 ∧ (2 * k * 110 + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_111 (h19 : 111 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 111 ∧ (2 * k * 111 + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_112 (h19 : 112 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 112 ∧ (2 * k * 112 + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_113 (h19 : 113 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 113 ∧ (2 * k * 113 + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_114 (h19 : 114 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 114 ∧ (2 * k * 114 + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_115 (h19 : 115 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 115 ∧ (2 * k * 115 + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_116 (h19 : 116 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 116 ∧ (2 * k * 116 + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_117 (h19 : 117 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 117 ∧ (2 * k * 117 + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_118 (h19 : 118 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 118 ∧ (2 * k * 118 + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_119 (h19 : 119 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 119 ∧ (2 * k * 119 + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_120 (h19 : 120 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 120 ∧ (2 * k * 120 + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_121 (h19 : 121 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 121 ∧ (2 * k * 121 + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_122 (h19 : 122 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 122 ∧ (2 * k * 122 + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_123 (h19 : 123 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 123 ∧ (2 * k * 123 + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_124 (h19 : 124 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 124 ∧ (2 * k * 124 + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_125 (h19 : 125 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 125 ∧ (2 * k * 125 + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_126 (h19 : 126 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 126 ∧ (2 * k * 126 + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_127 (h19 : 127 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 127 ∧ (2 * k * 127 + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_128 (h19 : 128 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 128 ∧ (2 * k * 128 + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_129 (h19 : 129 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 129 ∧ (2 * k * 129 + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_130 (h19 : 130 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 130 ∧ (2 * k * 130 + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_131 (h19 : 131 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 131 ∧ (2 * k * 131 + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_132 (h19 : 132 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 132 ∧ (2 * k * 132 + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_133 (h19 : 133 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 133 ∧ (2 * k * 133 + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_134 (h19 : 134 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 134 ∧ (2 * k * 134 + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_135 (h19 : 135 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 135 ∧ (2 * k * 135 + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_136 (h19 : 136 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 136 ∧ (2 * k * 136 + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_137 (h19 : 137 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 137 ∧ (2 * k * 137 + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_138 (h19 : 138 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 138 ∧ (2 * k * 138 + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_139 (h19 : 139 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 139 ∧ (2 * k * 139 + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_140 (h19 : 140 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 140 ∧ (2 * k * 140 + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_141 (h19 : 141 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 141 ∧ (2 * k * 141 + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_142 (h19 : 142 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 142 ∧ (2 * k * 142 + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_143 (h19 : 143 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 143 ∧ (2 * k * 143 + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_144 (h19 : 144 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 144 ∧ (2 * k * 144 + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_145 (h19 : 145 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 145 ∧ (2 * k * 145 + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_146 (h19 : 146 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 146 ∧ (2 * k * 146 + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_147 (h19 : 147 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 147 ∧ (2 * k * 147 + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_148 (h19 : 148 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 148 ∧ (2 * k * 148 + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_149 (h19 : 149 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 149 ∧ (2 * k * 149 + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_150 (h19 : 150 ≠ 19) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 150 ∧ (2 * k * 150 + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_1_20 (n : ℕ) (hlo : 1 ≤ n) (hhi : n ≤ 20) (h19 : n ≠ 19) :
    ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ n ∧ (2 * k * n + 1).Prime := by
  interval_cases n
  · exact exists_1 h19
  · exact exists_2 h19
  · exact exists_3 h19
  · exact exists_4 h19
  · exact exists_5 h19
  · exact exists_6 h19
  · exact exists_7 h19
  · exact exists_8 h19
  · exact exists_9 h19
  · exact exists_10 h19
  · exact exists_11 h19
  · exact exists_12 h19
  · exact exists_13 h19
  · exact exists_14 h19
  · exact exists_15 h19
  · exact exists_16 h19
  · exact exists_17 h19
  · exact exists_18 h19
  · exact exists_19 h19
  · exact exists_20 h19
private theorem exists_block_21_40 (n : ℕ) (hlo : 21 ≤ n) (hhi : n ≤ 40) (h19 : n ≠ 19) :
    ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ n ∧ (2 * k * n + 1).Prime := by
  interval_cases n
  · exact exists_21 h19
  · exact exists_22 h19
  · exact exists_23 h19
  · exact exists_24 h19
  · exact exists_25 h19
  · exact exists_26 h19
  · exact exists_27 h19
  · exact exists_28 h19
  · exact exists_29 h19
  · exact exists_30 h19
  · exact exists_31 h19
  · exact exists_32 h19
  · exact exists_33 h19
  · exact exists_34 h19
  · exact exists_35 h19
  · exact exists_36 h19
  · exact exists_37 h19
  · exact exists_38 h19
  · exact exists_39 h19
  · exact exists_40 h19
private theorem exists_block_41_60 (n : ℕ) (hlo : 41 ≤ n) (hhi : n ≤ 60) (h19 : n ≠ 19) :
    ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ n ∧ (2 * k * n + 1).Prime := by
  interval_cases n
  · exact exists_41 h19
  · exact exists_42 h19
  · exact exists_43 h19
  · exact exists_44 h19
  · exact exists_45 h19
  · exact exists_46 h19
  · exact exists_47 h19
  · exact exists_48 h19
  · exact exists_49 h19
  · exact exists_50 h19
  · exact exists_51 h19
  · exact exists_52 h19
  · exact exists_53 h19
  · exact exists_54 h19
  · exact exists_55 h19
  · exact exists_56 h19
  · exact exists_57 h19
  · exact exists_58 h19
  · exact exists_59 h19
  · exact exists_60 h19
private theorem exists_block_61_80 (n : ℕ) (hlo : 61 ≤ n) (hhi : n ≤ 80) (h19 : n ≠ 19) :
    ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ n ∧ (2 * k * n + 1).Prime := by
  interval_cases n
  · exact exists_61 h19
  · exact exists_62 h19
  · exact exists_63 h19
  · exact exists_64 h19
  · exact exists_65 h19
  · exact exists_66 h19
  · exact exists_67 h19
  · exact exists_68 h19
  · exact exists_69 h19
  · exact exists_70 h19
  · exact exists_71 h19
  · exact exists_72 h19
  · exact exists_73 h19
  · exact exists_74 h19
  · exact exists_75 h19
  · exact exists_76 h19
  · exact exists_77 h19
  · exact exists_78 h19
  · exact exists_79 h19
  · exact exists_80 h19
private theorem exists_block_81_100 (n : ℕ) (hlo : 81 ≤ n) (hhi : n ≤ 100) (h19 : n ≠ 19) :
    ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ n ∧ (2 * k * n + 1).Prime := by
  interval_cases n
  · exact exists_81 h19
  · exact exists_82 h19
  · exact exists_83 h19
  · exact exists_84 h19
  · exact exists_85 h19
  · exact exists_86 h19
  · exact exists_87 h19
  · exact exists_88 h19
  · exact exists_89 h19
  · exact exists_90 h19
  · exact exists_91 h19
  · exact exists_92 h19
  · exact exists_93 h19
  · exact exists_94 h19
  · exact exists_95 h19
  · exact exists_96 h19
  · exact exists_97 h19
  · exact exists_98 h19
  · exact exists_99 h19
  · exact exists_100 h19
private theorem exists_block_101_120 (n : ℕ) (hlo : 101 ≤ n) (hhi : n ≤ 120) (h19 : n ≠ 19) :
    ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ n ∧ (2 * k * n + 1).Prime := by
  interval_cases n
  · exact exists_101 h19
  · exact exists_102 h19
  · exact exists_103 h19
  · exact exists_104 h19
  · exact exists_105 h19
  · exact exists_106 h19
  · exact exists_107 h19
  · exact exists_108 h19
  · exact exists_109 h19
  · exact exists_110 h19
  · exact exists_111 h19
  · exact exists_112 h19
  · exact exists_113 h19
  · exact exists_114 h19
  · exact exists_115 h19
  · exact exists_116 h19
  · exact exists_117 h19
  · exact exists_118 h19
  · exact exists_119 h19
  · exact exists_120 h19
private theorem exists_block_121_140 (n : ℕ) (hlo : 121 ≤ n) (hhi : n ≤ 140) (h19 : n ≠ 19) :
    ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ n ∧ (2 * k * n + 1).Prime := by
  interval_cases n
  · exact exists_121 h19
  · exact exists_122 h19
  · exact exists_123 h19
  · exact exists_124 h19
  · exact exists_125 h19
  · exact exists_126 h19
  · exact exists_127 h19
  · exact exists_128 h19
  · exact exists_129 h19
  · exact exists_130 h19
  · exact exists_131 h19
  · exact exists_132 h19
  · exact exists_133 h19
  · exact exists_134 h19
  · exact exists_135 h19
  · exact exists_136 h19
  · exact exists_137 h19
  · exact exists_138 h19
  · exact exists_139 h19
  · exact exists_140 h19
private theorem exists_block_141_150 (n : ℕ) (hlo : 141 ≤ n) (hhi : n ≤ 150) (h19 : n ≠ 19) :
    ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ n ∧ (2 * k * n + 1).Prime := by
  interval_cases n
  · exact exists_141 h19
  · exact exists_142 h19
  · exact exists_143 h19
  · exact exists_144 h19
  · exact exists_145 h19
  · exact exists_146 h19
  · exact exists_147 h19
  · exact exists_148 h19
  · exact exists_149 h19
  · exact exists_150 h19

private theorem exists_of_range (n : ℕ) (hn : 0 < n) (hN : n ≤ 150) (h19 : n ≠ 19) :
    ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ n ∧ (2 * k * n + 1).Prime := by
  rcases Nat.lt_or_ge n 21 with h21 | h21
  · exact exists_block_1_20 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h21) h19
  rcases Nat.lt_or_ge n 41 with h41 | h41
  · exact exists_block_21_40 n h21 (Nat.lt_succ_iff.mp h41) h19
  rcases Nat.lt_or_ge n 61 with h61 | h61
  · exact exists_block_41_60 n h41 (Nat.lt_succ_iff.mp h61) h19
  rcases Nat.lt_or_ge n 81 with h81 | h81
  · exact exists_block_61_80 n h61 (Nat.lt_succ_iff.mp h81) h19
  rcases Nat.lt_or_ge n 101 with h101 | h101
  · exact exists_block_81_100 n h81 (Nat.lt_succ_iff.mp h101) h19
  rcases Nat.lt_or_ge n 121 with h121 | h121
  · exact exists_block_101_120 n h101 (Nat.lt_succ_iff.mp h121) h19
  rcases Nat.lt_or_ge n 141 with h141 | h141
  · exact exists_block_121_140 n h121 (Nat.lt_succ_iff.mp h141) h19
  exact exists_block_141_150 n h141 hN h19

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 150 → n ≠ 19 → ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ n ∧ (2 * k * n + 1).Prime

def H2 : Prop :=
  ∀ n : ℕ, 150 < n → n ≠ 19 → ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ n ∧ (2 * k * n + 1).Prime

theorem H1_holds : H1 := by
  intro n hn hN h19
  exact exists_of_range n hn hN h19

theorem main : H1 → H2 → OMA.R_oeis_a390117_R1.H1 := by
  intro h1 h2 n hl h19
  rcases Nat.lt_or_ge 150 n with h | h
  · exact h2 n h h19
  · exact h1 n hl h h19

end OMA.R_oeis_a390117_R1_H1_R1
