import OMAReductions.R_OeisA105020_conjecture_R1_H2_R1
import Mathlib

/-
  Explicit witnesses for 0 ≤ k ≤ 200 of H3 of OeisA105020.conjecture.R1.H2.R1.
  The leftover is the same statement for k > 200.
-/

namespace OMA.R_OeisA105020_conjecture_R1_H2_R1_H3_R1

private theorem exists_0 (h1 : ¬ (6 * 0 + 5).Prime) (h2 : ¬ (12 * 0 + 7).Prime) (h3 : ¬ (12 * 0 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 0 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h1
private theorem exists_1 (h1 : ¬ (6 * 1 + 5).Prime) (h2 : ¬ (12 * 1 + 7).Prime) (h3 : ¬ (12 * 1 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 1 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h1
private theorem exists_2 (h1 : ¬ (6 * 2 + 5).Prime) (h2 : ¬ (12 * 2 + 7).Prime) (h3 : ¬ (12 * 2 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 2 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h1
private theorem exists_3 (h1 : ¬ (6 * 3 + 5).Prime) (h2 : ¬ (12 * 3 + 7).Prime) (h3 : ¬ (12 * 3 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 3 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h1
private theorem exists_4 (h1 : ¬ (6 * 4 + 5).Prime) (h2 : ¬ (12 * 4 + 7).Prime) (h3 : ¬ (12 * 4 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 4 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h1
private theorem exists_5 (h1 : ¬ (6 * 5 + 5).Prime) (h2 : ¬ (12 * 5 + 7).Prime) (h3 : ¬ (12 * 5 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 5 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h2
private theorem exists_6 (h1 : ¬ (6 * 6 + 5).Prime) (h2 : ¬ (12 * 6 + 7).Prime) (h3 : ¬ (12 * 6 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 6 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h1
private theorem exists_7 (h1 : ¬ (6 * 7 + 5).Prime) (h2 : ¬ (12 * 7 + 7).Prime) (h3 : ¬ (12 * 7 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 7 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h1
private theorem exists_8 (h1 : ¬ (6 * 8 + 5).Prime) (h2 : ¬ (12 * 8 + 7).Prime) (h3 : ¬ (12 * 8 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 8 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h1
private theorem exists_9 (h1 : ¬ (6 * 9 + 5).Prime) (h2 : ¬ (12 * 9 + 7).Prime) (h3 : ¬ (12 * 9 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 9 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h1
private theorem exists_10 (h1 : ¬ (6 * 10 + 5).Prime) (h2 : ¬ (12 * 10 + 7).Prime) (h3 : ¬ (12 * 10 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 10 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h2
private theorem exists_11 (h1 : ¬ (6 * 11 + 5).Prime) (h2 : ¬ (12 * 11 + 7).Prime) (h3 : ¬ (12 * 11 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 11 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h1
private theorem exists_12 (h1 : ¬ (6 * 12 + 5).Prime) (h2 : ¬ (12 * 12 + 7).Prime) (h3 : ¬ (12 * 12 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 12 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h2
private theorem exists_13 (h1 : ¬ (6 * 13 + 5).Prime) (h2 : ¬ (12 * 13 + 7).Prime) (h3 : ¬ (12 * 13 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 13 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h1
private theorem exists_14 (h1 : ¬ (6 * 14 + 5).Prime) (h2 : ¬ (12 * 14 + 7).Prime) (h3 : ¬ (12 * 14 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 14 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h1
private theorem exists_15 (h1 : ¬ (6 * 15 + 5).Prime) (h2 : ¬ (12 * 15 + 7).Prime) (h3 : ¬ (12 * 15 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 15 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  ⟨0, 28, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16 (h1 : ¬ (6 * 16 + 5).Prime) (h2 : ¬ (12 * 16 + 7).Prime) (h3 : ¬ (12 * 16 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 16 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h1
private theorem exists_17 (h1 : ¬ (6 * 17 + 5).Prime) (h2 : ¬ (12 * 17 + 7).Prime) (h3 : ¬ (12 * 17 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 17 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h1
private theorem exists_18 (h1 : ¬ (6 * 18 + 5).Prime) (h2 : ¬ (12 * 18 + 7).Prime) (h3 : ¬ (12 * 18 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 18 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h1
private theorem exists_19 (h1 : ¬ (6 * 19 + 5).Prime) (h2 : ¬ (12 * 19 + 7).Prime) (h3 : ¬ (12 * 19 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 19 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h3
private theorem exists_20 (h1 : ¬ (6 * 20 + 5).Prime) (h2 : ¬ (12 * 20 + 7).Prime) (h3 : ¬ (12 * 20 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 20 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  ⟨0, 38, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_21 (h1 : ¬ (6 * 21 + 5).Prime) (h2 : ¬ (12 * 21 + 7).Prime) (h3 : ¬ (12 * 21 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 21 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h1
private theorem exists_22 (h1 : ¬ (6 * 22 + 5).Prime) (h2 : ¬ (12 * 22 + 7).Prime) (h3 : ¬ (12 * 22 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 22 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h1
private theorem exists_23 (h1 : ¬ (6 * 23 + 5).Prime) (h2 : ¬ (12 * 23 + 7).Prime) (h3 : ¬ (12 * 23 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 23 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h2
private theorem exists_24 (h1 : ¬ (6 * 24 + 5).Prime) (h2 : ¬ (12 * 24 + 7).Prime) (h3 : ¬ (12 * 24 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 24 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h1
private theorem exists_25 (h1 : ¬ (6 * 25 + 5).Prime) (h2 : ¬ (12 * 25 + 7).Prime) (h3 : ¬ (12 * 25 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 25 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h2
private theorem exists_26 (h1 : ¬ (6 * 26 + 5).Prime) (h2 : ¬ (12 * 26 + 7).Prime) (h3 : ¬ (12 * 26 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 26 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h3
private theorem exists_27 (h1 : ¬ (6 * 27 + 5).Prime) (h2 : ¬ (12 * 27 + 7).Prime) (h3 : ¬ (12 * 27 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 27 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h1
private theorem exists_28 (h1 : ¬ (6 * 28 + 5).Prime) (h2 : ¬ (12 * 28 + 7).Prime) (h3 : ¬ (12 * 28 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 28 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h1
private theorem exists_29 (h1 : ¬ (6 * 29 + 5).Prime) (h2 : ¬ (12 * 29 + 7).Prime) (h3 : ¬ (12 * 29 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 29 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h1
private theorem exists_30 (h1 : ¬ (6 * 30 + 5).Prime) (h2 : ¬ (12 * 30 + 7).Prime) (h3 : ¬ (12 * 30 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 30 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h2
private theorem exists_31 (h1 : ¬ (6 * 31 + 5).Prime) (h2 : ¬ (12 * 31 + 7).Prime) (h3 : ¬ (12 * 31 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 31 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h1
private theorem exists_32 (h1 : ¬ (6 * 32 + 5).Prime) (h2 : ¬ (12 * 32 + 7).Prime) (h3 : ¬ (12 * 32 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 32 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h1
private theorem exists_33 (h1 : ¬ (6 * 33 + 5).Prime) (h2 : ¬ (12 * 33 + 7).Prime) (h3 : ¬ (12 * 33 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 33 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h3
private theorem exists_34 (h1 : ¬ (6 * 34 + 5).Prime) (h2 : ¬ (12 * 34 + 7).Prime) (h3 : ¬ (12 * 34 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 34 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  ⟨1, 65, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_35 (h1 : ¬ (6 * 35 + 5).Prime) (h2 : ¬ (12 * 35 + 7).Prime) (h3 : ¬ (12 * 35 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 35 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  ⟨0, 68, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_36 (h1 : ¬ (6 * 36 + 5).Prime) (h2 : ¬ (12 * 36 + 7).Prime) (h3 : ¬ (12 * 36 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 36 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h2
private theorem exists_37 (h1 : ¬ (6 * 37 + 5).Prime) (h2 : ¬ (12 * 37 + 7).Prime) (h3 : ¬ (12 * 37 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 37 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h1
private theorem exists_38 (h1 : ¬ (6 * 38 + 5).Prime) (h2 : ¬ (12 * 38 + 7).Prime) (h3 : ¬ (12 * 38 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 38 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h1
private theorem exists_39 (h1 : ¬ (6 * 39 + 5).Prime) (h2 : ¬ (12 * 39 + 7).Prime) (h3 : ¬ (12 * 39 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 39 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h1
private theorem exists_40 (h1 : ¬ (6 * 40 + 5).Prime) (h2 : ¬ (12 * 40 + 7).Prime) (h3 : ¬ (12 * 40 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 40 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h2
private theorem exists_41 (h1 : ¬ (6 * 41 + 5).Prime) (h2 : ¬ (12 * 41 + 7).Prime) (h3 : ¬ (12 * 41 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 41 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h1
private theorem exists_42 (h1 : ¬ (6 * 42 + 5).Prime) (h2 : ¬ (12 * 42 + 7).Prime) (h3 : ¬ (12 * 42 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 42 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h1
private theorem exists_43 (h1 : ¬ (6 * 43 + 5).Prime) (h2 : ¬ (12 * 43 + 7).Prime) (h3 : ¬ (12 * 43 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 43 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h1
private theorem exists_44 (h1 : ¬ (6 * 44 + 5).Prime) (h2 : ¬ (12 * 44 + 7).Prime) (h3 : ¬ (12 * 44 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 44 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h1
private theorem exists_45 (h1 : ¬ (6 * 45 + 5).Prime) (h2 : ¬ (12 * 45 + 7).Prime) (h3 : ¬ (12 * 45 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 45 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h2
private theorem exists_46 (h1 : ¬ (6 * 46 + 5).Prime) (h2 : ¬ (12 * 46 + 7).Prime) (h3 : ¬ (12 * 46 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 46 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h1
private theorem exists_47 (h1 : ¬ (6 * 47 + 5).Prime) (h2 : ¬ (12 * 47 + 7).Prime) (h3 : ¬ (12 * 47 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 47 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h2
private theorem exists_48 (h1 : ¬ (6 * 48 + 5).Prime) (h2 : ¬ (12 * 48 + 7).Prime) (h3 : ¬ (12 * 48 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 48 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h1
private theorem exists_49 (h1 : ¬ (6 * 49 + 5).Prime) (h2 : ¬ (12 * 49 + 7).Prime) (h3 : ¬ (12 * 49 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 49 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h3
private theorem exists_50 (h1 : ¬ (6 * 50 + 5).Prime) (h2 : ¬ (12 * 50 + 7).Prime) (h3 : ¬ (12 * 50 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 50 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h2
private theorem exists_51 (h1 : ¬ (6 * 51 + 5).Prime) (h2 : ¬ (12 * 51 + 7).Prime) (h3 : ¬ (12 * 51 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 51 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h1
private theorem exists_52 (h1 : ¬ (6 * 52 + 5).Prime) (h2 : ¬ (12 * 52 + 7).Prime) (h3 : ¬ (12 * 52 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 52 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h1
private theorem exists_53 (h1 : ¬ (6 * 53 + 5).Prime) (h2 : ¬ (12 * 53 + 7).Prime) (h3 : ¬ (12 * 53 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 53 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h2
private theorem exists_54 (h1 : ¬ (6 * 54 + 5).Prime) (h2 : ¬ (12 * 54 + 7).Prime) (h3 : ¬ (12 * 54 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 54 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h3
private theorem exists_55 (h1 : ¬ (6 * 55 + 5).Prime) (h2 : ¬ (12 * 55 + 7).Prime) (h3 : ¬ (12 * 55 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 55 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  ⟨0, 108, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_56 (h1 : ¬ (6 * 56 + 5).Prime) (h2 : ¬ (12 * 56 + 7).Prime) (h3 : ¬ (12 * 56 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 56 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h3
private theorem exists_57 (h1 : ¬ (6 * 57 + 5).Prime) (h2 : ¬ (12 * 57 + 7).Prime) (h3 : ¬ (12 * 57 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 57 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h1
private theorem exists_58 (h1 : ¬ (6 * 58 + 5).Prime) (h2 : ¬ (12 * 58 + 7).Prime) (h3 : ¬ (12 * 58 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 58 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h1
private theorem exists_59 (h1 : ¬ (6 * 59 + 5).Prime) (h2 : ¬ (12 * 59 + 7).Prime) (h3 : ¬ (12 * 59 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 59 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h1
private theorem exists_60 (h1 : ¬ (6 * 60 + 5).Prime) (h2 : ¬ (12 * 60 + 7).Prime) (h3 : ¬ (12 * 60 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 60 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h2
private theorem exists_61 (h1 : ¬ (6 * 61 + 5).Prime) (h2 : ¬ (12 * 61 + 7).Prime) (h3 : ¬ (12 * 61 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 61 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h2
private theorem exists_62 (h1 : ¬ (6 * 62 + 5).Prime) (h2 : ¬ (12 * 62 + 7).Prime) (h3 : ¬ (12 * 62 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 62 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h2
private theorem exists_63 (h1 : ¬ (6 * 63 + 5).Prime) (h2 : ¬ (12 * 63 + 7).Prime) (h3 : ¬ (12 * 63 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 63 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h1
private theorem exists_64 (h1 : ¬ (6 * 64 + 5).Prime) (h2 : ¬ (12 * 64 + 7).Prime) (h3 : ¬ (12 * 64 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 64 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h1
private theorem exists_65 (h1 : ¬ (6 * 65 + 5).Prime) (h2 : ¬ (12 * 65 + 7).Prime) (h3 : ¬ (12 * 65 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 65 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h2
private theorem exists_66 (h1 : ¬ (6 * 66 + 5).Prime) (h2 : ¬ (12 * 66 + 7).Prime) (h3 : ¬ (12 * 66 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 66 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h1
private theorem exists_67 (h1 : ¬ (6 * 67 + 5).Prime) (h2 : ¬ (12 * 67 + 7).Prime) (h3 : ¬ (12 * 67 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 67 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h2
private theorem exists_68 (h1 : ¬ (6 * 68 + 5).Prime) (h2 : ¬ (12 * 68 + 7).Prime) (h3 : ¬ (12 * 68 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 68 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h2
private theorem exists_69 (h1 : ¬ (6 * 69 + 5).Prime) (h2 : ¬ (12 * 69 + 7).Prime) (h3 : ¬ (12 * 69 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 69 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h1
private theorem exists_70 (h1 : ¬ (6 * 70 + 5).Prime) (h2 : ¬ (12 * 70 + 7).Prime) (h3 : ¬ (12 * 70 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 70 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  ⟨0, 138, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_71 (h1 : ¬ (6 * 71 + 5).Prime) (h2 : ¬ (12 * 71 + 7).Prime) (h3 : ¬ (12 * 71 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 71 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h1
private theorem exists_72 (h1 : ¬ (6 * 72 + 5).Prime) (h2 : ¬ (12 * 72 + 7).Prime) (h3 : ¬ (12 * 72 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 72 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  ⟨0, 142, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_73 (h1 : ¬ (6 * 73 + 5).Prime) (h2 : ¬ (12 * 73 + 7).Prime) (h3 : ¬ (12 * 73 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 73 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h1
private theorem exists_74 (h1 : ¬ (6 * 74 + 5).Prime) (h2 : ¬ (12 * 74 + 7).Prime) (h3 : ¬ (12 * 74 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 74 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h1
private theorem exists_75 (h1 : ¬ (6 * 75 + 5).Prime) (h2 : ¬ (12 * 75 + 7).Prime) (h3 : ¬ (12 * 75 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 75 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h2
private theorem exists_76 (h1 : ¬ (6 * 76 + 5).Prime) (h2 : ¬ (12 * 76 + 7).Prime) (h3 : ¬ (12 * 76 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 76 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h1
private theorem exists_77 (h1 : ¬ (6 * 77 + 5).Prime) (h2 : ¬ (12 * 77 + 7).Prime) (h3 : ¬ (12 * 77 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 77 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h1
private theorem exists_78 (h1 : ¬ (6 * 78 + 5).Prime) (h2 : ¬ (12 * 78 + 7).Prime) (h3 : ¬ (12 * 78 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 78 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h3
private theorem exists_79 (h1 : ¬ (6 * 79 + 5).Prime) (h2 : ¬ (12 * 79 + 7).Prime) (h3 : ¬ (12 * 79 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 79 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h1
private theorem exists_80 (h1 : ¬ (6 * 80 + 5).Prime) (h2 : ¬ (12 * 80 + 7).Prime) (h3 : ¬ (12 * 80 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 80 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h2
private theorem exists_81 (h1 : ¬ (6 * 81 + 5).Prime) (h2 : ¬ (12 * 81 + 7).Prime) (h3 : ¬ (12 * 81 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 81 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h1
private theorem exists_82 (h1 : ¬ (6 * 82 + 5).Prime) (h2 : ¬ (12 * 82 + 7).Prime) (h3 : ¬ (12 * 82 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 82 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h2
private theorem exists_83 (h1 : ¬ (6 * 83 + 5).Prime) (h2 : ¬ (12 * 83 + 7).Prime) (h3 : ¬ (12 * 83 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 83 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h1
private theorem exists_84 (h1 : ¬ (6 * 84 + 5).Prime) (h2 : ¬ (12 * 84 + 7).Prime) (h3 : ¬ (12 * 84 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 84 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h1
private theorem exists_85 (h1 : ¬ (6 * 85 + 5).Prime) (h2 : ¬ (12 * 85 + 7).Prime) (h3 : ¬ (12 * 85 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 85 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  ⟨0, 168, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_86 (h1 : ¬ (6 * 86 + 5).Prime) (h2 : ¬ (12 * 86 + 7).Prime) (h3 : ¬ (12 * 86 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 86 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h1
private theorem exists_87 (h1 : ¬ (6 * 87 + 5).Prime) (h2 : ¬ (12 * 87 + 7).Prime) (h3 : ¬ (12 * 87 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 87 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h2
private theorem exists_88 (h1 : ¬ (6 * 88 + 5).Prime) (h2 : ¬ (12 * 88 + 7).Prime) (h3 : ¬ (12 * 88 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 88 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h2
private theorem exists_89 (h1 : ¬ (6 * 89 + 5).Prime) (h2 : ¬ (12 * 89 + 7).Prime) (h3 : ¬ (12 * 89 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 89 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  ⟨1, 175, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_90 (h1 : ¬ (6 * 90 + 5).Prime) (h2 : ¬ (12 * 90 + 7).Prime) (h3 : ¬ (12 * 90 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 90 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h2
private theorem exists_91 (h1 : ¬ (6 * 91 + 5).Prime) (h2 : ¬ (12 * 91 + 7).Prime) (h3 : ¬ (12 * 91 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 91 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h3
private theorem exists_92 (h1 : ¬ (6 * 92 + 5).Prime) (h2 : ¬ (12 * 92 + 7).Prime) (h3 : ¬ (12 * 92 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 92 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h1
private theorem exists_93 (h1 : ¬ (6 * 93 + 5).Prime) (h2 : ¬ (12 * 93 + 7).Prime) (h3 : ¬ (12 * 93 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 93 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h1
private theorem exists_94 (h1 : ¬ (6 * 94 + 5).Prime) (h2 : ¬ (12 * 94 + 7).Prime) (h3 : ¬ (12 * 94 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 94 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h1
private theorem exists_95 (h1 : ¬ (6 * 95 + 5).Prime) (h2 : ¬ (12 * 95 + 7).Prime) (h3 : ¬ (12 * 95 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 95 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  ⟨5, 183, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_96 (h1 : ¬ (6 * 96 + 5).Prime) (h2 : ¬ (12 * 96 + 7).Prime) (h3 : ¬ (12 * 96 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 96 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  ⟨0, 190, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_97 (h1 : ¬ (6 * 97 + 5).Prime) (h2 : ¬ (12 * 97 + 7).Prime) (h3 : ¬ (12 * 97 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 97 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h1
private theorem exists_98 (h1 : ¬ (6 * 98 + 5).Prime) (h2 : ¬ (12 * 98 + 7).Prime) (h3 : ¬ (12 * 98 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 98 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h1
private theorem exists_99 (h1 : ¬ (6 * 99 + 5).Prime) (h2 : ¬ (12 * 99 + 7).Prime) (h3 : ¬ (12 * 99 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 99 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h1
private theorem exists_100 (h1 : ¬ (6 * 100 + 5).Prime) (h2 : ¬ (12 * 100 + 7).Prime) (h3 : ¬ (12 * 100 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 100 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  ⟨1, 197, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_101 (h1 : ¬ (6 * 101 + 5).Prime) (h2 : ¬ (12 * 101 + 7).Prime) (h3 : ¬ (12 * 101 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 101 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h3
private theorem exists_102 (h1 : ¬ (6 * 102 + 5).Prime) (h2 : ¬ (12 * 102 + 7).Prime) (h3 : ¬ (12 * 102 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 102 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h1
private theorem exists_103 (h1 : ¬ (6 * 103 + 5).Prime) (h2 : ¬ (12 * 103 + 7).Prime) (h3 : ¬ (12 * 103 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 103 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  ⟨1, 203, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_104 (h1 : ¬ (6 * 104 + 5).Prime) (h2 : ¬ (12 * 104 + 7).Prime) (h3 : ¬ (12 * 104 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 104 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  ⟨3, 203, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_105 (h1 : ¬ (6 * 105 + 5).Prime) (h2 : ¬ (12 * 105 + 7).Prime) (h3 : ¬ (12 * 105 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 105 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  ⟨0, 208, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_106 (h1 : ¬ (6 * 106 + 5).Prime) (h2 : ¬ (12 * 106 + 7).Prime) (h3 : ¬ (12 * 106 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 106 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h1
private theorem exists_107 (h1 : ¬ (6 * 107 + 5).Prime) (h2 : ¬ (12 * 107 + 7).Prime) (h3 : ¬ (12 * 107 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 107 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h1
private theorem exists_108 (h1 : ¬ (6 * 108 + 5).Prime) (h2 : ¬ (12 * 108 + 7).Prime) (h3 : ¬ (12 * 108 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 108 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h1
private theorem exists_109 (h1 : ¬ (6 * 109 + 5).Prime) (h2 : ¬ (12 * 109 + 7).Prime) (h3 : ¬ (12 * 109 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 109 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h1
private theorem exists_110 (h1 : ¬ (6 * 110 + 5).Prime) (h2 : ¬ (12 * 110 + 7).Prime) (h3 : ¬ (12 * 110 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 110 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h2
private theorem exists_111 (h1 : ¬ (6 * 111 + 5).Prime) (h2 : ¬ (12 * 111 + 7).Prime) (h3 : ¬ (12 * 111 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 111 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  ⟨2, 218, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_112 (h1 : ¬ (6 * 112 + 5).Prime) (h2 : ¬ (12 * 112 + 7).Prime) (h3 : ¬ (12 * 112 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 112 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h1
private theorem exists_113 (h1 : ¬ (6 * 113 + 5).Prime) (h2 : ¬ (12 * 113 + 7).Prime) (h3 : ¬ (12 * 113 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 113 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h1
private theorem exists_114 (h1 : ¬ (6 * 114 + 5).Prime) (h2 : ¬ (12 * 114 + 7).Prime) (h3 : ¬ (12 * 114 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 114 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h3
private theorem exists_115 (h1 : ¬ (6 * 115 + 5).Prime) (h2 : ¬ (12 * 115 + 7).Prime) (h3 : ¬ (12 * 115 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 115 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  ⟨1, 227, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_116 (h1 : ¬ (6 * 116 + 5).Prime) (h2 : ¬ (12 * 116 + 7).Prime) (h3 : ¬ (12 * 116 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 116 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h1
private theorem exists_117 (h1 : ¬ (6 * 117 + 5).Prime) (h2 : ¬ (12 * 117 + 7).Prime) (h3 : ¬ (12 * 117 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 117 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h3
private theorem exists_118 (h1 : ¬ (6 * 118 + 5).Prime) (h2 : ¬ (12 * 118 + 7).Prime) (h3 : ¬ (12 * 118 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 118 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h2
private theorem exists_119 (h1 : ¬ (6 * 119 + 5).Prime) (h2 : ¬ (12 * 119 + 7).Prime) (h3 : ¬ (12 * 119 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 119 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h1
private theorem exists_120 (h1 : ¬ (6 * 120 + 5).Prime) (h2 : ¬ (12 * 120 + 7).Prime) (h3 : ¬ (12 * 120 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 120 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h2
private theorem exists_121 (h1 : ¬ (6 * 121 + 5).Prime) (h2 : ¬ (12 * 121 + 7).Prime) (h3 : ¬ (12 * 121 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 121 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h2
private theorem exists_122 (h1 : ¬ (6 * 122 + 5).Prime) (h2 : ¬ (12 * 122 + 7).Prime) (h3 : ¬ (12 * 122 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 122 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h2
private theorem exists_123 (h1 : ¬ (6 * 123 + 5).Prime) (h2 : ¬ (12 * 123 + 7).Prime) (h3 : ¬ (12 * 123 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 123 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h1
private theorem exists_124 (h1 : ¬ (6 * 124 + 5).Prime) (h2 : ¬ (12 * 124 + 7).Prime) (h3 : ¬ (12 * 124 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 124 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h3
private theorem exists_125 (h1 : ¬ (6 * 125 + 5).Prime) (h2 : ¬ (12 * 125 + 7).Prime) (h3 : ¬ (12 * 125 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 125 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  ⟨0, 248, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_126 (h1 : ¬ (6 * 126 + 5).Prime) (h2 : ¬ (12 * 126 + 7).Prime) (h3 : ¬ (12 * 126 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 126 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h1
private theorem exists_127 (h1 : ¬ (6 * 127 + 5).Prime) (h2 : ¬ (12 * 127 + 7).Prime) (h3 : ¬ (12 * 127 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 127 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h2
private theorem exists_128 (h1 : ¬ (6 * 128 + 5).Prime) (h2 : ¬ (12 * 128 + 7).Prime) (h3 : ¬ (12 * 128 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 128 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h1
private theorem exists_129 (h1 : ¬ (6 * 129 + 5).Prime) (h2 : ¬ (12 * 129 + 7).Prime) (h3 : ¬ (12 * 129 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 129 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h3
private theorem exists_130 (h1 : ¬ (6 * 130 + 5).Prime) (h2 : ¬ (12 * 130 + 7).Prime) (h3 : ¬ (12 * 130 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 130 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h2
private theorem exists_131 (h1 : ¬ (6 * 131 + 5).Prime) (h2 : ¬ (12 * 131 + 7).Prime) (h3 : ¬ (12 * 131 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 131 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h2
private theorem exists_132 (h1 : ¬ (6 * 132 + 5).Prime) (h2 : ¬ (12 * 132 + 7).Prime) (h3 : ¬ (12 * 132 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 132 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h1
private theorem exists_133 (h1 : ¬ (6 * 133 + 5).Prime) (h2 : ¬ (12 * 133 + 7).Prime) (h3 : ¬ (12 * 133 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 133 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h3
private theorem exists_134 (h1 : ¬ (6 * 134 + 5).Prime) (h2 : ¬ (12 * 134 + 7).Prime) (h3 : ¬ (12 * 134 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 134 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h1
private theorem exists_135 (h1 : ¬ (6 * 135 + 5).Prime) (h2 : ¬ (12 * 135 + 7).Prime) (h3 : ¬ (12 * 135 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 135 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h2
private theorem exists_136 (h1 : ¬ (6 * 136 + 5).Prime) (h2 : ¬ (12 * 136 + 7).Prime) (h3 : ¬ (12 * 136 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 136 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h1
private theorem exists_137 (h1 : ¬ (6 * 137 + 5).Prime) (h2 : ¬ (12 * 137 + 7).Prime) (h3 : ¬ (12 * 137 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 137 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h1
private theorem exists_138 (h1 : ¬ (6 * 138 + 5).Prime) (h2 : ¬ (12 * 138 + 7).Prime) (h3 : ¬ (12 * 138 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 138 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h2
private theorem exists_139 (h1 : ¬ (6 * 139 + 5).Prime) (h2 : ¬ (12 * 139 + 7).Prime) (h3 : ¬ (12 * 139 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 139 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h1
private theorem exists_140 (h1 : ¬ (6 * 140 + 5).Prime) (h2 : ¬ (12 * 140 + 7).Prime) (h3 : ¬ (12 * 140 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 140 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  ⟨2, 276, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_141 (h1 : ¬ (6 * 141 + 5).Prime) (h2 : ¬ (12 * 141 + 7).Prime) (h3 : ¬ (12 * 141 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 141 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h2
private theorem exists_142 (h1 : ¬ (6 * 142 + 5).Prime) (h2 : ¬ (12 * 142 + 7).Prime) (h3 : ¬ (12 * 142 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 142 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h1
private theorem exists_143 (h1 : ¬ (6 * 143 + 5).Prime) (h2 : ¬ (12 * 143 + 7).Prime) (h3 : ¬ (12 * 143 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 143 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h1
private theorem exists_144 (h1 : ¬ (6 * 144 + 5).Prime) (h2 : ¬ (12 * 144 + 7).Prime) (h3 : ¬ (12 * 144 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 144 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h3
private theorem exists_145 (h1 : ¬ (6 * 145 + 5).Prime) (h2 : ¬ (12 * 145 + 7).Prime) (h3 : ¬ (12 * 145 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 145 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h2
private theorem exists_146 (h1 : ¬ (6 * 146 + 5).Prime) (h2 : ¬ (12 * 146 + 7).Prime) (h3 : ¬ (12 * 146 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 146 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h1
private theorem exists_147 (h1 : ¬ (6 * 147 + 5).Prime) (h2 : ¬ (12 * 147 + 7).Prime) (h3 : ¬ (12 * 147 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 147 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h1
private theorem exists_148 (h1 : ¬ (6 * 148 + 5).Prime) (h2 : ¬ (12 * 148 + 7).Prime) (h3 : ¬ (12 * 148 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 148 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h2
private theorem exists_149 (h1 : ¬ (6 * 149 + 5).Prime) (h2 : ¬ (12 * 149 + 7).Prime) (h3 : ¬ (12 * 149 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 149 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  ⟨0, 296, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_150 (h1 : ¬ (6 * 150 + 5).Prime) (h2 : ¬ (12 * 150 + 7).Prime) (h3 : ¬ (12 * 150 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 150 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  ⟨2, 296, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_151 (h1 : ¬ (6 * 151 + 5).Prime) (h2 : ¬ (12 * 151 + 7).Prime) (h3 : ¬ (12 * 151 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 151 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h1
private theorem exists_152 (h1 : ¬ (6 * 152 + 5).Prime) (h2 : ¬ (12 * 152 + 7).Prime) (h3 : ¬ (12 * 152 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 152 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h2
private theorem exists_153 (h1 : ¬ (6 * 153 + 5).Prime) (h2 : ¬ (12 * 153 + 7).Prime) (h3 : ¬ (12 * 153 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 153 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  ⟨2, 302, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_154 (h1 : ¬ (6 * 154 + 5).Prime) (h2 : ¬ (12 * 154 + 7).Prime) (h3 : ¬ (12 * 154 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 154 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h1
private theorem exists_155 (h1 : ¬ (6 * 155 + 5).Prime) (h2 : ¬ (12 * 155 + 7).Prime) (h3 : ¬ (12 * 155 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 155 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h2
private theorem exists_156 (h1 : ¬ (6 * 156 + 5).Prime) (h2 : ¬ (12 * 156 + 7).Prime) (h3 : ¬ (12 * 156 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 156 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h1
private theorem exists_157 (h1 : ¬ (6 * 157 + 5).Prime) (h2 : ¬ (12 * 157 + 7).Prime) (h3 : ¬ (12 * 157 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 157 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h1
private theorem exists_158 (h1 : ¬ (6 * 158 + 5).Prime) (h2 : ¬ (12 * 158 + 7).Prime) (h3 : ¬ (12 * 158 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 158 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h1
private theorem exists_159 (h1 : ¬ (6 * 159 + 5).Prime) (h2 : ¬ (12 * 159 + 7).Prime) (h3 : ¬ (12 * 159 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 159 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h3
private theorem exists_160 (h1 : ¬ (6 * 160 + 5).Prime) (h2 : ¬ (12 * 160 + 7).Prime) (h3 : ¬ (12 * 160 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 160 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  ⟨1, 317, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_161 (h1 : ¬ (6 * 161 + 5).Prime) (h2 : ¬ (12 * 161 + 7).Prime) (h3 : ¬ (12 * 161 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 161 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h1
private theorem exists_162 (h1 : ¬ (6 * 162 + 5).Prime) (h2 : ¬ (12 * 162 + 7).Prime) (h3 : ¬ (12 * 162 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 162 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h1
private theorem exists_163 (h1 : ¬ (6 * 163 + 5).Prime) (h2 : ¬ (12 * 163 + 7).Prime) (h3 : ¬ (12 * 163 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 163 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h1
private theorem exists_164 (h1 : ¬ (6 * 164 + 5).Prime) (h2 : ¬ (12 * 164 + 7).Prime) (h3 : ¬ (12 * 164 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 164 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h3
private theorem exists_165 (h1 : ¬ (6 * 165 + 5).Prime) (h2 : ¬ (12 * 165 + 7).Prime) (h3 : ¬ (12 * 165 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 165 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h2
private theorem exists_166 (h1 : ¬ (6 * 166 + 5).Prime) (h2 : ¬ (12 * 166 + 7).Prime) (h3 : ¬ (12 * 166 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 166 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h2
private theorem exists_167 (h1 : ¬ (6 * 167 + 5).Prime) (h2 : ¬ (12 * 167 + 7).Prime) (h3 : ¬ (12 * 167 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 167 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h2
private theorem exists_168 (h1 : ¬ (6 * 168 + 5).Prime) (h2 : ¬ (12 * 168 + 7).Prime) (h3 : ¬ (12 * 168 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 168 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h1
private theorem exists_169 (h1 : ¬ (6 * 169 + 5).Prime) (h2 : ¬ (12 * 169 + 7).Prime) (h3 : ¬ (12 * 169 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 169 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h1
private theorem exists_170 (h1 : ¬ (6 * 170 + 5).Prime) (h2 : ¬ (12 * 170 + 7).Prime) (h3 : ¬ (12 * 170 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 170 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  ⟨0, 338, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_171 (h1 : ¬ (6 * 171 + 5).Prime) (h2 : ¬ (12 * 171 + 7).Prime) (h3 : ¬ (12 * 171 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 171 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h1
private theorem exists_172 (h1 : ¬ (6 * 172 + 5).Prime) (h2 : ¬ (12 * 172 + 7).Prime) (h3 : ¬ (12 * 172 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 172 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h3
private theorem exists_173 (h1 : ¬ (6 * 173 + 5).Prime) (h2 : ¬ (12 * 173 + 7).Prime) (h3 : ¬ (12 * 173 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 173 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h2
private theorem exists_174 (h1 : ¬ (6 * 174 + 5).Prime) (h2 : ¬ (12 * 174 + 7).Prime) (h3 : ¬ (12 * 174 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 174 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h1
private theorem exists_175 (h1 : ¬ (6 * 175 + 5).Prime) (h2 : ¬ (12 * 175 + 7).Prime) (h3 : ¬ (12 * 175 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 175 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  ⟨0, 348, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_176 (h1 : ¬ (6 * 176 + 5).Prime) (h2 : ¬ (12 * 176 + 7).Prime) (h3 : ¬ (12 * 176 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 176 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h1
private theorem exists_177 (h1 : ¬ (6 * 177 + 5).Prime) (h2 : ¬ (12 * 177 + 7).Prime) (h3 : ¬ (12 * 177 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 177 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h2
private theorem exists_178 (h1 : ¬ (6 * 178 + 5).Prime) (h2 : ¬ (12 * 178 + 7).Prime) (h3 : ¬ (12 * 178 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 178 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h2
private theorem exists_179 (h1 : ¬ (6 * 179 + 5).Prime) (h2 : ¬ (12 * 179 + 7).Prime) (h3 : ¬ (12 * 179 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 179 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h3
private theorem exists_180 (h1 : ¬ (6 * 180 + 5).Prime) (h2 : ¬ (12 * 180 + 7).Prime) (h3 : ¬ (12 * 180 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 180 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  ⟨1, 357, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_181 (h1 : ¬ (6 * 181 + 5).Prime) (h2 : ¬ (12 * 181 + 7).Prime) (h3 : ¬ (12 * 181 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 181 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h1
private theorem exists_182 (h1 : ¬ (6 * 182 + 5).Prime) (h2 : ¬ (12 * 182 + 7).Prime) (h3 : ¬ (12 * 182 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 182 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h1
private theorem exists_183 (h1 : ¬ (6 * 183 + 5).Prime) (h2 : ¬ (12 * 183 + 7).Prime) (h3 : ¬ (12 * 183 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 183 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h1
private theorem exists_184 (h1 : ¬ (6 * 184 + 5).Prime) (h2 : ¬ (12 * 184 + 7).Prime) (h3 : ¬ (12 * 184 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 184 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h1
private theorem exists_185 (h1 : ¬ (6 * 185 + 5).Prime) (h2 : ¬ (12 * 185 + 7).Prime) (h3 : ¬ (12 * 185 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 185 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  ⟨1, 367, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_186 (h1 : ¬ (6 * 186 + 5).Prime) (h2 : ¬ (12 * 186 + 7).Prime) (h3 : ¬ (12 * 186 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 186 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h2
private theorem exists_187 (h1 : ¬ (6 * 187 + 5).Prime) (h2 : ¬ (12 * 187 + 7).Prime) (h3 : ¬ (12 * 187 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 187 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h2
private theorem exists_188 (h1 : ¬ (6 * 188 + 5).Prime) (h2 : ¬ (12 * 188 + 7).Prime) (h3 : ¬ (12 * 188 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 188 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  ⟨2, 372, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_189 (h1 : ¬ (6 * 189 + 5).Prime) (h2 : ¬ (12 * 189 + 7).Prime) (h3 : ¬ (12 * 189 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 189 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h3
private theorem exists_190 (h1 : ¬ (6 * 190 + 5).Prime) (h2 : ¬ (12 * 190 + 7).Prime) (h3 : ¬ (12 * 190 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 190 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h2
private theorem exists_191 (h1 : ¬ (6 * 191 + 5).Prime) (h2 : ¬ (12 * 191 + 7).Prime) (h3 : ¬ (12 * 191 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 191 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h1
private theorem exists_192 (h1 : ¬ (6 * 192 + 5).Prime) (h2 : ¬ (12 * 192 + 7).Prime) (h3 : ¬ (12 * 192 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 192 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h2
private theorem exists_193 (h1 : ¬ (6 * 193 + 5).Prime) (h2 : ¬ (12 * 193 + 7).Prime) (h3 : ¬ (12 * 193 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 193 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h1
private theorem exists_194 (h1 : ¬ (6 * 194 + 5).Prime) (h2 : ¬ (12 * 194 + 7).Prime) (h3 : ¬ (12 * 194 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 194 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h3
private theorem exists_195 (h1 : ¬ (6 * 195 + 5).Prime) (h2 : ¬ (12 * 195 + 7).Prime) (h3 : ¬ (12 * 195 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 195 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h2
private theorem exists_196 (h1 : ¬ (6 * 196 + 5).Prime) (h2 : ¬ (12 * 196 + 7).Prime) (h3 : ¬ (12 * 196 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 196 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h1
private theorem exists_197 (h1 : ¬ (6 * 197 + 5).Prime) (h2 : ¬ (12 * 197 + 7).Prime) (h3 : ¬ (12 * 197 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 197 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h1
private theorem exists_198 (h1 : ¬ (6 * 198 + 5).Prime) (h2 : ¬ (12 * 198 + 7).Prime) (h3 : ¬ (12 * 198 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 198 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h1
private theorem exists_199 (h1 : ¬ (6 * 199 + 5).Prime) (h2 : ¬ (12 * 199 + 7).Prime) (h3 : ¬ (12 * 199 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 199 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  absurd (by norm_num) h3
private theorem exists_200 (h1 : ¬ (6 * 200 + 5).Prime) (h2 : ¬ (12 * 200 + 7).Prime) (h3 : ¬ (12 * 200 + 5).Prime) : ∃ a b : ℕ, a + b + 2 = 2 * 200 ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  ⟨0, 398, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_0_19 (k : ℕ) (hlo : 0 ≤ k) (hhi : k ≤ 19) (h1 : ¬ (6 * k + 5).Prime) (h2 : ¬ (12 * k + 7).Prime) (h3 : ¬ (12 * k + 5).Prime) :
    ∃ a b : ℕ, a + b + 2 = 2 * k ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime := by
  interval_cases k
  · exact exists_0 h1 h2 h3
  · exact exists_1 h1 h2 h3
  · exact exists_2 h1 h2 h3
  · exact exists_3 h1 h2 h3
  · exact exists_4 h1 h2 h3
  · exact exists_5 h1 h2 h3
  · exact exists_6 h1 h2 h3
  · exact exists_7 h1 h2 h3
  · exact exists_8 h1 h2 h3
  · exact exists_9 h1 h2 h3
  · exact exists_10 h1 h2 h3
  · exact exists_11 h1 h2 h3
  · exact exists_12 h1 h2 h3
  · exact exists_13 h1 h2 h3
  · exact exists_14 h1 h2 h3
  · exact exists_15 h1 h2 h3
  · exact exists_16 h1 h2 h3
  · exact exists_17 h1 h2 h3
  · exact exists_18 h1 h2 h3
  · exact exists_19 h1 h2 h3
private theorem exists_block_20_39 (k : ℕ) (hlo : 20 ≤ k) (hhi : k ≤ 39) (h1 : ¬ (6 * k + 5).Prime) (h2 : ¬ (12 * k + 7).Prime) (h3 : ¬ (12 * k + 5).Prime) :
    ∃ a b : ℕ, a + b + 2 = 2 * k ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime := by
  interval_cases k
  · exact exists_20 h1 h2 h3
  · exact exists_21 h1 h2 h3
  · exact exists_22 h1 h2 h3
  · exact exists_23 h1 h2 h3
  · exact exists_24 h1 h2 h3
  · exact exists_25 h1 h2 h3
  · exact exists_26 h1 h2 h3
  · exact exists_27 h1 h2 h3
  · exact exists_28 h1 h2 h3
  · exact exists_29 h1 h2 h3
  · exact exists_30 h1 h2 h3
  · exact exists_31 h1 h2 h3
  · exact exists_32 h1 h2 h3
  · exact exists_33 h1 h2 h3
  · exact exists_34 h1 h2 h3
  · exact exists_35 h1 h2 h3
  · exact exists_36 h1 h2 h3
  · exact exists_37 h1 h2 h3
  · exact exists_38 h1 h2 h3
  · exact exists_39 h1 h2 h3
private theorem exists_block_40_59 (k : ℕ) (hlo : 40 ≤ k) (hhi : k ≤ 59) (h1 : ¬ (6 * k + 5).Prime) (h2 : ¬ (12 * k + 7).Prime) (h3 : ¬ (12 * k + 5).Prime) :
    ∃ a b : ℕ, a + b + 2 = 2 * k ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime := by
  interval_cases k
  · exact exists_40 h1 h2 h3
  · exact exists_41 h1 h2 h3
  · exact exists_42 h1 h2 h3
  · exact exists_43 h1 h2 h3
  · exact exists_44 h1 h2 h3
  · exact exists_45 h1 h2 h3
  · exact exists_46 h1 h2 h3
  · exact exists_47 h1 h2 h3
  · exact exists_48 h1 h2 h3
  · exact exists_49 h1 h2 h3
  · exact exists_50 h1 h2 h3
  · exact exists_51 h1 h2 h3
  · exact exists_52 h1 h2 h3
  · exact exists_53 h1 h2 h3
  · exact exists_54 h1 h2 h3
  · exact exists_55 h1 h2 h3
  · exact exists_56 h1 h2 h3
  · exact exists_57 h1 h2 h3
  · exact exists_58 h1 h2 h3
  · exact exists_59 h1 h2 h3
private theorem exists_block_60_79 (k : ℕ) (hlo : 60 ≤ k) (hhi : k ≤ 79) (h1 : ¬ (6 * k + 5).Prime) (h2 : ¬ (12 * k + 7).Prime) (h3 : ¬ (12 * k + 5).Prime) :
    ∃ a b : ℕ, a + b + 2 = 2 * k ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime := by
  interval_cases k
  · exact exists_60 h1 h2 h3
  · exact exists_61 h1 h2 h3
  · exact exists_62 h1 h2 h3
  · exact exists_63 h1 h2 h3
  · exact exists_64 h1 h2 h3
  · exact exists_65 h1 h2 h3
  · exact exists_66 h1 h2 h3
  · exact exists_67 h1 h2 h3
  · exact exists_68 h1 h2 h3
  · exact exists_69 h1 h2 h3
  · exact exists_70 h1 h2 h3
  · exact exists_71 h1 h2 h3
  · exact exists_72 h1 h2 h3
  · exact exists_73 h1 h2 h3
  · exact exists_74 h1 h2 h3
  · exact exists_75 h1 h2 h3
  · exact exists_76 h1 h2 h3
  · exact exists_77 h1 h2 h3
  · exact exists_78 h1 h2 h3
  · exact exists_79 h1 h2 h3
private theorem exists_block_80_99 (k : ℕ) (hlo : 80 ≤ k) (hhi : k ≤ 99) (h1 : ¬ (6 * k + 5).Prime) (h2 : ¬ (12 * k + 7).Prime) (h3 : ¬ (12 * k + 5).Prime) :
    ∃ a b : ℕ, a + b + 2 = 2 * k ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime := by
  interval_cases k
  · exact exists_80 h1 h2 h3
  · exact exists_81 h1 h2 h3
  · exact exists_82 h1 h2 h3
  · exact exists_83 h1 h2 h3
  · exact exists_84 h1 h2 h3
  · exact exists_85 h1 h2 h3
  · exact exists_86 h1 h2 h3
  · exact exists_87 h1 h2 h3
  · exact exists_88 h1 h2 h3
  · exact exists_89 h1 h2 h3
  · exact exists_90 h1 h2 h3
  · exact exists_91 h1 h2 h3
  · exact exists_92 h1 h2 h3
  · exact exists_93 h1 h2 h3
  · exact exists_94 h1 h2 h3
  · exact exists_95 h1 h2 h3
  · exact exists_96 h1 h2 h3
  · exact exists_97 h1 h2 h3
  · exact exists_98 h1 h2 h3
  · exact exists_99 h1 h2 h3
private theorem exists_block_100_119 (k : ℕ) (hlo : 100 ≤ k) (hhi : k ≤ 119) (h1 : ¬ (6 * k + 5).Prime) (h2 : ¬ (12 * k + 7).Prime) (h3 : ¬ (12 * k + 5).Prime) :
    ∃ a b : ℕ, a + b + 2 = 2 * k ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime := by
  interval_cases k
  · exact exists_100 h1 h2 h3
  · exact exists_101 h1 h2 h3
  · exact exists_102 h1 h2 h3
  · exact exists_103 h1 h2 h3
  · exact exists_104 h1 h2 h3
  · exact exists_105 h1 h2 h3
  · exact exists_106 h1 h2 h3
  · exact exists_107 h1 h2 h3
  · exact exists_108 h1 h2 h3
  · exact exists_109 h1 h2 h3
  · exact exists_110 h1 h2 h3
  · exact exists_111 h1 h2 h3
  · exact exists_112 h1 h2 h3
  · exact exists_113 h1 h2 h3
  · exact exists_114 h1 h2 h3
  · exact exists_115 h1 h2 h3
  · exact exists_116 h1 h2 h3
  · exact exists_117 h1 h2 h3
  · exact exists_118 h1 h2 h3
  · exact exists_119 h1 h2 h3
private theorem exists_block_120_139 (k : ℕ) (hlo : 120 ≤ k) (hhi : k ≤ 139) (h1 : ¬ (6 * k + 5).Prime) (h2 : ¬ (12 * k + 7).Prime) (h3 : ¬ (12 * k + 5).Prime) :
    ∃ a b : ℕ, a + b + 2 = 2 * k ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime := by
  interval_cases k
  · exact exists_120 h1 h2 h3
  · exact exists_121 h1 h2 h3
  · exact exists_122 h1 h2 h3
  · exact exists_123 h1 h2 h3
  · exact exists_124 h1 h2 h3
  · exact exists_125 h1 h2 h3
  · exact exists_126 h1 h2 h3
  · exact exists_127 h1 h2 h3
  · exact exists_128 h1 h2 h3
  · exact exists_129 h1 h2 h3
  · exact exists_130 h1 h2 h3
  · exact exists_131 h1 h2 h3
  · exact exists_132 h1 h2 h3
  · exact exists_133 h1 h2 h3
  · exact exists_134 h1 h2 h3
  · exact exists_135 h1 h2 h3
  · exact exists_136 h1 h2 h3
  · exact exists_137 h1 h2 h3
  · exact exists_138 h1 h2 h3
  · exact exists_139 h1 h2 h3
private theorem exists_block_140_159 (k : ℕ) (hlo : 140 ≤ k) (hhi : k ≤ 159) (h1 : ¬ (6 * k + 5).Prime) (h2 : ¬ (12 * k + 7).Prime) (h3 : ¬ (12 * k + 5).Prime) :
    ∃ a b : ℕ, a + b + 2 = 2 * k ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime := by
  interval_cases k
  · exact exists_140 h1 h2 h3
  · exact exists_141 h1 h2 h3
  · exact exists_142 h1 h2 h3
  · exact exists_143 h1 h2 h3
  · exact exists_144 h1 h2 h3
  · exact exists_145 h1 h2 h3
  · exact exists_146 h1 h2 h3
  · exact exists_147 h1 h2 h3
  · exact exists_148 h1 h2 h3
  · exact exists_149 h1 h2 h3
  · exact exists_150 h1 h2 h3
  · exact exists_151 h1 h2 h3
  · exact exists_152 h1 h2 h3
  · exact exists_153 h1 h2 h3
  · exact exists_154 h1 h2 h3
  · exact exists_155 h1 h2 h3
  · exact exists_156 h1 h2 h3
  · exact exists_157 h1 h2 h3
  · exact exists_158 h1 h2 h3
  · exact exists_159 h1 h2 h3
private theorem exists_block_160_179 (k : ℕ) (hlo : 160 ≤ k) (hhi : k ≤ 179) (h1 : ¬ (6 * k + 5).Prime) (h2 : ¬ (12 * k + 7).Prime) (h3 : ¬ (12 * k + 5).Prime) :
    ∃ a b : ℕ, a + b + 2 = 2 * k ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime := by
  interval_cases k
  · exact exists_160 h1 h2 h3
  · exact exists_161 h1 h2 h3
  · exact exists_162 h1 h2 h3
  · exact exists_163 h1 h2 h3
  · exact exists_164 h1 h2 h3
  · exact exists_165 h1 h2 h3
  · exact exists_166 h1 h2 h3
  · exact exists_167 h1 h2 h3
  · exact exists_168 h1 h2 h3
  · exact exists_169 h1 h2 h3
  · exact exists_170 h1 h2 h3
  · exact exists_171 h1 h2 h3
  · exact exists_172 h1 h2 h3
  · exact exists_173 h1 h2 h3
  · exact exists_174 h1 h2 h3
  · exact exists_175 h1 h2 h3
  · exact exists_176 h1 h2 h3
  · exact exists_177 h1 h2 h3
  · exact exists_178 h1 h2 h3
  · exact exists_179 h1 h2 h3
private theorem exists_block_180_199 (k : ℕ) (hlo : 180 ≤ k) (hhi : k ≤ 199) (h1 : ¬ (6 * k + 5).Prime) (h2 : ¬ (12 * k + 7).Prime) (h3 : ¬ (12 * k + 5).Prime) :
    ∃ a b : ℕ, a + b + 2 = 2 * k ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime := by
  interval_cases k
  · exact exists_180 h1 h2 h3
  · exact exists_181 h1 h2 h3
  · exact exists_182 h1 h2 h3
  · exact exists_183 h1 h2 h3
  · exact exists_184 h1 h2 h3
  · exact exists_185 h1 h2 h3
  · exact exists_186 h1 h2 h3
  · exact exists_187 h1 h2 h3
  · exact exists_188 h1 h2 h3
  · exact exists_189 h1 h2 h3
  · exact exists_190 h1 h2 h3
  · exact exists_191 h1 h2 h3
  · exact exists_192 h1 h2 h3
  · exact exists_193 h1 h2 h3
  · exact exists_194 h1 h2 h3
  · exact exists_195 h1 h2 h3
  · exact exists_196 h1 h2 h3
  · exact exists_197 h1 h2 h3
  · exact exists_198 h1 h2 h3
  · exact exists_199 h1 h2 h3
private theorem exists_block_200_200 (k : ℕ) (hlo : 200 ≤ k) (hhi : k ≤ 200) (h1 : ¬ (6 * k + 5).Prime) (h2 : ¬ (12 * k + 7).Prime) (h3 : ¬ (12 * k + 5).Prime) :
    ∃ a b : ℕ, a + b + 2 = 2 * k ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime := by
  interval_cases k
  · exact exists_200 h1 h2 h3

private theorem exists_of_range (k : ℕ) (hlo : 0 ≤ k) (hN : k ≤ 200) (h1 : ¬ (6 * k + 5).Prime) (h2 : ¬ (12 * k + 7).Prime) (h3 : ¬ (12 * k + 5).Prime) :
    ∃ a b : ℕ, a + b + 2 = 2 * k ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime := by
  rcases Nat.lt_or_ge k 20 with h20 | h20
  · exact exists_block_0_19 k hlo (Nat.lt_succ_iff.mp h20) h1 h2 h3
  rcases Nat.lt_or_ge k 40 with h40 | h40
  · exact exists_block_20_39 k h20 (Nat.lt_succ_iff.mp h40) h1 h2 h3
  rcases Nat.lt_or_ge k 60 with h60 | h60
  · exact exists_block_40_59 k h40 (Nat.lt_succ_iff.mp h60) h1 h2 h3
  rcases Nat.lt_or_ge k 80 with h80 | h80
  · exact exists_block_60_79 k h60 (Nat.lt_succ_iff.mp h80) h1 h2 h3
  rcases Nat.lt_or_ge k 100 with h100 | h100
  · exact exists_block_80_99 k h80 (Nat.lt_succ_iff.mp h100) h1 h2 h3
  rcases Nat.lt_or_ge k 120 with h120 | h120
  · exact exists_block_100_119 k h100 (Nat.lt_succ_iff.mp h120) h1 h2 h3
  rcases Nat.lt_or_ge k 140 with h140 | h140
  · exact exists_block_120_139 k h120 (Nat.lt_succ_iff.mp h140) h1 h2 h3
  rcases Nat.lt_or_ge k 160 with h160 | h160
  · exact exists_block_140_159 k h140 (Nat.lt_succ_iff.mp h160) h1 h2 h3
  rcases Nat.lt_or_ge k 180 with h180 | h180
  · exact exists_block_160_179 k h160 (Nat.lt_succ_iff.mp h180) h1 h2 h3
  rcases Nat.lt_or_ge k 200 with h200 | h200
  · exact exists_block_180_199 k h180 (Nat.lt_succ_iff.mp h200) h1 h2 h3
  exact exists_block_200_200 k h200 hN h1 h2 h3

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 200 → ¬ (6 * k + 5).Prime → ¬ (12 * k + 7).Prime → ¬ (12 * k + 5).Prime → ∃ a b : ℕ, a + b + 2 = 2 * k ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime

def H2 : Prop :=
  ∀ k : ℕ, 200 < k → ¬ (6 * k + 5).Prime → ¬ (12 * k + 7).Prime → ¬ (12 * k + 5).Prime → ∃ a b : ℕ, a + b + 2 = 2 * k ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime

theorem H1_holds : H1 := by
  intro k hhi h1 h2 h3
  exact exists_of_range k (by omega) hhi h1 h2 h3

theorem main : H1 → H2 → OMA.R_OeisA105020_conjecture_R1_H2_R1.H3 := by
  intro ha hb k h1 h2 h3
  rcases Nat.lt_or_ge 200 k with h | h
  · exact hb k h h1 h2 h3
  · exact ha k h h1 h2 h3

end OMA.R_OeisA105020_conjecture_R1_H2_R1_H3_R1
