import OMAReductions.R_oeis_a387947_R1_H2_R1_H1_R2
import Mathlib

/-
  Every k with 9 ≤ k ≤ 300 satisfies the A387947 H1 prime-sum witness.
  The leftover is every k > 300.
-/

namespace OMA.R_oeis_a387947_R1_H2_R1_H1_R2_H1_R1

private theorem exists_9 (hp : (6 * 9 + 1).Prime) (_ : ¬ (12 * 9 + 1).Prime) (_ : ¬ (12 * 9 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 9 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 9 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_10 (_ : (6 * 10 + 1).Prime) (_ : ¬ (12 * 10 + 1).Prime) (_ : ¬ (12 * 10 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 10 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 10 - 1 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_11 (_ : (6 * 11 + 1).Prime) (_ : ¬ (12 * 11 + 1).Prime) (h2 : ¬ (12 * 11 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 11 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 11 - 1 - a) + 5).Prime :=
  absurd (by norm_num) h2
private theorem exists_12 (_ : (6 * 12 + 1).Prime) (_ : ¬ (12 * 12 + 1).Prime) (_ : ¬ (12 * 12 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 12 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 12 - 1 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_13 (_ : (6 * 13 + 1).Prime) (h1 : ¬ (12 * 13 + 1).Prime) (_ : ¬ (12 * 13 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 13 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 13 - 1 - a) + 5).Prime :=
  absurd (by norm_num) h1
private theorem exists_14 (hp : (6 * 14 + 1).Prime) (_ : ¬ (12 * 14 + 1).Prime) (_ : ¬ (12 * 14 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 14 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 14 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_15 (hp : (6 * 15 + 1).Prime) (_ : ¬ (12 * 15 + 1).Prime) (_ : ¬ (12 * 15 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 15 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 15 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_16 (_ : (6 * 16 + 1).Prime) (h1 : ¬ (12 * 16 + 1).Prime) (_ : ¬ (12 * 16 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 16 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 16 - 1 - a) + 5).Prime :=
  absurd (by norm_num) h1
private theorem exists_17 (_ : (6 * 17 + 1).Prime) (_ : ¬ (12 * 17 + 1).Prime) (_ : ¬ (12 * 17 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 17 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 17 - 1 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18 (_ : (6 * 18 + 1).Prime) (_ : ¬ (12 * 18 + 1).Prime) (_ : ¬ (12 * 18 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 18 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 18 - 1 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_19 (hp : (6 * 19 + 1).Prime) (_ : ¬ (12 * 19 + 1).Prime) (_ : ¬ (12 * 19 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 19 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 19 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_20 (hp : (6 * 20 + 1).Prime) (_ : ¬ (12 * 20 + 1).Prime) (_ : ¬ (12 * 20 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 20 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 20 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_21 (_ : (6 * 21 + 1).Prime) (_ : ¬ (12 * 21 + 1).Prime) (h2 : ¬ (12 * 21 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 21 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 21 - 1 - a) + 5).Prime :=
  absurd (by norm_num) h2
private theorem exists_22 (hp : (6 * 22 + 1).Prime) (_ : ¬ (12 * 22 + 1).Prime) (_ : ¬ (12 * 22 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 22 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 22 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_23 (_ : (6 * 23 + 1).Prime) (h1 : ¬ (12 * 23 + 1).Prime) (_ : ¬ (12 * 23 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 23 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 23 - 1 - a) + 5).Prime :=
  absurd (by norm_num) h1
private theorem exists_24 (hp : (6 * 24 + 1).Prime) (_ : ¬ (12 * 24 + 1).Prime) (_ : ¬ (12 * 24 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 24 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 24 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_25 (_ : (6 * 25 + 1).Prime) (_ : ¬ (12 * 25 + 1).Prime) (_ : ¬ (12 * 25 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 25 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 25 - 1 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_26 (_ : (6 * 26 + 1).Prime) (h1 : ¬ (12 * 26 + 1).Prime) (_ : ¬ (12 * 26 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 26 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 26 - 1 - a) + 5).Prime :=
  absurd (by norm_num) h1
private theorem exists_27 (_ : (6 * 27 + 1).Prime) (_ : ¬ (12 * 27 + 1).Prime) (_ : ¬ (12 * 27 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 27 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 27 - 1 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_28 (hp : (6 * 28 + 1).Prime) (_ : ¬ (12 * 28 + 1).Prime) (_ : ¬ (12 * 28 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 28 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 28 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_29 (hp : (6 * 29 + 1).Prime) (_ : ¬ (12 * 29 + 1).Prime) (_ : ¬ (12 * 29 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 29 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 29 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_30 (_ : (6 * 30 + 1).Prime) (_ : ¬ (12 * 30 + 1).Prime) (h2 : ¬ (12 * 30 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 30 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 30 - 1 - a) + 5).Prime :=
  absurd (by norm_num) h2
private theorem exists_31 (hp : (6 * 31 + 1).Prime) (_ : ¬ (12 * 31 + 1).Prime) (_ : ¬ (12 * 31 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 31 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 31 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_32 (_ : (6 * 32 + 1).Prime) (_ : ¬ (12 * 32 + 1).Prime) (h2 : ¬ (12 * 32 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 32 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 32 - 1 - a) + 5).Prime :=
  absurd (by norm_num) h2
private theorem exists_33 (_ : (6 * 33 + 1).Prime) (h1 : ¬ (12 * 33 + 1).Prime) (_ : ¬ (12 * 33 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 33 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 33 - 1 - a) + 5).Prime :=
  absurd (by norm_num) h1
private theorem exists_34 (hp : (6 * 34 + 1).Prime) (_ : ¬ (12 * 34 + 1).Prime) (_ : ¬ (12 * 34 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 34 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 34 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_35 (_ : (6 * 35 + 1).Prime) (h1 : ¬ (12 * 35 + 1).Prime) (_ : ¬ (12 * 35 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 35 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 35 - 1 - a) + 5).Prime :=
  absurd (by norm_num) h1
private theorem exists_36 (hp : (6 * 36 + 1).Prime) (_ : ¬ (12 * 36 + 1).Prime) (_ : ¬ (12 * 36 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 36 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 36 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_37 (_ : (6 * 37 + 1).Prime) (_ : ¬ (12 * 37 + 1).Prime) (h2 : ¬ (12 * 37 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 37 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 37 - 1 - a) + 5).Prime :=
  absurd (by norm_num) h2
private theorem exists_38 (_ : (6 * 38 + 1).Prime) (h1 : ¬ (12 * 38 + 1).Prime) (_ : ¬ (12 * 38 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 38 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 38 - 1 - a) + 5).Prime :=
  absurd (by norm_num) h1
private theorem exists_39 (hp : (6 * 39 + 1).Prime) (_ : ¬ (12 * 39 + 1).Prime) (_ : ¬ (12 * 39 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 39 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 39 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_40 (_ : (6 * 40 + 1).Prime) (_ : ¬ (12 * 40 + 1).Prime) (h2 : ¬ (12 * 40 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 40 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 40 - 1 - a) + 5).Prime :=
  absurd (by norm_num) h2
private theorem exists_41 (hp : (6 * 41 + 1).Prime) (_ : ¬ (12 * 41 + 1).Prime) (_ : ¬ (12 * 41 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 41 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 41 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_42 (hp : (6 * 42 + 1).Prime) (_ : ¬ (12 * 42 + 1).Prime) (_ : ¬ (12 * 42 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 42 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 42 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_43 (hp : (6 * 43 + 1).Prime) (_ : ¬ (12 * 43 + 1).Prime) (_ : ¬ (12 * 43 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 43 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 43 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_44 (hp : (6 * 44 + 1).Prime) (_ : ¬ (12 * 44 + 1).Prime) (_ : ¬ (12 * 44 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 44 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 44 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_45 (_ : (6 * 45 + 1).Prime) (h1 : ¬ (12 * 45 + 1).Prime) (_ : ¬ (12 * 45 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 45 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 45 - 1 - a) + 5).Prime :=
  absurd (by norm_num) h1
private theorem exists_46 (_ : (6 * 46 + 1).Prime) (_ : ¬ (12 * 46 + 1).Prime) (_ : ¬ (12 * 46 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 46 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 46 - 1 - a) + 5).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_47 (_ : (6 * 47 + 1).Prime) (_ : ¬ (12 * 47 + 1).Prime) (h2 : ¬ (12 * 47 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 47 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 47 - 1 - a) + 5).Prime :=
  absurd (by norm_num) h2
private theorem exists_48 (hp : (6 * 48 + 1).Prime) (_ : ¬ (12 * 48 + 1).Prime) (_ : ¬ (12 * 48 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 48 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 48 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_49 (hp : (6 * 49 + 1).Prime) (_ : ¬ (12 * 49 + 1).Prime) (_ : ¬ (12 * 49 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 49 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 49 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_50 (hp : (6 * 50 + 1).Prime) (_ : ¬ (12 * 50 + 1).Prime) (_ : ¬ (12 * 50 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 50 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 50 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_51 (_ : (6 * 51 + 1).Prime) (h1 : ¬ (12 * 51 + 1).Prime) (_ : ¬ (12 * 51 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 51 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 51 - 1 - a) + 5).Prime :=
  absurd (by norm_num) h1
private theorem exists_52 (_ : (6 * 52 + 1).Prime) (_ : ¬ (12 * 52 + 1).Prime) (_ : ¬ (12 * 52 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 52 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 52 - 1 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_53 (hp : (6 * 53 + 1).Prime) (_ : ¬ (12 * 53 + 1).Prime) (_ : ¬ (12 * 53 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 53 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 53 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_54 (hp : (6 * 54 + 1).Prime) (_ : ¬ (12 * 54 + 1).Prime) (_ : ¬ (12 * 54 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 54 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 54 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_55 (_ : (6 * 55 + 1).Prime) (h1 : ¬ (12 * 55 + 1).Prime) (_ : ¬ (12 * 55 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 55 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 55 - 1 - a) + 5).Prime :=
  absurd (by norm_num) h1
private theorem exists_56 (_ : (6 * 56 + 1).Prime) (h1 : ¬ (12 * 56 + 1).Prime) (_ : ¬ (12 * 56 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 56 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 56 - 1 - a) + 5).Prime :=
  absurd (by norm_num) h1
private theorem exists_57 (hp : (6 * 57 + 1).Prime) (_ : ¬ (12 * 57 + 1).Prime) (_ : ¬ (12 * 57 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 57 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 57 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_58 (_ : (6 * 58 + 1).Prime) (_ : ¬ (12 * 58 + 1).Prime) (_ : ¬ (12 * 58 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 58 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 58 - 1 - a) + 5).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_59 (hp : (6 * 59 + 1).Prime) (_ : ¬ (12 * 59 + 1).Prime) (_ : ¬ (12 * 59 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 59 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 59 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_60 (hp : (6 * 60 + 1).Prime) (_ : ¬ (12 * 60 + 1).Prime) (_ : ¬ (12 * 60 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 60 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 60 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_61 (_ : (6 * 61 + 1).Prime) (h1 : ¬ (12 * 61 + 1).Prime) (_ : ¬ (12 * 61 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 61 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 61 - 1 - a) + 5).Prime :=
  absurd (by norm_num) h1
private theorem exists_62 (_ : (6 * 62 + 1).Prime) (_ : ¬ (12 * 62 + 1).Prime) (h2 : ¬ (12 * 62 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 62 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 62 - 1 - a) + 5).Prime :=
  absurd (by norm_num) h2
private theorem exists_63 (_ : (6 * 63 + 1).Prime) (h1 : ¬ (12 * 63 + 1).Prime) (_ : ¬ (12 * 63 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 63 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 63 - 1 - a) + 5).Prime :=
  absurd (by norm_num) h1
private theorem exists_64 (hp : (6 * 64 + 1).Prime) (_ : ¬ (12 * 64 + 1).Prime) (_ : ¬ (12 * 64 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 64 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 64 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_65 (hp : (6 * 65 + 1).Prime) (_ : ¬ (12 * 65 + 1).Prime) (_ : ¬ (12 * 65 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 65 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 65 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_66 (_ : (6 * 66 + 1).Prime) (_ : ¬ (12 * 66 + 1).Prime) (_ : ¬ (12 * 66 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 66 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 66 - 1 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_67 (hp : (6 * 67 + 1).Prime) (_ : ¬ (12 * 67 + 1).Prime) (_ : ¬ (12 * 67 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 67 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 67 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_68 (_ : (6 * 68 + 1).Prime) (_ : ¬ (12 * 68 + 1).Prime) (_ : ¬ (12 * 68 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 68 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 68 - 1 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_69 (hp : (6 * 69 + 1).Prime) (_ : ¬ (12 * 69 + 1).Prime) (_ : ¬ (12 * 69 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 69 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 69 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_70 (_ : (6 * 70 + 1).Prime) (_ : ¬ (12 * 70 + 1).Prime) (h2 : ¬ (12 * 70 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 70 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 70 - 1 - a) + 5).Prime :=
  absurd (by norm_num) h2
private theorem exists_71 (hp : (6 * 71 + 1).Prime) (_ : ¬ (12 * 71 + 1).Prime) (_ : ¬ (12 * 71 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 71 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 71 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_72 (_ : (6 * 72 + 1).Prime) (_ : ¬ (12 * 72 + 1).Prime) (h2 : ¬ (12 * 72 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 72 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 72 - 1 - a) + 5).Prime :=
  absurd (by norm_num) h2
private theorem exists_73 (_ : (6 * 73 + 1).Prime) (h1 : ¬ (12 * 73 + 1).Prime) (_ : ¬ (12 * 73 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 73 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 73 - 1 - a) + 5).Prime :=
  absurd (by norm_num) h1
private theorem exists_74 (hp : (6 * 74 + 1).Prime) (_ : ¬ (12 * 74 + 1).Prime) (_ : ¬ (12 * 74 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 74 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 74 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_75 (hp : (6 * 75 + 1).Prime) (_ : ¬ (12 * 75 + 1).Prime) (_ : ¬ (12 * 75 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 75 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 75 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_76 (_ : (6 * 76 + 1).Prime) (_ : ¬ (12 * 76 + 1).Prime) (h2 : ¬ (12 * 76 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 76 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 76 - 1 - a) + 5).Prime :=
  absurd (by norm_num) h2
private theorem exists_77 (_ : (6 * 77 + 1).Prime) (_ : ¬ (12 * 77 + 1).Prime) (_ : ¬ (12 * 77 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 77 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 77 - 1 - a) + 5).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_78 (hp : (6 * 78 + 1).Prime) (_ : ¬ (12 * 78 + 1).Prime) (_ : ¬ (12 * 78 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 78 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 78 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_79 (hp : (6 * 79 + 1).Prime) (_ : ¬ (12 * 79 + 1).Prime) (_ : ¬ (12 * 79 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 79 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 79 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_80 (hp : (6 * 80 + 1).Prime) (_ : ¬ (12 * 80 + 1).Prime) (_ : ¬ (12 * 80 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 80 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 80 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_81 (_ : (6 * 81 + 1).Prime) (_ : ¬ (12 * 81 + 1).Prime) (h2 : ¬ (12 * 81 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 81 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 81 - 1 - a) + 5).Prime :=
  absurd (by norm_num) h2
private theorem exists_82 (hp : (6 * 82 + 1).Prime) (_ : ¬ (12 * 82 + 1).Prime) (_ : ¬ (12 * 82 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 82 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 82 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_83 (_ : (6 * 83 + 1).Prime) (h1 : ¬ (12 * 83 + 1).Prime) (_ : ¬ (12 * 83 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 83 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 83 - 1 - a) + 5).Prime :=
  absurd (by norm_num) h1
private theorem exists_84 (hp : (6 * 84 + 1).Prime) (_ : ¬ (12 * 84 + 1).Prime) (_ : ¬ (12 * 84 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 84 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 84 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_85 (hp : (6 * 85 + 1).Prime) (_ : ¬ (12 * 85 + 1).Prime) (_ : ¬ (12 * 85 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 85 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 85 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_86 (hp : (6 * 86 + 1).Prime) (_ : ¬ (12 * 86 + 1).Prime) (_ : ¬ (12 * 86 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 86 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 86 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_87 (_ : (6 * 87 + 1).Prime) (_ : ¬ (12 * 87 + 1).Prime) (_ : ¬ (12 * 87 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 87 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 87 - 1 - a) + 5).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_88 (hp : (6 * 88 + 1).Prime) (_ : ¬ (12 * 88 + 1).Prime) (_ : ¬ (12 * 88 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 88 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 88 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_89 (hp : (6 * 89 + 1).Prime) (_ : ¬ (12 * 89 + 1).Prime) (_ : ¬ (12 * 89 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 89 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 89 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_90 (_ : (6 * 90 + 1).Prime) (_ : ¬ (12 * 90 + 1).Prime) (_ : ¬ (12 * 90 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 90 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 90 - 1 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_91 (_ : (6 * 91 + 1).Prime) (h1 : ¬ (12 * 91 + 1).Prime) (_ : ¬ (12 * 91 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 91 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 91 - 1 - a) + 5).Prime :=
  absurd (by norm_num) h1
private theorem exists_92 (hp : (6 * 92 + 1).Prime) (_ : ¬ (12 * 92 + 1).Prime) (_ : ¬ (12 * 92 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 92 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 92 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_93 (hp : (6 * 93 + 1).Prime) (_ : ¬ (12 * 93 + 1).Prime) (_ : ¬ (12 * 93 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 93 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 93 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_94 (hp : (6 * 94 + 1).Prime) (_ : ¬ (12 * 94 + 1).Prime) (_ : ¬ (12 * 94 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 94 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 94 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_95 (_ : (6 * 95 + 1).Prime) (_ : ¬ (12 * 95 + 1).Prime) (_ : ¬ (12 * 95 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 95 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 95 - 1 - a) + 5).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_96 (_ : (6 * 96 + 1).Prime) (h1 : ¬ (12 * 96 + 1).Prime) (_ : ¬ (12 * 96 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 96 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 96 - 1 - a) + 5).Prime :=
  absurd (by norm_num) h1
private theorem exists_97 (hp : (6 * 97 + 1).Prime) (_ : ¬ (12 * 97 + 1).Prime) (_ : ¬ (12 * 97 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 97 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 97 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_98 (hp : (6 * 98 + 1).Prime) (_ : ¬ (12 * 98 + 1).Prime) (_ : ¬ (12 * 98 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 98 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 98 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_99 (hp : (6 * 99 + 1).Prime) (_ : ¬ (12 * 99 + 1).Prime) (_ : ¬ (12 * 99 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 99 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 99 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_100 (_ : (6 * 100 + 1).Prime) (h1 : ¬ (12 * 100 + 1).Prime) (_ : ¬ (12 * 100 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 100 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 100 - 1 - a) + 5).Prime :=
  absurd (by norm_num) h1
private theorem exists_101 (_ : (6 * 101 + 1).Prime) (h1 : ¬ (12 * 101 + 1).Prime) (_ : ¬ (12 * 101 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 101 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 101 - 1 - a) + 5).Prime :=
  absurd (by norm_num) h1
private theorem exists_102 (_ : (6 * 102 + 1).Prime) (_ : ¬ (12 * 102 + 1).Prime) (h2 : ¬ (12 * 102 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 102 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 102 - 1 - a) + 5).Prime :=
  absurd (by norm_num) h2
private theorem exists_103 (_ : (6 * 103 + 1).Prime) (h1 : ¬ (12 * 103 + 1).Prime) (_ : ¬ (12 * 103 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 103 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 103 - 1 - a) + 5).Prime :=
  absurd (by norm_num) h1
private theorem exists_104 (hp : (6 * 104 + 1).Prime) (_ : ¬ (12 * 104 + 1).Prime) (_ : ¬ (12 * 104 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 104 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 104 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_105 (_ : (6 * 105 + 1).Prime) (_ : ¬ (12 * 105 + 1).Prime) (h2 : ¬ (12 * 105 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 105 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 105 - 1 - a) + 5).Prime :=
  absurd (by norm_num) h2
private theorem exists_106 (hp : (6 * 106 + 1).Prime) (_ : ¬ (12 * 106 + 1).Prime) (_ : ¬ (12 * 106 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 106 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 106 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_107 (_ : (6 * 107 + 1).Prime) (_ : ¬ (12 * 107 + 1).Prime) (h2 : ¬ (12 * 107 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 107 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 107 - 1 - a) + 5).Prime :=
  absurd (by norm_num) h2
private theorem exists_108 (hp : (6 * 108 + 1).Prime) (_ : ¬ (12 * 108 + 1).Prime) (_ : ¬ (12 * 108 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 108 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 108 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_109 (hp : (6 * 109 + 1).Prime) (_ : ¬ (12 * 109 + 1).Prime) (_ : ¬ (12 * 109 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 109 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 109 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_110 (_ : (6 * 110 + 1).Prime) (h1 : ¬ (12 * 110 + 1).Prime) (_ : ¬ (12 * 110 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 110 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 110 - 1 - a) + 5).Prime :=
  absurd (by norm_num) h1
private theorem exists_111 (hp : (6 * 111 + 1).Prime) (_ : ¬ (12 * 111 + 1).Prime) (_ : ¬ (12 * 111 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 111 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 111 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_112 (_ : (6 * 112 + 1).Prime) (_ : ¬ (12 * 112 + 1).Prime) (_ : ¬ (12 * 112 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 112 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 112 - 1 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_113 (hp : (6 * 113 + 1).Prime) (_ : ¬ (12 * 113 + 1).Prime) (_ : ¬ (12 * 113 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 113 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 113 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_114 (hp : (6 * 114 + 1).Prime) (_ : ¬ (12 * 114 + 1).Prime) (_ : ¬ (12 * 114 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 114 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 114 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_115 (_ : (6 * 115 + 1).Prime) (h1 : ¬ (12 * 115 + 1).Prime) (_ : ¬ (12 * 115 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 115 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 115 - 1 - a) + 5).Prime :=
  absurd (by norm_num) h1
private theorem exists_116 (hp : (6 * 116 + 1).Prime) (_ : ¬ (12 * 116 + 1).Prime) (_ : ¬ (12 * 116 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 116 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 116 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_117 (hp : (6 * 117 + 1).Prime) (_ : ¬ (12 * 117 + 1).Prime) (_ : ¬ (12 * 117 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 117 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 117 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_118 (_ : (6 * 118 + 1).Prime) (_ : ¬ (12 * 118 + 1).Prime) (_ : ¬ (12 * 118 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 118 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 118 - 1 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_119 (hp : (6 * 119 + 1).Prime) (_ : ¬ (12 * 119 + 1).Prime) (_ : ¬ (12 * 119 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 119 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 119 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_120 (hp : (6 * 120 + 1).Prime) (_ : ¬ (12 * 120 + 1).Prime) (_ : ¬ (12 * 120 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 120 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 120 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_121 (_ : (6 * 121 + 1).Prime) (h1 : ¬ (12 * 121 + 1).Prime) (_ : ¬ (12 * 121 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 121 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 121 - 1 - a) + 5).Prime :=
  absurd (by norm_num) h1
private theorem exists_122 (_ : (6 * 122 + 1).Prime) (_ : ¬ (12 * 122 + 1).Prime) (_ : ¬ (12 * 122 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 122 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 122 - 1 - a) + 5).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_123 (_ : (6 * 123 + 1).Prime) (_ : ¬ (12 * 123 + 1).Prime) (_ : ¬ (12 * 123 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 123 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 123 - 1 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_124 (hp : (6 * 124 + 1).Prime) (_ : ¬ (12 * 124 + 1).Prime) (_ : ¬ (12 * 124 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 124 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 124 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_125 (_ : (6 * 125 + 1).Prime) (_ : ¬ (12 * 125 + 1).Prime) (h2 : ¬ (12 * 125 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 125 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 125 - 1 - a) + 5).Prime :=
  absurd (by norm_num) h2
private theorem exists_126 (_ : (6 * 126 + 1).Prime) (_ : ¬ (12 * 126 + 1).Prime) (h2 : ¬ (12 * 126 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 126 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 126 - 1 - a) + 5).Prime :=
  absurd (by norm_num) h2
private theorem exists_127 (hp : (6 * 127 + 1).Prime) (_ : ¬ (12 * 127 + 1).Prime) (_ : ¬ (12 * 127 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 127 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 127 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_128 (_ : (6 * 128 + 1).Prime) (_ : ¬ (12 * 128 + 1).Prime) (_ : ¬ (12 * 128 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 128 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 128 - 1 - a) + 5).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_129 (hp : (6 * 129 + 1).Prime) (_ : ¬ (12 * 129 + 1).Prime) (_ : ¬ (12 * 129 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 129 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 129 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_130 (hp : (6 * 130 + 1).Prime) (_ : ¬ (12 * 130 + 1).Prime) (_ : ¬ (12 * 130 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 130 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 130 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_131 (_ : (6 * 131 + 1).Prime) (_ : ¬ (12 * 131 + 1).Prime) (h2 : ¬ (12 * 131 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 131 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 131 - 1 - a) + 5).Prime :=
  absurd (by norm_num) h2
private theorem exists_132 (hp : (6 * 132 + 1).Prime) (_ : ¬ (12 * 132 + 1).Prime) (_ : ¬ (12 * 132 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 132 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 132 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_133 (hp : (6 * 133 + 1).Prime) (_ : ¬ (12 * 133 + 1).Prime) (_ : ¬ (12 * 133 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 133 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 133 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_134 (hp : (6 * 134 + 1).Prime) (_ : ¬ (12 * 134 + 1).Prime) (_ : ¬ (12 * 134 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 134 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 134 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_135 (_ : (6 * 135 + 1).Prime) (h1 : ¬ (12 * 135 + 1).Prime) (_ : ¬ (12 * 135 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 135 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 135 - 1 - a) + 5).Prime :=
  absurd (by norm_num) h1
private theorem exists_136 (hp : (6 * 136 + 1).Prime) (_ : ¬ (12 * 136 + 1).Prime) (_ : ¬ (12 * 136 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 136 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 136 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_137 (_ : (6 * 137 + 1).Prime) (_ : ¬ (12 * 137 + 1).Prime) (_ : ¬ (12 * 137 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 137 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 137 - 1 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_138 (_ : (6 * 138 + 1).Prime) (h1 : ¬ (12 * 138 + 1).Prime) (_ : ¬ (12 * 138 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 138 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 138 - 1 - a) + 5).Prime :=
  absurd (by norm_num) h1
private theorem exists_139 (hp : (6 * 139 + 1).Prime) (_ : ¬ (12 * 139 + 1).Prime) (_ : ¬ (12 * 139 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 139 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 139 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_140 (hp : (6 * 140 + 1).Prime) (_ : ¬ (12 * 140 + 1).Prime) (_ : ¬ (12 * 140 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 140 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 140 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_141 (hp : (6 * 141 + 1).Prime) (_ : ¬ (12 * 141 + 1).Prime) (_ : ¬ (12 * 141 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 141 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 141 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_142 (_ : (6 * 142 + 1).Prime) (_ : ¬ (12 * 142 + 1).Prime) (_ : ¬ (12 * 142 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 142 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 142 - 1 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_143 (_ : (6 * 143 + 1).Prime) (_ : ¬ (12 * 143 + 1).Prime) (_ : ¬ (12 * 143 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 143 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 143 - 1 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_144 (hp : (6 * 144 + 1).Prime) (_ : ¬ (12 * 144 + 1).Prime) (_ : ¬ (12 * 144 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 144 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 144 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_145 (hp : (6 * 145 + 1).Prime) (_ : ¬ (12 * 145 + 1).Prime) (_ : ¬ (12 * 145 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 145 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 145 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_146 (_ : (6 * 146 + 1).Prime) (h1 : ¬ (12 * 146 + 1).Prime) (_ : ¬ (12 * 146 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 146 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 146 - 1 - a) + 5).Prime :=
  absurd (by norm_num) h1
private theorem exists_147 (_ : (6 * 147 + 1).Prime) (_ : ¬ (12 * 147 + 1).Prime) (_ : ¬ (12 * 147 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 147 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 147 - 1 - a) + 5).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_148 (hp : (6 * 148 + 1).Prime) (_ : ¬ (12 * 148 + 1).Prime) (_ : ¬ (12 * 148 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 148 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 148 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_149 (hp : (6 * 149 + 1).Prime) (_ : ¬ (12 * 149 + 1).Prime) (_ : ¬ (12 * 149 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 149 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 149 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_150 (hp : (6 * 150 + 1).Prime) (_ : ¬ (12 * 150 + 1).Prime) (_ : ¬ (12 * 150 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 150 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 150 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_151 (_ : (6 * 151 + 1).Prime) (_ : ¬ (12 * 151 + 1).Prime) (h2 : ¬ (12 * 151 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 151 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 151 - 1 - a) + 5).Prime :=
  absurd (by norm_num) h2
private theorem exists_152 (hp : (6 * 152 + 1).Prime) (_ : ¬ (12 * 152 + 1).Prime) (_ : ¬ (12 * 152 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 152 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 152 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_153 (_ : (6 * 153 + 1).Prime) (_ : ¬ (12 * 153 + 1).Prime) (_ : ¬ (12 * 153 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 153 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 153 - 1 - a) + 5).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_154 (hp : (6 * 154 + 1).Prime) (_ : ¬ (12 * 154 + 1).Prime) (_ : ¬ (12 * 154 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 154 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 154 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_155 (hp : (6 * 155 + 1).Prime) (_ : ¬ (12 * 155 + 1).Prime) (_ : ¬ (12 * 155 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 155 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 155 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_156 (_ : (6 * 156 + 1).Prime) (h1 : ¬ (12 * 156 + 1).Prime) (_ : ¬ (12 * 156 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 156 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 156 - 1 - a) + 5).Prime :=
  absurd (by norm_num) h1
private theorem exists_157 (hp : (6 * 157 + 1).Prime) (_ : ¬ (12 * 157 + 1).Prime) (_ : ¬ (12 * 157 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 157 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 157 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_158 (hp : (6 * 158 + 1).Prime) (_ : ¬ (12 * 158 + 1).Prime) (_ : ¬ (12 * 158 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 158 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 158 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_159 (hp : (6 * 159 + 1).Prime) (_ : ¬ (12 * 159 + 1).Prime) (_ : ¬ (12 * 159 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 159 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 159 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_160 (hp : (6 * 160 + 1).Prime) (_ : ¬ (12 * 160 + 1).Prime) (_ : ¬ (12 * 160 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 160 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 160 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_161 (_ : (6 * 161 + 1).Prime) (h1 : ¬ (12 * 161 + 1).Prime) (_ : ¬ (12 * 161 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 161 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 161 - 1 - a) + 5).Prime :=
  absurd (by norm_num) h1
private theorem exists_162 (hp : (6 * 162 + 1).Prime) (_ : ¬ (12 * 162 + 1).Prime) (_ : ¬ (12 * 162 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 162 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 162 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_163 (hp : (6 * 163 + 1).Prime) (_ : ¬ (12 * 163 + 1).Prime) (_ : ¬ (12 * 163 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 163 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 163 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_164 (hp : (6 * 164 + 1).Prime) (_ : ¬ (12 * 164 + 1).Prime) (_ : ¬ (12 * 164 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 164 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 164 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_165 (_ : (6 * 165 + 1).Prime) (_ : ¬ (12 * 165 + 1).Prime) (h2 : ¬ (12 * 165 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 165 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 165 - 1 - a) + 5).Prime :=
  absurd (by norm_num) h2
private theorem exists_166 (_ : (6 * 166 + 1).Prime) (h1 : ¬ (12 * 166 + 1).Prime) (_ : ¬ (12 * 166 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 166 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 166 - 1 - a) + 5).Prime :=
  absurd (by norm_num) h1
private theorem exists_167 (hp : (6 * 167 + 1).Prime) (_ : ¬ (12 * 167 + 1).Prime) (_ : ¬ (12 * 167 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 167 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 167 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_168 (_ : (6 * 168 + 1).Prime) (h1 : ¬ (12 * 168 + 1).Prime) (_ : ¬ (12 * 168 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 168 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 168 - 1 - a) + 5).Prime :=
  absurd (by norm_num) h1
private theorem exists_169 (hp : (6 * 169 + 1).Prime) (_ : ¬ (12 * 169 + 1).Prime) (_ : ¬ (12 * 169 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 169 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 169 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_170 (_ : (6 * 170 + 1).Prime) (_ : ¬ (12 * 170 + 1).Prime) (h2 : ¬ (12 * 170 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 170 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 170 - 1 - a) + 5).Prime :=
  absurd (by norm_num) h2
private theorem exists_171 (hp : (6 * 171 + 1).Prime) (_ : ¬ (12 * 171 + 1).Prime) (_ : ¬ (12 * 171 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 171 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 171 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_172 (_ : (6 * 172 + 1).Prime) (_ : ¬ (12 * 172 + 1).Prime) (h2 : ¬ (12 * 172 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 172 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 172 - 1 - a) + 5).Prime :=
  absurd (by norm_num) h2
private theorem exists_173 (_ : (6 * 173 + 1).Prime) (_ : ¬ (12 * 173 + 1).Prime) (_ : ¬ (12 * 173 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 173 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 173 - 1 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_174 (hp : (6 * 174 + 1).Prime) (_ : ¬ (12 * 174 + 1).Prime) (_ : ¬ (12 * 174 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 174 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 174 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_175 (_ : (6 * 175 + 1).Prime) (_ : ¬ (12 * 175 + 1).Prime) (h2 : ¬ (12 * 175 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 175 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 175 - 1 - a) + 5).Prime :=
  absurd (by norm_num) h2
private theorem exists_176 (hp : (6 * 176 + 1).Prime) (_ : ¬ (12 * 176 + 1).Prime) (_ : ¬ (12 * 176 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 176 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 176 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_177 (_ : (6 * 177 + 1).Prime) (_ : ¬ (12 * 177 + 1).Prime) (_ : ¬ (12 * 177 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 177 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 177 - 1 - a) + 5).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_178 (_ : (6 * 178 + 1).Prime) (h1 : ¬ (12 * 178 + 1).Prime) (_ : ¬ (12 * 178 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 178 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 178 - 1 - a) + 5).Prime :=
  absurd (by norm_num) h1
private theorem exists_179 (hp : (6 * 179 + 1).Prime) (_ : ¬ (12 * 179 + 1).Prime) (_ : ¬ (12 * 179 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 179 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 179 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_180 (hp : (6 * 180 + 1).Prime) (_ : ¬ (12 * 180 + 1).Prime) (_ : ¬ (12 * 180 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 180 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 180 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_181 (_ : (6 * 181 + 1).Prime) (_ : ¬ (12 * 181 + 1).Prime) (_ : ¬ (12 * 181 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 181 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 181 - 1 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_182 (_ : (6 * 182 + 1).Prime) (_ : ¬ (12 * 182 + 1).Prime) (_ : ¬ (12 * 182 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 182 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 182 - 1 - a) + 5).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_183 (hp : (6 * 183 + 1).Prime) (_ : ¬ (12 * 183 + 1).Prime) (_ : ¬ (12 * 183 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 183 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 183 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_184 (hp : (6 * 184 + 1).Prime) (_ : ¬ (12 * 184 + 1).Prime) (_ : ¬ (12 * 184 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 184 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 184 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_185 (hp : (6 * 185 + 1).Prime) (_ : ¬ (12 * 185 + 1).Prime) (_ : ¬ (12 * 185 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 185 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 185 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_186 (_ : (6 * 186 + 1).Prime) (_ : ¬ (12 * 186 + 1).Prime) (_ : ¬ (12 * 186 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 186 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 186 - 1 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_187 (_ : (6 * 187 + 1).Prime) (_ : ¬ (12 * 187 + 1).Prime) (h2 : ¬ (12 * 187 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 187 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 187 - 1 - a) + 5).Prime :=
  absurd (by norm_num) h2
private theorem exists_188 (_ : (6 * 188 + 1).Prime) (_ : ¬ (12 * 188 + 1).Prime) (_ : ¬ (12 * 188 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 188 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 188 - 1 - a) + 5).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_189 (hp : (6 * 189 + 1).Prime) (_ : ¬ (12 * 189 + 1).Prime) (_ : ¬ (12 * 189 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 189 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 189 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_190 (hp : (6 * 190 + 1).Prime) (_ : ¬ (12 * 190 + 1).Prime) (_ : ¬ (12 * 190 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 190 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 190 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_191 (hp : (6 * 191 + 1).Prime) (_ : ¬ (12 * 191 + 1).Prime) (_ : ¬ (12 * 191 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 191 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 191 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_192 (_ : (6 * 192 + 1).Prime) (_ : ¬ (12 * 192 + 1).Prime) (_ : ¬ (12 * 192 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 192 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 192 - 1 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_193 (hp : (6 * 193 + 1).Prime) (_ : ¬ (12 * 193 + 1).Prime) (_ : ¬ (12 * 193 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 193 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 193 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_194 (hp : (6 * 194 + 1).Prime) (_ : ¬ (12 * 194 + 1).Prime) (_ : ¬ (12 * 194 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 194 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 194 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_195 (_ : (6 * 195 + 1).Prime) (h1 : ¬ (12 * 195 + 1).Prime) (_ : ¬ (12 * 195 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 195 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 195 - 1 - a) + 5).Prime :=
  absurd (by norm_num) h1
private theorem exists_196 (hp : (6 * 196 + 1).Prime) (_ : ¬ (12 * 196 + 1).Prime) (_ : ¬ (12 * 196 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 196 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 196 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_197 (hp : (6 * 197 + 1).Prime) (_ : ¬ (12 * 197 + 1).Prime) (_ : ¬ (12 * 197 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 197 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 197 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_198 (hp : (6 * 198 + 1).Prime) (_ : ¬ (12 * 198 + 1).Prime) (_ : ¬ (12 * 198 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 198 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 198 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_199 (hp : (6 * 199 + 1).Prime) (_ : ¬ (12 * 199 + 1).Prime) (_ : ¬ (12 * 199 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 199 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 199 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_200 (_ : (6 * 200 + 1).Prime) (_ : ¬ (12 * 200 + 1).Prime) (h2 : ¬ (12 * 200 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 200 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 200 - 1 - a) + 5).Prime :=
  absurd (by norm_num) h2
private theorem exists_201 (hp : (6 * 201 + 1).Prime) (_ : ¬ (12 * 201 + 1).Prime) (_ : ¬ (12 * 201 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 201 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 201 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_202 (_ : (6 * 202 + 1).Prime) (_ : ¬ (12 * 202 + 1).Prime) (h2 : ¬ (12 * 202 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 202 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 202 - 1 - a) + 5).Prime :=
  absurd (by norm_num) h2
private theorem exists_203 (hp : (6 * 203 + 1).Prime) (_ : ¬ (12 * 203 + 1).Prime) (_ : ¬ (12 * 203 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 203 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 203 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_204 (hp : (6 * 204 + 1).Prime) (_ : ¬ (12 * 204 + 1).Prime) (_ : ¬ (12 * 204 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 204 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 204 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_205 (_ : (6 * 205 + 1).Prime) (_ : ¬ (12 * 205 + 1).Prime) (h2 : ¬ (12 * 205 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 205 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 205 - 1 - a) + 5).Prime :=
  absurd (by norm_num) h2
private theorem exists_206 (_ : (6 * 206 + 1).Prime) (h1 : ¬ (12 * 206 + 1).Prime) (_ : ¬ (12 * 206 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 206 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 206 - 1 - a) + 5).Prime :=
  absurd (by norm_num) h1
private theorem exists_207 (hp : (6 * 207 + 1).Prime) (_ : ¬ (12 * 207 + 1).Prime) (_ : ¬ (12 * 207 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 207 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 207 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_208 (_ : (6 * 208 + 1).Prime) (_ : ¬ (12 * 208 + 1).Prime) (_ : ¬ (12 * 208 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 208 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 208 - 1 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_209 (hp : (6 * 209 + 1).Prime) (_ : ¬ (12 * 209 + 1).Prime) (_ : ¬ (12 * 209 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 209 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 209 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_210 (hp : (6 * 210 + 1).Prime) (_ : ¬ (12 * 210 + 1).Prime) (_ : ¬ (12 * 210 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 210 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 210 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_211 (hp : (6 * 211 + 1).Prime) (_ : ¬ (12 * 211 + 1).Prime) (_ : ¬ (12 * 211 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 211 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 211 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_212 (hp : (6 * 212 + 1).Prime) (_ : ¬ (12 * 212 + 1).Prime) (_ : ¬ (12 * 212 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 212 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 212 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_213 (_ : (6 * 213 + 1).Prime) (h1 : ¬ (12 * 213 + 1).Prime) (_ : ¬ (12 * 213 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 213 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 213 - 1 - a) + 5).Prime :=
  absurd (by norm_num) h1
private theorem exists_214 (hp : (6 * 214 + 1).Prime) (_ : ¬ (12 * 214 + 1).Prime) (_ : ¬ (12 * 214 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 214 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 214 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_215 (_ : (6 * 215 + 1).Prime) (_ : ¬ (12 * 215 + 1).Prime) (h2 : ¬ (12 * 215 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 215 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 215 - 1 - a) + 5).Prime :=
  absurd (by norm_num) h2
private theorem exists_216 (_ : (6 * 216 + 1).Prime) (h1 : ¬ (12 * 216 + 1).Prime) (_ : ¬ (12 * 216 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 216 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 216 - 1 - a) + 5).Prime :=
  absurd (by norm_num) h1
private theorem exists_217 (_ : (6 * 217 + 1).Prime) (_ : ¬ (12 * 217 + 1).Prime) (_ : ¬ (12 * 217 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 217 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 217 - 1 - a) + 5).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_218 (hp : (6 * 218 + 1).Prime) (_ : ¬ (12 * 218 + 1).Prime) (_ : ¬ (12 * 218 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 218 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 218 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_219 (hp : (6 * 219 + 1).Prime) (_ : ¬ (12 * 219 + 1).Prime) (_ : ¬ (12 * 219 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 219 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 219 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_220 (_ : (6 * 220 + 1).Prime) (_ : ¬ (12 * 220 + 1).Prime) (_ : ¬ (12 * 220 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 220 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 220 - 1 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_221 (_ : (6 * 221 + 1).Prime) (_ : ¬ (12 * 221 + 1).Prime) (_ : ¬ (12 * 221 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 221 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 221 - 1 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_222 (hp : (6 * 222 + 1).Prime) (_ : ¬ (12 * 222 + 1).Prime) (_ : ¬ (12 * 222 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 222 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 222 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_223 (hp : (6 * 223 + 1).Prime) (_ : ¬ (12 * 223 + 1).Prime) (_ : ¬ (12 * 223 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 223 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 223 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_224 (hp : (6 * 224 + 1).Prime) (_ : ¬ (12 * 224 + 1).Prime) (_ : ¬ (12 * 224 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 224 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 224 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_225 (hp : (6 * 225 + 1).Prime) (_ : ¬ (12 * 225 + 1).Prime) (_ : ¬ (12 * 225 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 225 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 225 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_226 (hp : (6 * 226 + 1).Prime) (_ : ¬ (12 * 226 + 1).Prime) (_ : ¬ (12 * 226 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 226 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 226 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_227 (hp : (6 * 227 + 1).Prime) (_ : ¬ (12 * 227 + 1).Prime) (_ : ¬ (12 * 227 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 227 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 227 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_228 (hp : (6 * 228 + 1).Prime) (_ : ¬ (12 * 228 + 1).Prime) (_ : ¬ (12 * 228 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 228 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 228 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_229 (hp : (6 * 229 + 1).Prime) (_ : ¬ (12 * 229 + 1).Prime) (_ : ¬ (12 * 229 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 229 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 229 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_230 (_ : (6 * 230 + 1).Prime) (_ : ¬ (12 * 230 + 1).Prime) (_ : ¬ (12 * 230 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 230 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 230 - 1 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_231 (hp : (6 * 231 + 1).Prime) (_ : ¬ (12 * 231 + 1).Prime) (_ : ¬ (12 * 231 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 231 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 231 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_232 (hp : (6 * 232 + 1).Prime) (_ : ¬ (12 * 232 + 1).Prime) (_ : ¬ (12 * 232 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 232 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 232 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_233 (_ : (6 * 233 + 1).Prime) (h1 : ¬ (12 * 233 + 1).Prime) (_ : ¬ (12 * 233 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 233 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 233 - 1 - a) + 5).Prime :=
  absurd (by norm_num) h1
private theorem exists_234 (hp : (6 * 234 + 1).Prime) (_ : ¬ (12 * 234 + 1).Prime) (_ : ¬ (12 * 234 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 234 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 234 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_235 (hp : (6 * 235 + 1).Prime) (_ : ¬ (12 * 235 + 1).Prime) (_ : ¬ (12 * 235 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 235 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 235 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_236 (hp : (6 * 236 + 1).Prime) (_ : ¬ (12 * 236 + 1).Prime) (_ : ¬ (12 * 236 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 236 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 236 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_237 (_ : (6 * 237 + 1).Prime) (_ : ¬ (12 * 237 + 1).Prime) (h2 : ¬ (12 * 237 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 237 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 237 - 1 - a) + 5).Prime :=
  absurd (by norm_num) h2
private theorem exists_238 (_ : (6 * 238 + 1).Prime) (h1 : ¬ (12 * 238 + 1).Prime) (_ : ¬ (12 * 238 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 238 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 238 - 1 - a) + 5).Prime :=
  absurd (by norm_num) h1
private theorem exists_239 (hp : (6 * 239 + 1).Prime) (_ : ¬ (12 * 239 + 1).Prime) (_ : ¬ (12 * 239 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 239 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 239 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_240 (hp : (6 * 240 + 1).Prime) (_ : ¬ (12 * 240 + 1).Prime) (_ : ¬ (12 * 240 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 240 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 240 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_241 (_ : (6 * 241 + 1).Prime) (_ : ¬ (12 * 241 + 1).Prime) (_ : ¬ (12 * 241 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 241 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 241 - 1 - a) + 5).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_242 (_ : (6 * 242 + 1).Prime) (_ : ¬ (12 * 242 + 1).Prime) (h2 : ¬ (12 * 242 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 242 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 242 - 1 - a) + 5).Prime :=
  absurd (by norm_num) h2
private theorem exists_243 (_ : (6 * 243 + 1).Prime) (h1 : ¬ (12 * 243 + 1).Prime) (_ : ¬ (12 * 243 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 243 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 243 - 1 - a) + 5).Prime :=
  absurd (by norm_num) h1
private theorem exists_244 (hp : (6 * 244 + 1).Prime) (_ : ¬ (12 * 244 + 1).Prime) (_ : ¬ (12 * 244 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 244 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 244 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_245 (_ : (6 * 245 + 1).Prime) (_ : ¬ (12 * 245 + 1).Prime) (h2 : ¬ (12 * 245 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 245 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 245 - 1 - a) + 5).Prime :=
  absurd (by norm_num) h2
private theorem exists_246 (hp : (6 * 246 + 1).Prime) (_ : ¬ (12 * 246 + 1).Prime) (_ : ¬ (12 * 246 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 246 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 246 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_247 (_ : (6 * 247 + 1).Prime) (_ : ¬ (12 * 247 + 1).Prime) (h2 : ¬ (12 * 247 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 247 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 247 - 1 - a) + 5).Prime :=
  absurd (by norm_num) h2
private theorem exists_248 (_ : (6 * 248 + 1).Prime) (_ : ¬ (12 * 248 + 1).Prime) (_ : ¬ (12 * 248 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 248 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 248 - 1 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_249 (hp : (6 * 249 + 1).Prime) (_ : ¬ (12 * 249 + 1).Prime) (_ : ¬ (12 * 249 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 249 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 249 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_250 (hp : (6 * 250 + 1).Prime) (_ : ¬ (12 * 250 + 1).Prime) (_ : ¬ (12 * 250 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 250 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 250 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_251 (hp : (6 * 251 + 1).Prime) (_ : ¬ (12 * 251 + 1).Prime) (_ : ¬ (12 * 251 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 251 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 251 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_252 (hp : (6 * 252 + 1).Prime) (_ : ¬ (12 * 252 + 1).Prime) (_ : ¬ (12 * 252 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 252 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 252 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_253 (hp : (6 * 253 + 1).Prime) (_ : ¬ (12 * 253 + 1).Prime) (_ : ¬ (12 * 253 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 253 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 253 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_254 (hp : (6 * 254 + 1).Prime) (_ : ¬ (12 * 254 + 1).Prime) (_ : ¬ (12 * 254 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 254 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 254 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_255 (_ : (6 * 255 + 1).Prime) (h1 : ¬ (12 * 255 + 1).Prime) (_ : ¬ (12 * 255 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 255 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 255 - 1 - a) + 5).Prime :=
  absurd (by norm_num) h1
private theorem exists_256 (hp : (6 * 256 + 1).Prime) (_ : ¬ (12 * 256 + 1).Prime) (_ : ¬ (12 * 256 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 256 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 256 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_257 (_ : (6 * 257 + 1).Prime) (_ : ¬ (12 * 257 + 1).Prime) (h2 : ¬ (12 * 257 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 257 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 257 - 1 - a) + 5).Prime :=
  absurd (by norm_num) h2
private theorem exists_258 (_ : (6 * 258 + 1).Prime) (_ : ¬ (12 * 258 + 1).Prime) (_ : ¬ (12 * 258 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 258 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 258 - 1 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_259 (hp : (6 * 259 + 1).Prime) (_ : ¬ (12 * 259 + 1).Prime) (_ : ¬ (12 * 259 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 259 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 259 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_260 (hp : (6 * 260 + 1).Prime) (_ : ¬ (12 * 260 + 1).Prime) (_ : ¬ (12 * 260 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 260 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 260 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_261 (_ : (6 * 261 + 1).Prime) (_ : ¬ (12 * 261 + 1).Prime) (_ : ¬ (12 * 261 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 261 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 261 - 1 - a) + 5).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_262 (hp : (6 * 262 + 1).Prime) (_ : ¬ (12 * 262 + 1).Prime) (_ : ¬ (12 * 262 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 262 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 262 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_263 (_ : (6 * 263 + 1).Prime) (_ : ¬ (12 * 263 + 1).Prime) (_ : ¬ (12 * 263 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 263 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 263 - 1 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_264 (hp : (6 * 264 + 1).Prime) (_ : ¬ (12 * 264 + 1).Prime) (_ : ¬ (12 * 264 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 264 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 264 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_265 (hp : (6 * 265 + 1).Prime) (_ : ¬ (12 * 265 + 1).Prime) (_ : ¬ (12 * 265 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 265 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 265 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_266 (_ : (6 * 266 + 1).Prime) (_ : ¬ (12 * 266 + 1).Prime) (h2 : ¬ (12 * 266 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 266 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 266 - 1 - a) + 5).Prime :=
  absurd (by norm_num) h2
private theorem exists_267 (hp : (6 * 267 + 1).Prime) (_ : ¬ (12 * 267 + 1).Prime) (_ : ¬ (12 * 267 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 267 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 267 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_268 (_ : (6 * 268 + 1).Prime) (h1 : ¬ (12 * 268 + 1).Prime) (_ : ¬ (12 * 268 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 268 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 268 - 1 - a) + 5).Prime :=
  absurd (by norm_num) h1
private theorem exists_269 (hp : (6 * 269 + 1).Prime) (_ : ¬ (12 * 269 + 1).Prime) (_ : ¬ (12 * 269 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 269 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 269 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_270 (_ : (6 * 270 + 1).Prime) (_ : ¬ (12 * 270 + 1).Prime) (_ : ¬ (12 * 270 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 270 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 270 - 1 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_271 (_ : (6 * 271 + 1).Prime) (h1 : ¬ (12 * 271 + 1).Prime) (_ : ¬ (12 * 271 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 271 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 271 - 1 - a) + 5).Prime :=
  absurd (by norm_num) h1
private theorem exists_272 (hp : (6 * 272 + 1).Prime) (_ : ¬ (12 * 272 + 1).Prime) (_ : ¬ (12 * 272 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 272 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 272 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_273 (hp : (6 * 273 + 1).Prime) (_ : ¬ (12 * 273 + 1).Prime) (_ : ¬ (12 * 273 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 273 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 273 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_274 (hp : (6 * 274 + 1).Prime) (_ : ¬ (12 * 274 + 1).Prime) (_ : ¬ (12 * 274 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 274 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 274 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_275 (hp : (6 * 275 + 1).Prime) (_ : ¬ (12 * 275 + 1).Prime) (_ : ¬ (12 * 275 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 275 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 275 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_276 (_ : (6 * 276 + 1).Prime) (h1 : ¬ (12 * 276 + 1).Prime) (_ : ¬ (12 * 276 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 276 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 276 - 1 - a) + 5).Prime :=
  absurd (by norm_num) h1
private theorem exists_277 (_ : (6 * 277 + 1).Prime) (_ : ¬ (12 * 277 + 1).Prime) (h2 : ¬ (12 * 277 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 277 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 277 - 1 - a) + 5).Prime :=
  absurd (by norm_num) h2
private theorem exists_278 (_ : (6 * 278 + 1).Prime) (_ : ¬ (12 * 278 + 1).Prime) (_ : ¬ (12 * 278 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 278 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 278 - 1 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_279 (hp : (6 * 279 + 1).Prime) (_ : ¬ (12 * 279 + 1).Prime) (_ : ¬ (12 * 279 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 279 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 279 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_280 (hp : (6 * 280 + 1).Prime) (_ : ¬ (12 * 280 + 1).Prime) (_ : ¬ (12 * 280 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 280 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 280 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_281 (hp : (6 * 281 + 1).Prime) (_ : ¬ (12 * 281 + 1).Prime) (_ : ¬ (12 * 281 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 281 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 281 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_282 (_ : (6 * 282 + 1).Prime) (_ : ¬ (12 * 282 + 1).Prime) (_ : ¬ (12 * 282 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 282 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 282 - 1 - a) + 5).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_283 (_ : (6 * 283 + 1).Prime) (_ : ¬ (12 * 283 + 1).Prime) (_ : ¬ (12 * 283 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 283 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 283 - 1 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_284 (hp : (6 * 284 + 1).Prime) (_ : ¬ (12 * 284 + 1).Prime) (_ : ¬ (12 * 284 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 284 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 284 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_285 (hp : (6 * 285 + 1).Prime) (_ : ¬ (12 * 285 + 1).Prime) (_ : ¬ (12 * 285 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 285 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 285 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_286 (hp : (6 * 286 + 1).Prime) (_ : ¬ (12 * 286 + 1).Prime) (_ : ¬ (12 * 286 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 286 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 286 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_287 (_ : (6 * 287 + 1).Prime) (_ : ¬ (12 * 287 + 1).Prime) (_ : ¬ (12 * 287 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 287 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 287 - 1 - a) + 5).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_288 (hp : (6 * 288 + 1).Prime) (_ : ¬ (12 * 288 + 1).Prime) (_ : ¬ (12 * 288 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 288 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 288 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_289 (hp : (6 * 289 + 1).Prime) (_ : ¬ (12 * 289 + 1).Prime) (_ : ¬ (12 * 289 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 289 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 289 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_290 (_ : (6 * 290 + 1).Prime) (_ : ¬ (12 * 290 + 1).Prime) (_ : ¬ (12 * 290 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 290 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 290 - 1 - a) + 5).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_291 (_ : (6 * 291 + 1).Prime) (_ : ¬ (12 * 291 + 1).Prime) (h2 : ¬ (12 * 291 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 291 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 291 - 1 - a) + 5).Prime :=
  absurd (by norm_num) h2
private theorem exists_292 (_ : (6 * 292 + 1).Prime) (_ : ¬ (12 * 292 + 1).Prime) (_ : ¬ (12 * 292 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 292 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 292 - 1 - a) + 5).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_293 (_ : (6 * 293 + 1).Prime) (h1 : ¬ (12 * 293 + 1).Prime) (_ : ¬ (12 * 293 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 293 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 293 - 1 - a) + 5).Prime :=
  absurd (by norm_num) h1
private theorem exists_294 (hp : (6 * 294 + 1).Prime) (_ : ¬ (12 * 294 + 1).Prime) (_ : ¬ (12 * 294 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 294 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 294 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_295 (hp : (6 * 295 + 1).Prime) (_ : ¬ (12 * 295 + 1).Prime) (_ : ¬ (12 * 295 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 295 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 295 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_296 (_ : (6 * 296 + 1).Prime) (_ : ¬ (12 * 296 + 1).Prime) (_ : ¬ (12 * 296 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 296 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 296 - 1 - a) + 5).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_297 (_ : (6 * 297 + 1).Prime) (_ : ¬ (12 * 297 + 1).Prime) (_ : ¬ (12 * 297 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 297 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 297 - 1 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_298 (_ : (6 * 298 + 1).Prime) (_ : ¬ (12 * 298 + 1).Prime) (_ : ¬ (12 * 298 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 298 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 298 - 1 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_299 (hp : (6 * 299 + 1).Prime) (_ : ¬ (12 * 299 + 1).Prime) (_ : ¬ (12 * 299 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 299 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 299 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_300 (_ : (6 * 300 + 1).Prime) (_ : ¬ (12 * 300 + 1).Prime) (_ : ¬ (12 * 300 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 300 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 300 - 1 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_9_28 (k : ℕ) (hlo : 9 ≤ k) (hhi : k ≤ 28) (hp : (6 * k + 1).Prime) (h1 : ¬ (12 * k + 1).Prime) (h2 : ¬ (12 * k - 1).Prime) :
    ∃ a : ℕ, 1 ≤ a ∧ a < k ∧ (6 * a + 5).Prime ∧ (6 * (2 * k - 1 - a) + 5).Prime := by
  interval_cases k
  · exact exists_9 hp h1 h2
  · exact exists_10 hp h1 h2
  · exact exists_11 hp h1 h2
  · exact exists_12 hp h1 h2
  · exact exists_13 hp h1 h2
  · exact exists_14 hp h1 h2
  · exact exists_15 hp h1 h2
  · exact exists_16 hp h1 h2
  · exact exists_17 hp h1 h2
  · exact exists_18 hp h1 h2
  · exact exists_19 hp h1 h2
  · exact exists_20 hp h1 h2
  · exact exists_21 hp h1 h2
  · exact exists_22 hp h1 h2
  · exact exists_23 hp h1 h2
  · exact exists_24 hp h1 h2
  · exact exists_25 hp h1 h2
  · exact exists_26 hp h1 h2
  · exact exists_27 hp h1 h2
  · exact exists_28 hp h1 h2
private theorem exists_block_29_48 (k : ℕ) (hlo : 29 ≤ k) (hhi : k ≤ 48) (hp : (6 * k + 1).Prime) (h1 : ¬ (12 * k + 1).Prime) (h2 : ¬ (12 * k - 1).Prime) :
    ∃ a : ℕ, 1 ≤ a ∧ a < k ∧ (6 * a + 5).Prime ∧ (6 * (2 * k - 1 - a) + 5).Prime := by
  interval_cases k
  · exact exists_29 hp h1 h2
  · exact exists_30 hp h1 h2
  · exact exists_31 hp h1 h2
  · exact exists_32 hp h1 h2
  · exact exists_33 hp h1 h2
  · exact exists_34 hp h1 h2
  · exact exists_35 hp h1 h2
  · exact exists_36 hp h1 h2
  · exact exists_37 hp h1 h2
  · exact exists_38 hp h1 h2
  · exact exists_39 hp h1 h2
  · exact exists_40 hp h1 h2
  · exact exists_41 hp h1 h2
  · exact exists_42 hp h1 h2
  · exact exists_43 hp h1 h2
  · exact exists_44 hp h1 h2
  · exact exists_45 hp h1 h2
  · exact exists_46 hp h1 h2
  · exact exists_47 hp h1 h2
  · exact exists_48 hp h1 h2
private theorem exists_block_49_68 (k : ℕ) (hlo : 49 ≤ k) (hhi : k ≤ 68) (hp : (6 * k + 1).Prime) (h1 : ¬ (12 * k + 1).Prime) (h2 : ¬ (12 * k - 1).Prime) :
    ∃ a : ℕ, 1 ≤ a ∧ a < k ∧ (6 * a + 5).Prime ∧ (6 * (2 * k - 1 - a) + 5).Prime := by
  interval_cases k
  · exact exists_49 hp h1 h2
  · exact exists_50 hp h1 h2
  · exact exists_51 hp h1 h2
  · exact exists_52 hp h1 h2
  · exact exists_53 hp h1 h2
  · exact exists_54 hp h1 h2
  · exact exists_55 hp h1 h2
  · exact exists_56 hp h1 h2
  · exact exists_57 hp h1 h2
  · exact exists_58 hp h1 h2
  · exact exists_59 hp h1 h2
  · exact exists_60 hp h1 h2
  · exact exists_61 hp h1 h2
  · exact exists_62 hp h1 h2
  · exact exists_63 hp h1 h2
  · exact exists_64 hp h1 h2
  · exact exists_65 hp h1 h2
  · exact exists_66 hp h1 h2
  · exact exists_67 hp h1 h2
  · exact exists_68 hp h1 h2
private theorem exists_block_69_88 (k : ℕ) (hlo : 69 ≤ k) (hhi : k ≤ 88) (hp : (6 * k + 1).Prime) (h1 : ¬ (12 * k + 1).Prime) (h2 : ¬ (12 * k - 1).Prime) :
    ∃ a : ℕ, 1 ≤ a ∧ a < k ∧ (6 * a + 5).Prime ∧ (6 * (2 * k - 1 - a) + 5).Prime := by
  interval_cases k
  · exact exists_69 hp h1 h2
  · exact exists_70 hp h1 h2
  · exact exists_71 hp h1 h2
  · exact exists_72 hp h1 h2
  · exact exists_73 hp h1 h2
  · exact exists_74 hp h1 h2
  · exact exists_75 hp h1 h2
  · exact exists_76 hp h1 h2
  · exact exists_77 hp h1 h2
  · exact exists_78 hp h1 h2
  · exact exists_79 hp h1 h2
  · exact exists_80 hp h1 h2
  · exact exists_81 hp h1 h2
  · exact exists_82 hp h1 h2
  · exact exists_83 hp h1 h2
  · exact exists_84 hp h1 h2
  · exact exists_85 hp h1 h2
  · exact exists_86 hp h1 h2
  · exact exists_87 hp h1 h2
  · exact exists_88 hp h1 h2
private theorem exists_block_89_108 (k : ℕ) (hlo : 89 ≤ k) (hhi : k ≤ 108) (hp : (6 * k + 1).Prime) (h1 : ¬ (12 * k + 1).Prime) (h2 : ¬ (12 * k - 1).Prime) :
    ∃ a : ℕ, 1 ≤ a ∧ a < k ∧ (6 * a + 5).Prime ∧ (6 * (2 * k - 1 - a) + 5).Prime := by
  interval_cases k
  · exact exists_89 hp h1 h2
  · exact exists_90 hp h1 h2
  · exact exists_91 hp h1 h2
  · exact exists_92 hp h1 h2
  · exact exists_93 hp h1 h2
  · exact exists_94 hp h1 h2
  · exact exists_95 hp h1 h2
  · exact exists_96 hp h1 h2
  · exact exists_97 hp h1 h2
  · exact exists_98 hp h1 h2
  · exact exists_99 hp h1 h2
  · exact exists_100 hp h1 h2
  · exact exists_101 hp h1 h2
  · exact exists_102 hp h1 h2
  · exact exists_103 hp h1 h2
  · exact exists_104 hp h1 h2
  · exact exists_105 hp h1 h2
  · exact exists_106 hp h1 h2
  · exact exists_107 hp h1 h2
  · exact exists_108 hp h1 h2
private theorem exists_block_109_128 (k : ℕ) (hlo : 109 ≤ k) (hhi : k ≤ 128) (hp : (6 * k + 1).Prime) (h1 : ¬ (12 * k + 1).Prime) (h2 : ¬ (12 * k - 1).Prime) :
    ∃ a : ℕ, 1 ≤ a ∧ a < k ∧ (6 * a + 5).Prime ∧ (6 * (2 * k - 1 - a) + 5).Prime := by
  interval_cases k
  · exact exists_109 hp h1 h2
  · exact exists_110 hp h1 h2
  · exact exists_111 hp h1 h2
  · exact exists_112 hp h1 h2
  · exact exists_113 hp h1 h2
  · exact exists_114 hp h1 h2
  · exact exists_115 hp h1 h2
  · exact exists_116 hp h1 h2
  · exact exists_117 hp h1 h2
  · exact exists_118 hp h1 h2
  · exact exists_119 hp h1 h2
  · exact exists_120 hp h1 h2
  · exact exists_121 hp h1 h2
  · exact exists_122 hp h1 h2
  · exact exists_123 hp h1 h2
  · exact exists_124 hp h1 h2
  · exact exists_125 hp h1 h2
  · exact exists_126 hp h1 h2
  · exact exists_127 hp h1 h2
  · exact exists_128 hp h1 h2
private theorem exists_block_129_148 (k : ℕ) (hlo : 129 ≤ k) (hhi : k ≤ 148) (hp : (6 * k + 1).Prime) (h1 : ¬ (12 * k + 1).Prime) (h2 : ¬ (12 * k - 1).Prime) :
    ∃ a : ℕ, 1 ≤ a ∧ a < k ∧ (6 * a + 5).Prime ∧ (6 * (2 * k - 1 - a) + 5).Prime := by
  interval_cases k
  · exact exists_129 hp h1 h2
  · exact exists_130 hp h1 h2
  · exact exists_131 hp h1 h2
  · exact exists_132 hp h1 h2
  · exact exists_133 hp h1 h2
  · exact exists_134 hp h1 h2
  · exact exists_135 hp h1 h2
  · exact exists_136 hp h1 h2
  · exact exists_137 hp h1 h2
  · exact exists_138 hp h1 h2
  · exact exists_139 hp h1 h2
  · exact exists_140 hp h1 h2
  · exact exists_141 hp h1 h2
  · exact exists_142 hp h1 h2
  · exact exists_143 hp h1 h2
  · exact exists_144 hp h1 h2
  · exact exists_145 hp h1 h2
  · exact exists_146 hp h1 h2
  · exact exists_147 hp h1 h2
  · exact exists_148 hp h1 h2
private theorem exists_block_149_168 (k : ℕ) (hlo : 149 ≤ k) (hhi : k ≤ 168) (hp : (6 * k + 1).Prime) (h1 : ¬ (12 * k + 1).Prime) (h2 : ¬ (12 * k - 1).Prime) :
    ∃ a : ℕ, 1 ≤ a ∧ a < k ∧ (6 * a + 5).Prime ∧ (6 * (2 * k - 1 - a) + 5).Prime := by
  interval_cases k
  · exact exists_149 hp h1 h2
  · exact exists_150 hp h1 h2
  · exact exists_151 hp h1 h2
  · exact exists_152 hp h1 h2
  · exact exists_153 hp h1 h2
  · exact exists_154 hp h1 h2
  · exact exists_155 hp h1 h2
  · exact exists_156 hp h1 h2
  · exact exists_157 hp h1 h2
  · exact exists_158 hp h1 h2
  · exact exists_159 hp h1 h2
  · exact exists_160 hp h1 h2
  · exact exists_161 hp h1 h2
  · exact exists_162 hp h1 h2
  · exact exists_163 hp h1 h2
  · exact exists_164 hp h1 h2
  · exact exists_165 hp h1 h2
  · exact exists_166 hp h1 h2
  · exact exists_167 hp h1 h2
  · exact exists_168 hp h1 h2
private theorem exists_block_169_188 (k : ℕ) (hlo : 169 ≤ k) (hhi : k ≤ 188) (hp : (6 * k + 1).Prime) (h1 : ¬ (12 * k + 1).Prime) (h2 : ¬ (12 * k - 1).Prime) :
    ∃ a : ℕ, 1 ≤ a ∧ a < k ∧ (6 * a + 5).Prime ∧ (6 * (2 * k - 1 - a) + 5).Prime := by
  interval_cases k
  · exact exists_169 hp h1 h2
  · exact exists_170 hp h1 h2
  · exact exists_171 hp h1 h2
  · exact exists_172 hp h1 h2
  · exact exists_173 hp h1 h2
  · exact exists_174 hp h1 h2
  · exact exists_175 hp h1 h2
  · exact exists_176 hp h1 h2
  · exact exists_177 hp h1 h2
  · exact exists_178 hp h1 h2
  · exact exists_179 hp h1 h2
  · exact exists_180 hp h1 h2
  · exact exists_181 hp h1 h2
  · exact exists_182 hp h1 h2
  · exact exists_183 hp h1 h2
  · exact exists_184 hp h1 h2
  · exact exists_185 hp h1 h2
  · exact exists_186 hp h1 h2
  · exact exists_187 hp h1 h2
  · exact exists_188 hp h1 h2
private theorem exists_block_189_208 (k : ℕ) (hlo : 189 ≤ k) (hhi : k ≤ 208) (hp : (6 * k + 1).Prime) (h1 : ¬ (12 * k + 1).Prime) (h2 : ¬ (12 * k - 1).Prime) :
    ∃ a : ℕ, 1 ≤ a ∧ a < k ∧ (6 * a + 5).Prime ∧ (6 * (2 * k - 1 - a) + 5).Prime := by
  interval_cases k
  · exact exists_189 hp h1 h2
  · exact exists_190 hp h1 h2
  · exact exists_191 hp h1 h2
  · exact exists_192 hp h1 h2
  · exact exists_193 hp h1 h2
  · exact exists_194 hp h1 h2
  · exact exists_195 hp h1 h2
  · exact exists_196 hp h1 h2
  · exact exists_197 hp h1 h2
  · exact exists_198 hp h1 h2
  · exact exists_199 hp h1 h2
  · exact exists_200 hp h1 h2
  · exact exists_201 hp h1 h2
  · exact exists_202 hp h1 h2
  · exact exists_203 hp h1 h2
  · exact exists_204 hp h1 h2
  · exact exists_205 hp h1 h2
  · exact exists_206 hp h1 h2
  · exact exists_207 hp h1 h2
  · exact exists_208 hp h1 h2
private theorem exists_block_209_228 (k : ℕ) (hlo : 209 ≤ k) (hhi : k ≤ 228) (hp : (6 * k + 1).Prime) (h1 : ¬ (12 * k + 1).Prime) (h2 : ¬ (12 * k - 1).Prime) :
    ∃ a : ℕ, 1 ≤ a ∧ a < k ∧ (6 * a + 5).Prime ∧ (6 * (2 * k - 1 - a) + 5).Prime := by
  interval_cases k
  · exact exists_209 hp h1 h2
  · exact exists_210 hp h1 h2
  · exact exists_211 hp h1 h2
  · exact exists_212 hp h1 h2
  · exact exists_213 hp h1 h2
  · exact exists_214 hp h1 h2
  · exact exists_215 hp h1 h2
  · exact exists_216 hp h1 h2
  · exact exists_217 hp h1 h2
  · exact exists_218 hp h1 h2
  · exact exists_219 hp h1 h2
  · exact exists_220 hp h1 h2
  · exact exists_221 hp h1 h2
  · exact exists_222 hp h1 h2
  · exact exists_223 hp h1 h2
  · exact exists_224 hp h1 h2
  · exact exists_225 hp h1 h2
  · exact exists_226 hp h1 h2
  · exact exists_227 hp h1 h2
  · exact exists_228 hp h1 h2
private theorem exists_block_229_248 (k : ℕ) (hlo : 229 ≤ k) (hhi : k ≤ 248) (hp : (6 * k + 1).Prime) (h1 : ¬ (12 * k + 1).Prime) (h2 : ¬ (12 * k - 1).Prime) :
    ∃ a : ℕ, 1 ≤ a ∧ a < k ∧ (6 * a + 5).Prime ∧ (6 * (2 * k - 1 - a) + 5).Prime := by
  interval_cases k
  · exact exists_229 hp h1 h2
  · exact exists_230 hp h1 h2
  · exact exists_231 hp h1 h2
  · exact exists_232 hp h1 h2
  · exact exists_233 hp h1 h2
  · exact exists_234 hp h1 h2
  · exact exists_235 hp h1 h2
  · exact exists_236 hp h1 h2
  · exact exists_237 hp h1 h2
  · exact exists_238 hp h1 h2
  · exact exists_239 hp h1 h2
  · exact exists_240 hp h1 h2
  · exact exists_241 hp h1 h2
  · exact exists_242 hp h1 h2
  · exact exists_243 hp h1 h2
  · exact exists_244 hp h1 h2
  · exact exists_245 hp h1 h2
  · exact exists_246 hp h1 h2
  · exact exists_247 hp h1 h2
  · exact exists_248 hp h1 h2
private theorem exists_block_249_268 (k : ℕ) (hlo : 249 ≤ k) (hhi : k ≤ 268) (hp : (6 * k + 1).Prime) (h1 : ¬ (12 * k + 1).Prime) (h2 : ¬ (12 * k - 1).Prime) :
    ∃ a : ℕ, 1 ≤ a ∧ a < k ∧ (6 * a + 5).Prime ∧ (6 * (2 * k - 1 - a) + 5).Prime := by
  interval_cases k
  · exact exists_249 hp h1 h2
  · exact exists_250 hp h1 h2
  · exact exists_251 hp h1 h2
  · exact exists_252 hp h1 h2
  · exact exists_253 hp h1 h2
  · exact exists_254 hp h1 h2
  · exact exists_255 hp h1 h2
  · exact exists_256 hp h1 h2
  · exact exists_257 hp h1 h2
  · exact exists_258 hp h1 h2
  · exact exists_259 hp h1 h2
  · exact exists_260 hp h1 h2
  · exact exists_261 hp h1 h2
  · exact exists_262 hp h1 h2
  · exact exists_263 hp h1 h2
  · exact exists_264 hp h1 h2
  · exact exists_265 hp h1 h2
  · exact exists_266 hp h1 h2
  · exact exists_267 hp h1 h2
  · exact exists_268 hp h1 h2
private theorem exists_block_269_288 (k : ℕ) (hlo : 269 ≤ k) (hhi : k ≤ 288) (hp : (6 * k + 1).Prime) (h1 : ¬ (12 * k + 1).Prime) (h2 : ¬ (12 * k - 1).Prime) :
    ∃ a : ℕ, 1 ≤ a ∧ a < k ∧ (6 * a + 5).Prime ∧ (6 * (2 * k - 1 - a) + 5).Prime := by
  interval_cases k
  · exact exists_269 hp h1 h2
  · exact exists_270 hp h1 h2
  · exact exists_271 hp h1 h2
  · exact exists_272 hp h1 h2
  · exact exists_273 hp h1 h2
  · exact exists_274 hp h1 h2
  · exact exists_275 hp h1 h2
  · exact exists_276 hp h1 h2
  · exact exists_277 hp h1 h2
  · exact exists_278 hp h1 h2
  · exact exists_279 hp h1 h2
  · exact exists_280 hp h1 h2
  · exact exists_281 hp h1 h2
  · exact exists_282 hp h1 h2
  · exact exists_283 hp h1 h2
  · exact exists_284 hp h1 h2
  · exact exists_285 hp h1 h2
  · exact exists_286 hp h1 h2
  · exact exists_287 hp h1 h2
  · exact exists_288 hp h1 h2
private theorem exists_block_289_300 (k : ℕ) (hlo : 289 ≤ k) (hhi : k ≤ 300) (hp : (6 * k + 1).Prime) (h1 : ¬ (12 * k + 1).Prime) (h2 : ¬ (12 * k - 1).Prime) :
    ∃ a : ℕ, 1 ≤ a ∧ a < k ∧ (6 * a + 5).Prime ∧ (6 * (2 * k - 1 - a) + 5).Prime := by
  interval_cases k
  · exact exists_289 hp h1 h2
  · exact exists_290 hp h1 h2
  · exact exists_291 hp h1 h2
  · exact exists_292 hp h1 h2
  · exact exists_293 hp h1 h2
  · exact exists_294 hp h1 h2
  · exact exists_295 hp h1 h2
  · exact exists_296 hp h1 h2
  · exact exists_297 hp h1 h2
  · exact exists_298 hp h1 h2
  · exact exists_299 hp h1 h2
  · exact exists_300 hp h1 h2

private theorem exists_of_range (k : ℕ) (hn : 8 < k) (hN : k ≤ 300) (hp : (6 * k + 1).Prime) (h1 : ¬ (12 * k + 1).Prime) (h2 : ¬ (12 * k - 1).Prime) :
    ∃ a : ℕ, 1 ≤ a ∧ a < k ∧ (6 * a + 5).Prime ∧ (6 * (2 * k - 1 - a) + 5).Prime := by
  rcases Nat.lt_or_ge k 29 with h29 | h29
  · exact exists_block_9_28 k (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h29) hp h1 h2
  rcases Nat.lt_or_ge k 49 with h49 | h49
  · exact exists_block_29_48 k h29 (Nat.lt_succ_iff.mp h49) hp h1 h2
  rcases Nat.lt_or_ge k 69 with h69 | h69
  · exact exists_block_49_68 k h49 (Nat.lt_succ_iff.mp h69) hp h1 h2
  rcases Nat.lt_or_ge k 89 with h89 | h89
  · exact exists_block_69_88 k h69 (Nat.lt_succ_iff.mp h89) hp h1 h2
  rcases Nat.lt_or_ge k 109 with h109 | h109
  · exact exists_block_89_108 k h89 (Nat.lt_succ_iff.mp h109) hp h1 h2
  rcases Nat.lt_or_ge k 129 with h129 | h129
  · exact exists_block_109_128 k h109 (Nat.lt_succ_iff.mp h129) hp h1 h2
  rcases Nat.lt_or_ge k 149 with h149 | h149
  · exact exists_block_129_148 k h129 (Nat.lt_succ_iff.mp h149) hp h1 h2
  rcases Nat.lt_or_ge k 169 with h169 | h169
  · exact exists_block_149_168 k h149 (Nat.lt_succ_iff.mp h169) hp h1 h2
  rcases Nat.lt_or_ge k 189 with h189 | h189
  · exact exists_block_169_188 k h169 (Nat.lt_succ_iff.mp h189) hp h1 h2
  rcases Nat.lt_or_ge k 209 with h209 | h209
  · exact exists_block_189_208 k h189 (Nat.lt_succ_iff.mp h209) hp h1 h2
  rcases Nat.lt_or_ge k 229 with h229 | h229
  · exact exists_block_209_228 k h209 (Nat.lt_succ_iff.mp h229) hp h1 h2
  rcases Nat.lt_or_ge k 249 with h249 | h249
  · exact exists_block_229_248 k h229 (Nat.lt_succ_iff.mp h249) hp h1 h2
  rcases Nat.lt_or_ge k 269 with h269 | h269
  · exact exists_block_249_268 k h249 (Nat.lt_succ_iff.mp h269) hp h1 h2
  rcases Nat.lt_or_ge k 289 with h289 | h289
  · exact exists_block_269_288 k h269 (Nat.lt_succ_iff.mp h289) hp h1 h2
  exact exists_block_289_300 k h289 hN hp h1 h2

def H1 : Prop :=
  ∀ k : ℕ, 8 < k → k ≤ 300 → (6 * k + 1).Prime → ¬ (12 * k + 1).Prime → ¬ (12 * k - 1).Prime → ∃ a : ℕ, 1 ≤ a ∧ a < k ∧ (6 * a + 5).Prime ∧ (6 * (2 * k - 1 - a) + 5).Prime

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → (6 * k + 1).Prime → ¬ (12 * k + 1).Prime → ¬ (12 * k - 1).Prime → ∃ a : ℕ, 1 ≤ a ∧ a < k ∧ (6 * a + 5).Prime ∧ (6 * (2 * k - 1 - a) + 5).Prime

theorem H1_holds : H1 := by
  intro k hk hN hp h1 h2
  exact exists_of_range k hk hN hp h1 h2

theorem main : H1 → H2 → OMA.R_oeis_a387947_R1_H2_R1_H1_R2.H1 := by
  intro h1 h2 k hk hp hn1 hn2
  rcases Nat.lt_or_ge 300 k with h | h
  · exact h2 k h hp hn1 hn2
  · exact h1 k (by omega) h hp hn1 hn2

end OMA.R_oeis_a387947_R1_H2_R1_H1_R2_H1_R1
