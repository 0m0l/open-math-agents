import OMAReductions.R_oeis_a387947_R1_H2_R1_H1_R2
import Mathlib

/-
  Every k with 8 ≤ k ≤ 300 satisfies the A387947 H2 prime-sum witness.
  The leftover is every k > 300.
-/

namespace OMA.R_oeis_a387947_R1_H2_R1_H1_R2_H2_R1

private theorem exists_8 (_ : (6 * 8 + 5).Prime) (h1 : ¬ (12 * 8 + 7).Prime) (_ : ¬ (12 * 8 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 8 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 8 + 1 - a) + 5).Prime :=
  absurd (by norm_num) h1
private theorem exists_9 (_ : (6 * 9 + 5).Prime) (_ : ¬ (12 * 9 + 7).Prime) (h2 : ¬ (12 * 9 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 9 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 9 + 1 - a) + 5).Prime :=
  absurd (by norm_num) h2
private theorem exists_10 (hp : (6 * 10 + 5).Prime) (_ : ¬ (12 * 10 + 7).Prime) (_ : ¬ (12 * 10 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 10 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 10 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_11 (_ : (6 * 11 + 5).Prime) (h1 : ¬ (12 * 11 + 7).Prime) (_ : ¬ (12 * 11 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 11 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 11 + 1 - a) + 5).Prime :=
  absurd (by norm_num) h1
private theorem exists_12 (hp : (6 * 12 + 5).Prime) (_ : ¬ (12 * 12 + 7).Prime) (_ : ¬ (12 * 12 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 12 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 12 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_13 (_ : (6 * 13 + 5).Prime) (h1 : ¬ (12 * 13 + 7).Prime) (_ : ¬ (12 * 13 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 13 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 13 + 1 - a) + 5).Prime :=
  absurd (by norm_num) h1
private theorem exists_14 (_ : (6 * 14 + 5).Prime) (_ : ¬ (12 * 14 + 7).Prime) (h2 : ¬ (12 * 14 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 14 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 14 + 1 - a) + 5).Prime :=
  absurd (by norm_num) h2
private theorem exists_15 (hp : (6 * 15 + 5).Prime) (_ : ¬ (12 * 15 + 7).Prime) (_ : ¬ (12 * 15 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 15 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 15 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_16 (_ : (6 * 16 + 5).Prime) (h1 : ¬ (12 * 16 + 7).Prime) (_ : ¬ (12 * 16 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 16 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 16 + 1 - a) + 5).Prime :=
  absurd (by norm_num) h1
private theorem exists_17 (_ : (6 * 17 + 5).Prime) (h1 : ¬ (12 * 17 + 7).Prime) (_ : ¬ (12 * 17 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 17 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 17 + 1 - a) + 5).Prime :=
  absurd (by norm_num) h1
private theorem exists_18 (_ : (6 * 18 + 5).Prime) (h1 : ¬ (12 * 18 + 7).Prime) (_ : ¬ (12 * 18 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 18 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 18 + 1 - a) + 5).Prime :=
  absurd (by norm_num) h1
private theorem exists_19 (hp : (6 * 19 + 5).Prime) (_ : ¬ (12 * 19 + 7).Prime) (_ : ¬ (12 * 19 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 19 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 19 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_20 (hp : (6 * 20 + 5).Prime) (_ : ¬ (12 * 20 + 7).Prime) (_ : ¬ (12 * 20 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 20 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 20 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_21 (_ : (6 * 21 + 5).Prime) (_ : ¬ (12 * 21 + 7).Prime) (h2 : ¬ (12 * 21 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 21 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 21 + 1 - a) + 5).Prime :=
  absurd (by norm_num) h2
private theorem exists_22 (_ : (6 * 22 + 5).Prime) (h1 : ¬ (12 * 22 + 7).Prime) (_ : ¬ (12 * 22 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 22 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 22 + 1 - a) + 5).Prime :=
  absurd (by norm_num) h1
private theorem exists_23 (hp : (6 * 23 + 5).Prime) (_ : ¬ (12 * 23 + 7).Prime) (_ : ¬ (12 * 23 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 23 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 23 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_24 (_ : (6 * 24 + 5).Prime) (_ : ¬ (12 * 24 + 7).Prime) (h2 : ¬ (12 * 24 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 24 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 24 + 1 - a) + 5).Prime :=
  absurd (by norm_num) h2
private theorem exists_25 (hp : (6 * 25 + 5).Prime) (_ : ¬ (12 * 25 + 7).Prime) (_ : ¬ (12 * 25 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 25 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 25 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_26 (hp : (6 * 26 + 5).Prime) (_ : ¬ (12 * 26 + 7).Prime) (_ : ¬ (12 * 26 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 26 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 26 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_27 (_ : (6 * 27 + 5).Prime) (h1 : ¬ (12 * 27 + 7).Prime) (_ : ¬ (12 * 27 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 27 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 27 + 1 - a) + 5).Prime :=
  absurd (by norm_num) h1
private theorem exists_28 (_ : (6 * 28 + 5).Prime) (_ : ¬ (12 * 28 + 7).Prime) (_ : ¬ (12 * 28 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 28 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 28 + 1 - a) + 5).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_29 (_ : (6 * 29 + 5).Prime) (_ : ¬ (12 * 29 + 7).Prime) (h2 : ¬ (12 * 29 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 29 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 29 + 1 - a) + 5).Prime :=
  absurd (by norm_num) h2
private theorem exists_30 (hp : (6 * 30 + 5).Prime) (_ : ¬ (12 * 30 + 7).Prime) (_ : ¬ (12 * 30 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 30 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 30 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_31 (_ : (6 * 31 + 5).Prime) (h1 : ¬ (12 * 31 + 7).Prime) (_ : ¬ (12 * 31 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 31 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 31 + 1 - a) + 5).Prime :=
  absurd (by norm_num) h1
private theorem exists_32 (_ : (6 * 32 + 5).Prime) (_ : ¬ (12 * 32 + 7).Prime) (h2 : ¬ (12 * 32 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 32 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 32 + 1 - a) + 5).Prime :=
  absurd (by norm_num) h2
private theorem exists_33 (hp : (6 * 33 + 5).Prime) (_ : ¬ (12 * 33 + 7).Prime) (_ : ¬ (12 * 33 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 33 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 33 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_34 (hp : (6 * 34 + 5).Prime) (_ : ¬ (12 * 34 + 7).Prime) (_ : ¬ (12 * 34 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 34 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 34 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_35 (hp : (6 * 35 + 5).Prime) (_ : ¬ (12 * 35 + 7).Prime) (_ : ¬ (12 * 35 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 35 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 35 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_36 (hp : (6 * 36 + 5).Prime) (_ : ¬ (12 * 36 + 7).Prime) (_ : ¬ (12 * 36 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 36 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 36 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_37 (_ : (6 * 37 + 5).Prime) (_ : ¬ (12 * 37 + 7).Prime) (h2 : ¬ (12 * 37 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 37 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 37 + 1 - a) + 5).Prime :=
  absurd (by norm_num) h2
private theorem exists_38 (_ : (6 * 38 + 5).Prime) (h1 : ¬ (12 * 38 + 7).Prime) (_ : ¬ (12 * 38 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 38 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 38 + 1 - a) + 5).Prime :=
  absurd (by norm_num) h1
private theorem exists_39 (_ : (6 * 39 + 5).Prime) (_ : ¬ (12 * 39 + 7).Prime) (_ : ¬ (12 * 39 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 39 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 39 + 1 - a) + 5).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40 (hp : (6 * 40 + 5).Prime) (_ : ¬ (12 * 40 + 7).Prime) (_ : ¬ (12 * 40 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 40 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 40 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_41 (_ : (6 * 41 + 5).Prime) (h1 : ¬ (12 * 41 + 7).Prime) (_ : ¬ (12 * 41 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 41 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 41 + 1 - a) + 5).Prime :=
  absurd (by norm_num) h1
private theorem exists_42 (_ : (6 * 42 + 5).Prime) (_ : ¬ (12 * 42 + 7).Prime) (h2 : ¬ (12 * 42 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 42 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 42 + 1 - a) + 5).Prime :=
  absurd (by norm_num) h2
private theorem exists_43 (_ : (6 * 43 + 5).Prime) (h1 : ¬ (12 * 43 + 7).Prime) (_ : ¬ (12 * 43 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 43 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 43 + 1 - a) + 5).Prime :=
  absurd (by norm_num) h1
private theorem exists_44 (_ : (6 * 44 + 5).Prime) (_ : ¬ (12 * 44 + 7).Prime) (_ : ¬ (12 * 44 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 44 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 44 + 1 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_45 (hp : (6 * 45 + 5).Prime) (_ : ¬ (12 * 45 + 7).Prime) (_ : ¬ (12 * 45 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 45 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 45 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_46 (_ : (6 * 46 + 5).Prime) (_ : ¬ (12 * 46 + 7).Prime) (h2 : ¬ (12 * 46 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 46 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 46 + 1 - a) + 5).Prime :=
  absurd (by norm_num) h2
private theorem exists_47 (hp : (6 * 47 + 5).Prime) (_ : ¬ (12 * 47 + 7).Prime) (_ : ¬ (12 * 47 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 47 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 47 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_48 (_ : (6 * 48 + 5).Prime) (_ : ¬ (12 * 48 + 7).Prime) (_ : ¬ (12 * 48 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 48 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 48 + 1 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_49 (hp : (6 * 49 + 5).Prime) (_ : ¬ (12 * 49 + 7).Prime) (_ : ¬ (12 * 49 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 49 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 49 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_50 (hp : (6 * 50 + 5).Prime) (_ : ¬ (12 * 50 + 7).Prime) (_ : ¬ (12 * 50 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 50 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 50 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_51 (_ : (6 * 51 + 5).Prime) (h1 : ¬ (12 * 51 + 7).Prime) (_ : ¬ (12 * 51 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 51 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 51 + 1 - a) + 5).Prime :=
  absurd (by norm_num) h1
private theorem exists_52 (_ : (6 * 52 + 5).Prime) (h1 : ¬ (12 * 52 + 7).Prime) (_ : ¬ (12 * 52 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 52 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 52 + 1 - a) + 5).Prime :=
  absurd (by norm_num) h1
private theorem exists_53 (hp : (6 * 53 + 5).Prime) (_ : ¬ (12 * 53 + 7).Prime) (_ : ¬ (12 * 53 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 53 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 53 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_54 (hp : (6 * 54 + 5).Prime) (_ : ¬ (12 * 54 + 7).Prime) (_ : ¬ (12 * 54 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 54 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 54 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_55 (hp : (6 * 55 + 5).Prime) (_ : ¬ (12 * 55 + 7).Prime) (_ : ¬ (12 * 55 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 55 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 55 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_56 (hp : (6 * 56 + 5).Prime) (_ : ¬ (12 * 56 + 7).Prime) (_ : ¬ (12 * 56 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 56 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 56 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_57 (_ : (6 * 57 + 5).Prime) (h1 : ¬ (12 * 57 + 7).Prime) (_ : ¬ (12 * 57 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 57 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 57 + 1 - a) + 5).Prime :=
  absurd (by norm_num) h1
private theorem exists_58 (_ : (6 * 58 + 5).Prime) (_ : ¬ (12 * 58 + 7).Prime) (h2 : ¬ (12 * 58 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 58 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 58 + 1 - a) + 5).Prime :=
  absurd (by norm_num) h2
private theorem exists_59 (_ : (6 * 59 + 5).Prime) (_ : ¬ (12 * 59 + 7).Prime) (_ : ¬ (12 * 59 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 59 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 59 + 1 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_60 (hp : (6 * 60 + 5).Prime) (_ : ¬ (12 * 60 + 7).Prime) (_ : ¬ (12 * 60 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 60 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 60 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_61 (hp : (6 * 61 + 5).Prime) (_ : ¬ (12 * 61 + 7).Prime) (_ : ¬ (12 * 61 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 61 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 61 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_62 (hp : (6 * 62 + 5).Prime) (_ : ¬ (12 * 62 + 7).Prime) (_ : ¬ (12 * 62 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 62 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 62 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_63 (_ : (6 * 63 + 5).Prime) (_ : ¬ (12 * 63 + 7).Prime) (h2 : ¬ (12 * 63 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 63 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 63 + 1 - a) + 5).Prime :=
  absurd (by norm_num) h2
private theorem exists_64 (_ : (6 * 64 + 5).Prime) (_ : ¬ (12 * 64 + 7).Prime) (h2 : ¬ (12 * 64 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 64 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 64 + 1 - a) + 5).Prime :=
  absurd (by norm_num) h2
private theorem exists_65 (hp : (6 * 65 + 5).Prime) (_ : ¬ (12 * 65 + 7).Prime) (_ : ¬ (12 * 65 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 65 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 65 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_66 (_ : (6 * 66 + 5).Prime) (_ : ¬ (12 * 66 + 7).Prime) (h2 : ¬ (12 * 66 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 66 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 66 + 1 - a) + 5).Prime :=
  absurd (by norm_num) h2
private theorem exists_67 (hp : (6 * 67 + 5).Prime) (_ : ¬ (12 * 67 + 7).Prime) (_ : ¬ (12 * 67 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 67 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 67 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_68 (hp : (6 * 68 + 5).Prime) (_ : ¬ (12 * 68 + 7).Prime) (_ : ¬ (12 * 68 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 68 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 68 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_69 (_ : (6 * 69 + 5).Prime) (_ : ¬ (12 * 69 + 7).Prime) (_ : ¬ (12 * 69 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 69 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 69 + 1 - a) + 5).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_70 (hp : (6 * 70 + 5).Prime) (_ : ¬ (12 * 70 + 7).Prime) (_ : ¬ (12 * 70 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 70 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 70 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_71 (_ : (6 * 71 + 5).Prime) (h1 : ¬ (12 * 71 + 7).Prime) (_ : ¬ (12 * 71 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 71 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 71 + 1 - a) + 5).Prime :=
  absurd (by norm_num) h1
private theorem exists_72 (hp : (6 * 72 + 5).Prime) (_ : ¬ (12 * 72 + 7).Prime) (_ : ¬ (12 * 72 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 72 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 72 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_73 (_ : (6 * 73 + 5).Prime) (h1 : ¬ (12 * 73 + 7).Prime) (_ : ¬ (12 * 73 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 73 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 73 + 1 - a) + 5).Prime :=
  absurd (by norm_num) h1
private theorem exists_74 (_ : (6 * 74 + 5).Prime) (_ : ¬ (12 * 74 + 7).Prime) (_ : ¬ (12 * 74 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 74 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 74 + 1 - a) + 5).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_75 (hp : (6 * 75 + 5).Prime) (_ : ¬ (12 * 75 + 7).Prime) (_ : ¬ (12 * 75 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 75 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 75 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_76 (_ : (6 * 76 + 5).Prime) (h1 : ¬ (12 * 76 + 7).Prime) (_ : ¬ (12 * 76 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 76 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 76 + 1 - a) + 5).Prime :=
  absurd (by norm_num) h1
private theorem exists_77 (_ : (6 * 77 + 5).Prime) (_ : ¬ (12 * 77 + 7).Prime) (h2 : ¬ (12 * 77 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 77 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 77 + 1 - a) + 5).Prime :=
  absurd (by norm_num) h2
private theorem exists_78 (hp : (6 * 78 + 5).Prime) (_ : ¬ (12 * 78 + 7).Prime) (_ : ¬ (12 * 78 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 78 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 78 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_79 (_ : (6 * 79 + 5).Prime) (_ : ¬ (12 * 79 + 7).Prime) (h2 : ¬ (12 * 79 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 79 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 79 + 1 - a) + 5).Prime :=
  absurd (by norm_num) h2
private theorem exists_80 (hp : (6 * 80 + 5).Prime) (_ : ¬ (12 * 80 + 7).Prime) (_ : ¬ (12 * 80 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 80 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 80 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_81 (_ : (6 * 81 + 5).Prime) (_ : ¬ (12 * 81 + 7).Prime) (h2 : ¬ (12 * 81 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 81 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 81 + 1 - a) + 5).Prime :=
  absurd (by norm_num) h2
private theorem exists_82 (hp : (6 * 82 + 5).Prime) (_ : ¬ (12 * 82 + 7).Prime) (_ : ¬ (12 * 82 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 82 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 82 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_83 (_ : (6 * 83 + 5).Prime) (_ : ¬ (12 * 83 + 7).Prime) (_ : ¬ (12 * 83 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 83 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 83 + 1 - a) + 5).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_84 (_ : (6 * 84 + 5).Prime) (_ : ¬ (12 * 84 + 7).Prime) (h2 : ¬ (12 * 84 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 84 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 84 + 1 - a) + 5).Prime :=
  absurd (by norm_num) h2
private theorem exists_85 (hp : (6 * 85 + 5).Prime) (_ : ¬ (12 * 85 + 7).Prime) (_ : ¬ (12 * 85 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 85 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 85 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_86 (_ : (6 * 86 + 5).Prime) (h1 : ¬ (12 * 86 + 7).Prime) (_ : ¬ (12 * 86 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 86 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 86 + 1 - a) + 5).Prime :=
  absurd (by norm_num) h1
private theorem exists_87 (hp : (6 * 87 + 5).Prime) (_ : ¬ (12 * 87 + 7).Prime) (_ : ¬ (12 * 87 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 87 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 87 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_88 (hp : (6 * 88 + 5).Prime) (_ : ¬ (12 * 88 + 7).Prime) (_ : ¬ (12 * 88 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 88 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 88 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_89 (hp : (6 * 89 + 5).Prime) (_ : ¬ (12 * 89 + 7).Prime) (_ : ¬ (12 * 89 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 89 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 89 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_90 (hp : (6 * 90 + 5).Prime) (_ : ¬ (12 * 90 + 7).Prime) (_ : ¬ (12 * 90 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 90 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 90 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_91 (hp : (6 * 91 + 5).Prime) (_ : ¬ (12 * 91 + 7).Prime) (_ : ¬ (12 * 91 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 91 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 91 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_92 (_ : (6 * 92 + 5).Prime) (_ : ¬ (12 * 92 + 7).Prime) (h2 : ¬ (12 * 92 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 92 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 92 + 1 - a) + 5).Prime :=
  absurd (by norm_num) h2
private theorem exists_93 (_ : (6 * 93 + 5).Prime) (h1 : ¬ (12 * 93 + 7).Prime) (_ : ¬ (12 * 93 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 93 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 93 + 1 - a) + 5).Prime :=
  absurd (by norm_num) h1
private theorem exists_94 (_ : (6 * 94 + 5).Prime) (_ : ¬ (12 * 94 + 7).Prime) (_ : ¬ (12 * 94 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 94 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 94 + 1 - a) + 5).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_95 (hp : (6 * 95 + 5).Prime) (_ : ¬ (12 * 95 + 7).Prime) (_ : ¬ (12 * 95 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 95 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 95 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_96 (hp : (6 * 96 + 5).Prime) (_ : ¬ (12 * 96 + 7).Prime) (_ : ¬ (12 * 96 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 96 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 96 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_97 (_ : (6 * 97 + 5).Prime) (h1 : ¬ (12 * 97 + 7).Prime) (_ : ¬ (12 * 97 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 97 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 97 + 1 - a) + 5).Prime :=
  absurd (by norm_num) h1
private theorem exists_98 (_ : (6 * 98 + 5).Prime) (_ : ¬ (12 * 98 + 7).Prime) (h2 : ¬ (12 * 98 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 98 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 98 + 1 - a) + 5).Prime :=
  absurd (by norm_num) h2
private theorem exists_99 (_ : (6 * 99 + 5).Prime) (_ : ¬ (12 * 99 + 7).Prime) (h2 : ¬ (12 * 99 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 99 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 99 + 1 - a) + 5).Prime :=
  absurd (by norm_num) h2
private theorem exists_100 (hp : (6 * 100 + 5).Prime) (_ : ¬ (12 * 100 + 7).Prime) (_ : ¬ (12 * 100 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 100 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 100 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_101 (hp : (6 * 101 + 5).Prime) (_ : ¬ (12 * 101 + 7).Prime) (_ : ¬ (12 * 101 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 101 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 101 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_102 (_ : (6 * 102 + 5).Prime) (h1 : ¬ (12 * 102 + 7).Prime) (_ : ¬ (12 * 102 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 102 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 102 + 1 - a) + 5).Prime :=
  absurd (by norm_num) h1
private theorem exists_103 (hp : (6 * 103 + 5).Prime) (_ : ¬ (12 * 103 + 7).Prime) (_ : ¬ (12 * 103 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 103 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 103 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_104 (hp : (6 * 104 + 5).Prime) (_ : ¬ (12 * 104 + 7).Prime) (_ : ¬ (12 * 104 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 104 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 104 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_105 (hp : (6 * 105 + 5).Prime) (_ : ¬ (12 * 105 + 7).Prime) (_ : ¬ (12 * 105 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 105 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 105 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_106 (_ : (6 * 106 + 5).Prime) (h1 : ¬ (12 * 106 + 7).Prime) (_ : ¬ (12 * 106 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 106 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 106 + 1 - a) + 5).Prime :=
  absurd (by norm_num) h1
private theorem exists_107 (_ : (6 * 107 + 5).Prime) (h1 : ¬ (12 * 107 + 7).Prime) (_ : ¬ (12 * 107 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 107 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 107 + 1 - a) + 5).Prime :=
  absurd (by norm_num) h1
private theorem exists_108 (_ : (6 * 108 + 5).Prime) (h1 : ¬ (12 * 108 + 7).Prime) (_ : ¬ (12 * 108 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 108 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 108 + 1 - a) + 5).Prime :=
  absurd (by norm_num) h1
private theorem exists_109 (_ : (6 * 109 + 5).Prime) (_ : ¬ (12 * 109 + 7).Prime) (_ : ¬ (12 * 109 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 109 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 109 + 1 - a) + 5).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_110 (hp : (6 * 110 + 5).Prime) (_ : ¬ (12 * 110 + 7).Prime) (_ : ¬ (12 * 110 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 110 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 110 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_111 (hp : (6 * 111 + 5).Prime) (_ : ¬ (12 * 111 + 7).Prime) (_ : ¬ (12 * 111 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 111 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 111 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_112 (_ : (6 * 112 + 5).Prime) (_ : ¬ (12 * 112 + 7).Prime) (_ : ¬ (12 * 112 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 112 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 112 + 1 - a) + 5).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_113 (_ : (6 * 113 + 5).Prime) (_ : ¬ (12 * 113 + 7).Prime) (h2 : ¬ (12 * 113 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 113 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 113 + 1 - a) + 5).Prime :=
  absurd (by norm_num) h2
private theorem exists_114 (hp : (6 * 114 + 5).Prime) (_ : ¬ (12 * 114 + 7).Prime) (_ : ¬ (12 * 114 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 114 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 114 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_115 (hp : (6 * 115 + 5).Prime) (_ : ¬ (12 * 115 + 7).Prime) (_ : ¬ (12 * 115 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 115 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 115 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_116 (_ : (6 * 116 + 5).Prime) (h1 : ¬ (12 * 116 + 7).Prime) (_ : ¬ (12 * 116 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 116 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 116 + 1 - a) + 5).Prime :=
  absurd (by norm_num) h1
private theorem exists_117 (hp : (6 * 117 + 5).Prime) (_ : ¬ (12 * 117 + 7).Prime) (_ : ¬ (12 * 117 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 117 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 117 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_118 (hp : (6 * 118 + 5).Prime) (_ : ¬ (12 * 118 + 7).Prime) (_ : ¬ (12 * 118 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 118 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 118 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_119 (_ : (6 * 119 + 5).Prime) (_ : ¬ (12 * 119 + 7).Prime) (h2 : ¬ (12 * 119 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 119 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 119 + 1 - a) + 5).Prime :=
  absurd (by norm_num) h2
private theorem exists_120 (hp : (6 * 120 + 5).Prime) (_ : ¬ (12 * 120 + 7).Prime) (_ : ¬ (12 * 120 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 120 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 120 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_121 (hp : (6 * 121 + 5).Prime) (_ : ¬ (12 * 121 + 7).Prime) (_ : ¬ (12 * 121 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 121 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 121 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_122 (hp : (6 * 122 + 5).Prime) (_ : ¬ (12 * 122 + 7).Prime) (_ : ¬ (12 * 122 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 122 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 122 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_123 (_ : (6 * 123 + 5).Prime) (h1 : ¬ (12 * 123 + 7).Prime) (_ : ¬ (12 * 123 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 123 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 123 + 1 - a) + 5).Prime :=
  absurd (by norm_num) h1
private theorem exists_124 (hp : (6 * 124 + 5).Prime) (_ : ¬ (12 * 124 + 7).Prime) (_ : ¬ (12 * 124 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 124 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 124 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_125 (hp : (6 * 125 + 5).Prime) (_ : ¬ (12 * 125 + 7).Prime) (_ : ¬ (12 * 125 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 125 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 125 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_126 (_ : (6 * 126 + 5).Prime) (_ : ¬ (12 * 126 + 7).Prime) (_ : ¬ (12 * 126 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 126 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 126 + 1 - a) + 5).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_127 (hp : (6 * 127 + 5).Prime) (_ : ¬ (12 * 127 + 7).Prime) (_ : ¬ (12 * 127 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 127 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 127 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_128 (_ : (6 * 128 + 5).Prime) (h1 : ¬ (12 * 128 + 7).Prime) (_ : ¬ (12 * 128 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 128 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 128 + 1 - a) + 5).Prime :=
  absurd (by norm_num) h1
private theorem exists_129 (hp : (6 * 129 + 5).Prime) (_ : ¬ (12 * 129 + 7).Prime) (_ : ¬ (12 * 129 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 129 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 129 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_130 (hp : (6 * 130 + 5).Prime) (_ : ¬ (12 * 130 + 7).Prime) (_ : ¬ (12 * 130 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 130 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 130 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_131 (hp : (6 * 131 + 5).Prime) (_ : ¬ (12 * 131 + 7).Prime) (_ : ¬ (12 * 131 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 131 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 131 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_132 (_ : (6 * 132 + 5).Prime) (_ : ¬ (12 * 132 + 7).Prime) (_ : ¬ (12 * 132 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 132 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 132 + 1 - a) + 5).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_133 (hp : (6 * 133 + 5).Prime) (_ : ¬ (12 * 133 + 7).Prime) (_ : ¬ (12 * 133 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 133 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 133 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_134 (_ : (6 * 134 + 5).Prime) (_ : ¬ (12 * 134 + 7).Prime) (h2 : ¬ (12 * 134 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 134 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 134 + 1 - a) + 5).Prime :=
  absurd (by norm_num) h2
private theorem exists_135 (hp : (6 * 135 + 5).Prime) (_ : ¬ (12 * 135 + 7).Prime) (_ : ¬ (12 * 135 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 135 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 135 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_136 (_ : (6 * 136 + 5).Prime) (_ : ¬ (12 * 136 + 7).Prime) (h2 : ¬ (12 * 136 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 136 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 136 + 1 - a) + 5).Prime :=
  absurd (by norm_num) h2
private theorem exists_137 (_ : (6 * 137 + 5).Prime) (_ : ¬ (12 * 137 + 7).Prime) (_ : ¬ (12 * 137 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 137 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 137 + 1 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_138 (hp : (6 * 138 + 5).Prime) (_ : ¬ (12 * 138 + 7).Prime) (_ : ¬ (12 * 138 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 138 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 138 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_139 (_ : (6 * 139 + 5).Prime) (_ : ¬ (12 * 139 + 7).Prime) (_ : ¬ (12 * 139 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 139 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 139 + 1 - a) + 5).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_140 (hp : (6 * 140 + 5).Prime) (_ : ¬ (12 * 140 + 7).Prime) (_ : ¬ (12 * 140 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 140 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 140 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_141 (hp : (6 * 141 + 5).Prime) (_ : ¬ (12 * 141 + 7).Prime) (_ : ¬ (12 * 141 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 141 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 141 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_142 (_ : (6 * 142 + 5).Prime) (_ : ¬ (12 * 142 + 7).Prime) (h2 : ¬ (12 * 142 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 142 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 142 + 1 - a) + 5).Prime :=
  absurd (by norm_num) h2
private theorem exists_143 (_ : (6 * 143 + 5).Prime) (h1 : ¬ (12 * 143 + 7).Prime) (_ : ¬ (12 * 143 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 143 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 143 + 1 - a) + 5).Prime :=
  absurd (by norm_num) h1
private theorem exists_144 (hp : (6 * 144 + 5).Prime) (_ : ¬ (12 * 144 + 7).Prime) (_ : ¬ (12 * 144 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 144 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 144 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_145 (hp : (6 * 145 + 5).Prime) (_ : ¬ (12 * 145 + 7).Prime) (_ : ¬ (12 * 145 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 145 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 145 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_146 (_ : (6 * 146 + 5).Prime) (h1 : ¬ (12 * 146 + 7).Prime) (_ : ¬ (12 * 146 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 146 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 146 + 1 - a) + 5).Prime :=
  absurd (by norm_num) h1
private theorem exists_147 (_ : (6 * 147 + 5).Prime) (_ : ¬ (12 * 147 + 7).Prime) (_ : ¬ (12 * 147 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 147 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 147 + 1 - a) + 5).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_148 (hp : (6 * 148 + 5).Prime) (_ : ¬ (12 * 148 + 7).Prime) (_ : ¬ (12 * 148 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 148 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 148 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_149 (hp : (6 * 149 + 5).Prime) (_ : ¬ (12 * 149 + 7).Prime) (_ : ¬ (12 * 149 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 149 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 149 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_150 (hp : (6 * 150 + 5).Prime) (_ : ¬ (12 * 150 + 7).Prime) (_ : ¬ (12 * 150 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 150 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 150 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_151 (_ : (6 * 151 + 5).Prime) (_ : ¬ (12 * 151 + 7).Prime) (_ : ¬ (12 * 151 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 151 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 151 + 1 - a) + 5).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_152 (hp : (6 * 152 + 5).Prime) (_ : ¬ (12 * 152 + 7).Prime) (_ : ¬ (12 * 152 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 152 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 152 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_153 (hp : (6 * 153 + 5).Prime) (_ : ¬ (12 * 153 + 7).Prime) (_ : ¬ (12 * 153 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 153 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 153 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_154 (_ : (6 * 154 + 5).Prime) (_ : ¬ (12 * 154 + 7).Prime) (_ : ¬ (12 * 154 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 154 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 154 + 1 - a) + 5).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_155 (hp : (6 * 155 + 5).Prime) (_ : ¬ (12 * 155 + 7).Prime) (_ : ¬ (12 * 155 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 155 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 155 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_156 (_ : (6 * 156 + 5).Prime) (h1 : ¬ (12 * 156 + 7).Prime) (_ : ¬ (12 * 156 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 156 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 156 + 1 - a) + 5).Prime :=
  absurd (by norm_num) h1
private theorem exists_157 (_ : (6 * 157 + 5).Prime) (_ : ¬ (12 * 157 + 7).Prime) (h2 : ¬ (12 * 157 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 157 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 157 + 1 - a) + 5).Prime :=
  absurd (by norm_num) h2
private theorem exists_158 (_ : (6 * 158 + 5).Prime) (_ : ¬ (12 * 158 + 7).Prime) (h2 : ¬ (12 * 158 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 158 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 158 + 1 - a) + 5).Prime :=
  absurd (by norm_num) h2
private theorem exists_159 (hp : (6 * 159 + 5).Prime) (_ : ¬ (12 * 159 + 7).Prime) (_ : ¬ (12 * 159 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 159 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 159 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_160 (hp : (6 * 160 + 5).Prime) (_ : ¬ (12 * 160 + 7).Prime) (_ : ¬ (12 * 160 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 160 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 160 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_161 (_ : (6 * 161 + 5).Prime) (_ : ¬ (12 * 161 + 7).Prime) (_ : ¬ (12 * 161 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 161 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 161 + 1 - a) + 5).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_162 (_ : (6 * 162 + 5).Prime) (h1 : ¬ (12 * 162 + 7).Prime) (_ : ¬ (12 * 162 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 162 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 162 + 1 - a) + 5).Prime :=
  absurd (by norm_num) h1
private theorem exists_163 (_ : (6 * 163 + 5).Prime) (_ : ¬ (12 * 163 + 7).Prime) (_ : ¬ (12 * 163 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 163 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 163 + 1 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_164 (hp : (6 * 164 + 5).Prime) (_ : ¬ (12 * 164 + 7).Prime) (_ : ¬ (12 * 164 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 164 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 164 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_165 (hp : (6 * 165 + 5).Prime) (_ : ¬ (12 * 165 + 7).Prime) (_ : ¬ (12 * 165 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 165 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 165 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_166 (hp : (6 * 166 + 5).Prime) (_ : ¬ (12 * 166 + 7).Prime) (_ : ¬ (12 * 166 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 166 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 166 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_167 (hp : (6 * 167 + 5).Prime) (_ : ¬ (12 * 167 + 7).Prime) (_ : ¬ (12 * 167 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 167 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 167 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_168 (_ : (6 * 168 + 5).Prime) (_ : ¬ (12 * 168 + 7).Prime) (_ : ¬ (12 * 168 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 168 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 168 + 1 - a) + 5).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_169 (_ : (6 * 169 + 5).Prime) (_ : ¬ (12 * 169 + 7).Prime) (_ : ¬ (12 * 169 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 169 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 169 + 1 - a) + 5).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_170 (hp : (6 * 170 + 5).Prime) (_ : ¬ (12 * 170 + 7).Prime) (_ : ¬ (12 * 170 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 170 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 170 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_171 (_ : (6 * 171 + 5).Prime) (_ : ¬ (12 * 171 + 7).Prime) (_ : ¬ (12 * 171 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 171 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 171 + 1 - a) + 5).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_172 (hp : (6 * 172 + 5).Prime) (_ : ¬ (12 * 172 + 7).Prime) (_ : ¬ (12 * 172 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 172 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 172 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_173 (hp : (6 * 173 + 5).Prime) (_ : ¬ (12 * 173 + 7).Prime) (_ : ¬ (12 * 173 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 173 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 173 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_174 (_ : (6 * 174 + 5).Prime) (_ : ¬ (12 * 174 + 7).Prime) (_ : ¬ (12 * 174 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 174 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 174 + 1 - a) + 5).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_175 (hp : (6 * 175 + 5).Prime) (_ : ¬ (12 * 175 + 7).Prime) (_ : ¬ (12 * 175 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 175 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 175 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_176 (_ : (6 * 176 + 5).Prime) (_ : ¬ (12 * 176 + 7).Prime) (_ : ¬ (12 * 176 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 176 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 176 + 1 - a) + 5).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_177 (hp : (6 * 177 + 5).Prime) (_ : ¬ (12 * 177 + 7).Prime) (_ : ¬ (12 * 177 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 177 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 177 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_178 (hp : (6 * 178 + 5).Prime) (_ : ¬ (12 * 178 + 7).Prime) (_ : ¬ (12 * 178 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 178 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 178 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_179 (hp : (6 * 179 + 5).Prime) (_ : ¬ (12 * 179 + 7).Prime) (_ : ¬ (12 * 179 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 179 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 179 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_180 (hp : (6 * 180 + 5).Prime) (_ : ¬ (12 * 180 + 7).Prime) (_ : ¬ (12 * 180 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 180 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 180 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_181 (_ : (6 * 181 + 5).Prime) (h1 : ¬ (12 * 181 + 7).Prime) (_ : ¬ (12 * 181 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 181 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 181 + 1 - a) + 5).Prime :=
  absurd (by norm_num) h1
private theorem exists_182 (_ : (6 * 182 + 5).Prime) (_ : ¬ (12 * 182 + 7).Prime) (_ : ¬ (12 * 182 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 182 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 182 + 1 - a) + 5).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_183 (_ : (6 * 183 + 5).Prime) (h1 : ¬ (12 * 183 + 7).Prime) (_ : ¬ (12 * 183 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 183 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 183 + 1 - a) + 5).Prime :=
  absurd (by norm_num) h1
private theorem exists_184 (_ : (6 * 184 + 5).Prime) (_ : ¬ (12 * 184 + 7).Prime) (h2 : ¬ (12 * 184 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 184 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 184 + 1 - a) + 5).Prime :=
  absurd (by norm_num) h2
private theorem exists_185 (hp : (6 * 185 + 5).Prime) (_ : ¬ (12 * 185 + 7).Prime) (_ : ¬ (12 * 185 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 185 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 185 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_186 (hp : (6 * 186 + 5).Prime) (_ : ¬ (12 * 186 + 7).Prime) (_ : ¬ (12 * 186 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 186 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 186 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_187 (hp : (6 * 187 + 5).Prime) (_ : ¬ (12 * 187 + 7).Prime) (_ : ¬ (12 * 187 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 187 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 187 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_188 (hp : (6 * 188 + 5).Prime) (_ : ¬ (12 * 188 + 7).Prime) (_ : ¬ (12 * 188 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 188 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 188 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_189 (hp : (6 * 189 + 5).Prime) (_ : ¬ (12 * 189 + 7).Prime) (_ : ¬ (12 * 189 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 189 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 189 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_190 (hp : (6 * 190 + 5).Prime) (_ : ¬ (12 * 190 + 7).Prime) (_ : ¬ (12 * 190 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 190 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 190 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_191 (_ : (6 * 191 + 5).Prime) (_ : ¬ (12 * 191 + 7).Prime) (h2 : ¬ (12 * 191 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 191 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 191 + 1 - a) + 5).Prime :=
  absurd (by norm_num) h2
private theorem exists_192 (hp : (6 * 192 + 5).Prime) (_ : ¬ (12 * 192 + 7).Prime) (_ : ¬ (12 * 192 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 192 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 192 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_193 (_ : (6 * 193 + 5).Prime) (_ : ¬ (12 * 193 + 7).Prime) (_ : ¬ (12 * 193 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 193 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 193 + 1 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_194 (hp : (6 * 194 + 5).Prime) (_ : ¬ (12 * 194 + 7).Prime) (_ : ¬ (12 * 194 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 194 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 194 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_195 (hp : (6 * 195 + 5).Prime) (_ : ¬ (12 * 195 + 7).Prime) (_ : ¬ (12 * 195 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 195 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 195 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_196 (_ : (6 * 196 + 5).Prime) (_ : ¬ (12 * 196 + 7).Prime) (h2 : ¬ (12 * 196 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 196 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 196 + 1 - a) + 5).Prime :=
  absurd (by norm_num) h2
private theorem exists_197 (_ : (6 * 197 + 5).Prime) (h1 : ¬ (12 * 197 + 7).Prime) (_ : ¬ (12 * 197 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 197 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 197 + 1 - a) + 5).Prime :=
  absurd (by norm_num) h1
private theorem exists_198 (_ : (6 * 198 + 5).Prime) (h1 : ¬ (12 * 198 + 7).Prime) (_ : ¬ (12 * 198 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 198 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 198 + 1 - a) + 5).Prime :=
  absurd (by norm_num) h1
private theorem exists_199 (hp : (6 * 199 + 5).Prime) (_ : ¬ (12 * 199 + 7).Prime) (_ : ¬ (12 * 199 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 199 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 199 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_200 (hp : (6 * 200 + 5).Prime) (_ : ¬ (12 * 200 + 7).Prime) (_ : ¬ (12 * 200 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 200 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 200 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_201 (hp : (6 * 201 + 5).Prime) (_ : ¬ (12 * 201 + 7).Prime) (_ : ¬ (12 * 201 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 201 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 201 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_202 (_ : (6 * 202 + 5).Prime) (_ : ¬ (12 * 202 + 7).Prime) (_ : ¬ (12 * 202 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 202 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 202 + 1 - a) + 5).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_203 (_ : (6 * 203 + 5).Prime) (_ : ¬ (12 * 203 + 7).Prime) (h2 : ¬ (12 * 203 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 203 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 203 + 1 - a) + 5).Prime :=
  absurd (by norm_num) h2
private theorem exists_204 (_ : (6 * 204 + 5).Prime) (_ : ¬ (12 * 204 + 7).Prime) (_ : ¬ (12 * 204 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 204 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 204 + 1 - a) + 5).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_205 (hp : (6 * 205 + 5).Prime) (_ : ¬ (12 * 205 + 7).Prime) (_ : ¬ (12 * 205 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 205 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 205 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_206 (hp : (6 * 206 + 5).Prime) (_ : ¬ (12 * 206 + 7).Prime) (_ : ¬ (12 * 206 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 206 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 206 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_207 (hp : (6 * 207 + 5).Prime) (_ : ¬ (12 * 207 + 7).Prime) (_ : ¬ (12 * 207 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 207 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 207 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_208 (hp : (6 * 208 + 5).Prime) (_ : ¬ (12 * 208 + 7).Prime) (_ : ¬ (12 * 208 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 208 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 208 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_209 (_ : (6 * 209 + 5).Prime) (_ : ¬ (12 * 209 + 7).Prime) (_ : ¬ (12 * 209 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 209 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 209 + 1 - a) + 5).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_210 (hp : (6 * 210 + 5).Prime) (_ : ¬ (12 * 210 + 7).Prime) (_ : ¬ (12 * 210 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 210 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 210 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_211 (hp : (6 * 211 + 5).Prime) (_ : ¬ (12 * 211 + 7).Prime) (_ : ¬ (12 * 211 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 211 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 211 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_212 (_ : (6 * 212 + 5).Prime) (h1 : ¬ (12 * 212 + 7).Prime) (_ : ¬ (12 * 212 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 212 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 212 + 1 - a) + 5).Prime :=
  absurd (by norm_num) h1
private theorem exists_213 (_ : (6 * 213 + 5).Prime) (_ : ¬ (12 * 213 + 7).Prime) (_ : ¬ (12 * 213 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 213 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 213 + 1 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_214 (_ : (6 * 214 + 5).Prime) (_ : ¬ (12 * 214 + 7).Prime) (_ : ¬ (12 * 214 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 214 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 214 + 1 - a) + 5).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_215 (hp : (6 * 215 + 5).Prime) (_ : ¬ (12 * 215 + 7).Prime) (_ : ¬ (12 * 215 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 215 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 215 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_216 (_ : (6 * 216 + 5).Prime) (_ : ¬ (12 * 216 + 7).Prime) (_ : ¬ (12 * 216 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 216 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 216 + 1 - a) + 5).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_217 (_ : (6 * 217 + 5).Prime) (_ : ¬ (12 * 217 + 7).Prime) (h2 : ¬ (12 * 217 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 217 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 217 + 1 - a) + 5).Prime :=
  absurd (by norm_num) h2
private theorem exists_218 (hp : (6 * 218 + 5).Prime) (_ : ¬ (12 * 218 + 7).Prime) (_ : ¬ (12 * 218 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 218 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 218 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_219 (_ : (6 * 219 + 5).Prime) (_ : ¬ (12 * 219 + 7).Prime) (h2 : ¬ (12 * 219 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 219 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 219 + 1 - a) + 5).Prime :=
  absurd (by norm_num) h2
private theorem exists_220 (hp : (6 * 220 + 5).Prime) (_ : ¬ (12 * 220 + 7).Prime) (_ : ¬ (12 * 220 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 220 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 220 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_221 (hp : (6 * 221 + 5).Prime) (_ : ¬ (12 * 221 + 7).Prime) (_ : ¬ (12 * 221 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 221 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 221 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_222 (hp : (6 * 222 + 5).Prime) (_ : ¬ (12 * 222 + 7).Prime) (_ : ¬ (12 * 222 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 222 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 222 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_223 (hp : (6 * 223 + 5).Prime) (_ : ¬ (12 * 223 + 7).Prime) (_ : ¬ (12 * 223 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 223 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 223 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_224 (hp : (6 * 224 + 5).Prime) (_ : ¬ (12 * 224 + 7).Prime) (_ : ¬ (12 * 224 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 224 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 224 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_225 (hp : (6 * 225 + 5).Prime) (_ : ¬ (12 * 225 + 7).Prime) (_ : ¬ (12 * 225 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 225 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 225 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_226 (_ : (6 * 226 + 5).Prime) (h1 : ¬ (12 * 226 + 7).Prime) (_ : ¬ (12 * 226 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 226 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 226 + 1 - a) + 5).Prime :=
  absurd (by norm_num) h1
private theorem exists_227 (_ : (6 * 227 + 5).Prime) (h1 : ¬ (12 * 227 + 7).Prime) (_ : ¬ (12 * 227 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 227 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 227 + 1 - a) + 5).Prime :=
  absurd (by norm_num) h1
private theorem exists_228 (_ : (6 * 228 + 5).Prime) (_ : ¬ (12 * 228 + 7).Prime) (h2 : ¬ (12 * 228 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 228 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 228 + 1 - a) + 5).Prime :=
  absurd (by norm_num) h2
private theorem exists_229 (hp : (6 * 229 + 5).Prime) (_ : ¬ (12 * 229 + 7).Prime) (_ : ¬ (12 * 229 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 229 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 229 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_230 (hp : (6 * 230 + 5).Prime) (_ : ¬ (12 * 230 + 7).Prime) (_ : ¬ (12 * 230 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 230 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 230 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_231 (hp : (6 * 231 + 5).Prime) (_ : ¬ (12 * 231 + 7).Prime) (_ : ¬ (12 * 231 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 231 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 231 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_232 (hp : (6 * 232 + 5).Prime) (_ : ¬ (12 * 232 + 7).Prime) (_ : ¬ (12 * 232 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 232 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 232 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_233 (hp : (6 * 233 + 5).Prime) (_ : ¬ (12 * 233 + 7).Prime) (_ : ¬ (12 * 233 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 233 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 233 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_234 (_ : (6 * 234 + 5).Prime) (_ : ¬ (12 * 234 + 7).Prime) (_ : ¬ (12 * 234 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 234 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 234 + 1 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_235 (hp : (6 * 235 + 5).Prime) (_ : ¬ (12 * 235 + 7).Prime) (_ : ¬ (12 * 235 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 235 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 235 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_236 (hp : (6 * 236 + 5).Prime) (_ : ¬ (12 * 236 + 7).Prime) (_ : ¬ (12 * 236 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 236 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 236 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_237 (_ : (6 * 237 + 5).Prime) (h1 : ¬ (12 * 237 + 7).Prime) (_ : ¬ (12 * 237 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 237 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 237 + 1 - a) + 5).Prime :=
  absurd (by norm_num) h1
private theorem exists_238 (_ : (6 * 238 + 5).Prime) (_ : ¬ (12 * 238 + 7).Prime) (h2 : ¬ (12 * 238 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 238 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 238 + 1 - a) + 5).Prime :=
  absurd (by norm_num) h2
private theorem exists_239 (_ : (6 * 239 + 5).Prime) (_ : ¬ (12 * 239 + 7).Prime) (_ : ¬ (12 * 239 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 239 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 239 + 1 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_240 (hp : (6 * 240 + 5).Prime) (_ : ¬ (12 * 240 + 7).Prime) (_ : ¬ (12 * 240 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 240 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 240 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_241 (_ : (6 * 241 + 5).Prime) (_ : ¬ (12 * 241 + 7).Prime) (h2 : ¬ (12 * 241 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 241 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 241 + 1 - a) + 5).Prime :=
  absurd (by norm_num) h2
private theorem exists_242 (hp : (6 * 242 + 5).Prime) (_ : ¬ (12 * 242 + 7).Prime) (_ : ¬ (12 * 242 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 242 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 242 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_243 (hp : (6 * 243 + 5).Prime) (_ : ¬ (12 * 243 + 7).Prime) (_ : ¬ (12 * 243 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 243 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 243 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_244 (hp : (6 * 244 + 5).Prime) (_ : ¬ (12 * 244 + 7).Prime) (_ : ¬ (12 * 244 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 244 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 244 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_245 (hp : (6 * 245 + 5).Prime) (_ : ¬ (12 * 245 + 7).Prime) (_ : ¬ (12 * 245 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 245 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 245 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_246 (_ : (6 * 246 + 5).Prime) (_ : ¬ (12 * 246 + 7).Prime) (h2 : ¬ (12 * 246 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 246 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 246 + 1 - a) + 5).Prime :=
  absurd (by norm_num) h2
private theorem exists_247 (_ : (6 * 247 + 5).Prime) (h1 : ¬ (12 * 247 + 7).Prime) (_ : ¬ (12 * 247 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 247 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 247 + 1 - a) + 5).Prime :=
  absurd (by norm_num) h1
private theorem exists_248 (_ : (6 * 248 + 5).Prime) (_ : ¬ (12 * 248 + 7).Prime) (_ : ¬ (12 * 248 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 248 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 248 + 1 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_249 (_ : (6 * 249 + 5).Prime) (_ : ¬ (12 * 249 + 7).Prime) (_ : ¬ (12 * 249 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 249 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 249 + 1 - a) + 5).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_250 (hp : (6 * 250 + 5).Prime) (_ : ¬ (12 * 250 + 7).Prime) (_ : ¬ (12 * 250 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 250 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 250 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_251 (_ : (6 * 251 + 5).Prime) (h1 : ¬ (12 * 251 + 7).Prime) (_ : ¬ (12 * 251 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 251 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 251 + 1 - a) + 5).Prime :=
  absurd (by norm_num) h1
private theorem exists_252 (hp : (6 * 252 + 5).Prime) (_ : ¬ (12 * 252 + 7).Prime) (_ : ¬ (12 * 252 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 252 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 252 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_253 (_ : (6 * 253 + 5).Prime) (_ : ¬ (12 * 253 + 7).Prime) (h2 : ¬ (12 * 253 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 253 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 253 + 1 - a) + 5).Prime :=
  absurd (by norm_num) h2
private theorem exists_254 (hp : (6 * 254 + 5).Prime) (_ : ¬ (12 * 254 + 7).Prime) (_ : ¬ (12 * 254 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 254 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 254 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_255 (hp : (6 * 255 + 5).Prime) (_ : ¬ (12 * 255 + 7).Prime) (_ : ¬ (12 * 255 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 255 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 255 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_256 (hp : (6 * 256 + 5).Prime) (_ : ¬ (12 * 256 + 7).Prime) (_ : ¬ (12 * 256 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 256 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 256 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_257 (hp : (6 * 257 + 5).Prime) (_ : ¬ (12 * 257 + 7).Prime) (_ : ¬ (12 * 257 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 257 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 257 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_258 (_ : (6 * 258 + 5).Prime) (_ : ¬ (12 * 258 + 7).Prime) (_ : ¬ (12 * 258 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 258 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 258 + 1 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_259 (_ : (6 * 259 + 5).Prime) (_ : ¬ (12 * 259 + 7).Prime) (_ : ¬ (12 * 259 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 259 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 259 + 1 - a) + 5).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_260 (hp : (6 * 260 + 5).Prime) (_ : ¬ (12 * 260 + 7).Prime) (_ : ¬ (12 * 260 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 260 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 260 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_261 (_ : (6 * 261 + 5).Prime) (_ : ¬ (12 * 261 + 7).Prime) (h2 : ¬ (12 * 261 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 261 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 261 + 1 - a) + 5).Prime :=
  absurd (by norm_num) h2
private theorem exists_262 (hp : (6 * 262 + 5).Prime) (_ : ¬ (12 * 262 + 7).Prime) (_ : ¬ (12 * 262 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 262 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 262 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_263 (_ : (6 * 263 + 5).Prime) (h1 : ¬ (12 * 263 + 7).Prime) (_ : ¬ (12 * 263 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 263 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 263 + 1 - a) + 5).Prime :=
  absurd (by norm_num) h1
private theorem exists_264 (hp : (6 * 264 + 5).Prime) (_ : ¬ (12 * 264 + 7).Prime) (_ : ¬ (12 * 264 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 264 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 264 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_265 (hp : (6 * 265 + 5).Prime) (_ : ¬ (12 * 265 + 7).Prime) (_ : ¬ (12 * 265 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 265 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 265 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_266 (_ : (6 * 266 + 5).Prime) (_ : ¬ (12 * 266 + 7).Prime) (_ : ¬ (12 * 266 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 266 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 266 + 1 - a) + 5).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_267 (_ : (6 * 267 + 5).Prime) (_ : ¬ (12 * 267 + 7).Prime) (h2 : ¬ (12 * 267 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 267 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 267 + 1 - a) + 5).Prime :=
  absurd (by norm_num) h2
private theorem exists_268 (_ : (6 * 268 + 5).Prime) (_ : ¬ (12 * 268 + 7).Prime) (h2 : ¬ (12 * 268 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 268 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 268 + 1 - a) + 5).Prime :=
  absurd (by norm_num) h2
private theorem exists_269 (_ : (6 * 269 + 5).Prime) (_ : ¬ (12 * 269 + 7).Prime) (_ : ¬ (12 * 269 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 269 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 269 + 1 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_270 (hp : (6 * 270 + 5).Prime) (_ : ¬ (12 * 270 + 7).Prime) (_ : ¬ (12 * 270 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 270 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 270 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_271 (hp : (6 * 271 + 5).Prime) (_ : ¬ (12 * 271 + 7).Prime) (_ : ¬ (12 * 271 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 271 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 271 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_272 (_ : (6 * 272 + 5).Prime) (h1 : ¬ (12 * 272 + 7).Prime) (_ : ¬ (12 * 272 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 272 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 272 + 1 - a) + 5).Prime :=
  absurd (by norm_num) h1
private theorem exists_273 (hp : (6 * 273 + 5).Prime) (_ : ¬ (12 * 273 + 7).Prime) (_ : ¬ (12 * 273 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 273 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 273 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_274 (hp : (6 * 274 + 5).Prime) (_ : ¬ (12 * 274 + 7).Prime) (_ : ¬ (12 * 274 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 274 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 274 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_275 (hp : (6 * 275 + 5).Prime) (_ : ¬ (12 * 275 + 7).Prime) (_ : ¬ (12 * 275 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 275 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 275 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_276 (hp : (6 * 276 + 5).Prime) (_ : ¬ (12 * 276 + 7).Prime) (_ : ¬ (12 * 276 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 276 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 276 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_277 (_ : (6 * 277 + 5).Prime) (h1 : ¬ (12 * 277 + 7).Prime) (_ : ¬ (12 * 277 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 277 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 277 + 1 - a) + 5).Prime :=
  absurd (by norm_num) h1
private theorem exists_278 (hp : (6 * 278 + 5).Prime) (_ : ¬ (12 * 278 + 7).Prime) (_ : ¬ (12 * 278 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 278 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 278 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_279 (hp : (6 * 279 + 5).Prime) (_ : ¬ (12 * 279 + 7).Prime) (_ : ¬ (12 * 279 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 279 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 279 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_280 (hp : (6 * 280 + 5).Prime) (_ : ¬ (12 * 280 + 7).Prime) (_ : ¬ (12 * 280 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 280 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 280 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_281 (hp : (6 * 281 + 5).Prime) (_ : ¬ (12 * 281 + 7).Prime) (_ : ¬ (12 * 281 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 281 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 281 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_282 (_ : (6 * 282 + 5).Prime) (h1 : ¬ (12 * 282 + 7).Prime) (_ : ¬ (12 * 282 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 282 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 282 + 1 - a) + 5).Prime :=
  absurd (by norm_num) h1
private theorem exists_283 (hp : (6 * 283 + 5).Prime) (_ : ¬ (12 * 283 + 7).Prime) (_ : ¬ (12 * 283 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 283 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 283 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_284 (_ : (6 * 284 + 5).Prime) (_ : ¬ (12 * 284 + 7).Prime) (h2 : ¬ (12 * 284 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 284 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 284 + 1 - a) + 5).Prime :=
  absurd (by norm_num) h2
private theorem exists_285 (hp : (6 * 285 + 5).Prime) (_ : ¬ (12 * 285 + 7).Prime) (_ : ¬ (12 * 285 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 285 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 285 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_286 (_ : (6 * 286 + 5).Prime) (_ : ¬ (12 * 286 + 7).Prime) (_ : ¬ (12 * 286 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 286 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 286 + 1 - a) + 5).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_287 (hp : (6 * 287 + 5).Prime) (_ : ¬ (12 * 287 + 7).Prime) (_ : ¬ (12 * 287 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 287 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 287 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_288 (_ : (6 * 288 + 5).Prime) (h1 : ¬ (12 * 288 + 7).Prime) (_ : ¬ (12 * 288 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 288 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 288 + 1 - a) + 5).Prime :=
  absurd (by norm_num) h1
private theorem exists_289 (hp : (6 * 289 + 5).Prime) (_ : ¬ (12 * 289 + 7).Prime) (_ : ¬ (12 * 289 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 289 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 289 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_290 (hp : (6 * 290 + 5).Prime) (_ : ¬ (12 * 290 + 7).Prime) (_ : ¬ (12 * 290 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 290 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 290 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_291 (hp : (6 * 291 + 5).Prime) (_ : ¬ (12 * 291 + 7).Prime) (_ : ¬ (12 * 291 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 291 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 291 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_292 (hp : (6 * 292 + 5).Prime) (_ : ¬ (12 * 292 + 7).Prime) (_ : ¬ (12 * 292 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 292 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 292 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_293 (hp : (6 * 293 + 5).Prime) (_ : ¬ (12 * 293 + 7).Prime) (_ : ¬ (12 * 293 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 293 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 293 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_294 (hp : (6 * 294 + 5).Prime) (_ : ¬ (12 * 294 + 7).Prime) (_ : ¬ (12 * 294 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 294 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 294 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_295 (hp : (6 * 295 + 5).Prime) (_ : ¬ (12 * 295 + 7).Prime) (_ : ¬ (12 * 295 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 295 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 295 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_296 (hp : (6 * 296 + 5).Prime) (_ : ¬ (12 * 296 + 7).Prime) (_ : ¬ (12 * 296 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 296 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 296 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_297 (_ : (6 * 297 + 5).Prime) (h1 : ¬ (12 * 297 + 7).Prime) (_ : ¬ (12 * 297 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 297 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 297 + 1 - a) + 5).Prime :=
  absurd (by norm_num) h1
private theorem exists_298 (hp : (6 * 298 + 5).Prime) (_ : ¬ (12 * 298 + 7).Prime) (_ : ¬ (12 * 298 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 298 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 298 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_299 (hp : (6 * 299 + 5).Prime) (_ : ¬ (12 * 299 + 7).Prime) (_ : ¬ (12 * 299 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 299 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 299 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_300 (hp : (6 * 300 + 5).Prime) (_ : ¬ (12 * 300 + 7).Prime) (_ : ¬ (12 * 300 + 5).Prime) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * 300 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 300 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_block_8_27 (k : ℕ) (hlo : 8 ≤ k) (hhi : k ≤ 27) (hp : (6 * k + 5).Prime) (h1 : ¬ (12 * k + 7).Prime) (h2 : ¬ (12 * k + 5).Prime) :
    ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * k ∧ (6 * a + 1).Prime ∧ (6 * (2 * k + 1 - a) + 5).Prime := by
  interval_cases k
  · exact exists_8 hp h1 h2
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
private theorem exists_block_28_47 (k : ℕ) (hlo : 28 ≤ k) (hhi : k ≤ 47) (hp : (6 * k + 5).Prime) (h1 : ¬ (12 * k + 7).Prime) (h2 : ¬ (12 * k + 5).Prime) :
    ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * k ∧ (6 * a + 1).Prime ∧ (6 * (2 * k + 1 - a) + 5).Prime := by
  interval_cases k
  · exact exists_28 hp h1 h2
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
private theorem exists_block_48_67 (k : ℕ) (hlo : 48 ≤ k) (hhi : k ≤ 67) (hp : (6 * k + 5).Prime) (h1 : ¬ (12 * k + 7).Prime) (h2 : ¬ (12 * k + 5).Prime) :
    ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * k ∧ (6 * a + 1).Prime ∧ (6 * (2 * k + 1 - a) + 5).Prime := by
  interval_cases k
  · exact exists_48 hp h1 h2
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
private theorem exists_block_68_87 (k : ℕ) (hlo : 68 ≤ k) (hhi : k ≤ 87) (hp : (6 * k + 5).Prime) (h1 : ¬ (12 * k + 7).Prime) (h2 : ¬ (12 * k + 5).Prime) :
    ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * k ∧ (6 * a + 1).Prime ∧ (6 * (2 * k + 1 - a) + 5).Prime := by
  interval_cases k
  · exact exists_68 hp h1 h2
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
private theorem exists_block_88_107 (k : ℕ) (hlo : 88 ≤ k) (hhi : k ≤ 107) (hp : (6 * k + 5).Prime) (h1 : ¬ (12 * k + 7).Prime) (h2 : ¬ (12 * k + 5).Prime) :
    ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * k ∧ (6 * a + 1).Prime ∧ (6 * (2 * k + 1 - a) + 5).Prime := by
  interval_cases k
  · exact exists_88 hp h1 h2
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
private theorem exists_block_108_127 (k : ℕ) (hlo : 108 ≤ k) (hhi : k ≤ 127) (hp : (6 * k + 5).Prime) (h1 : ¬ (12 * k + 7).Prime) (h2 : ¬ (12 * k + 5).Prime) :
    ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * k ∧ (6 * a + 1).Prime ∧ (6 * (2 * k + 1 - a) + 5).Prime := by
  interval_cases k
  · exact exists_108 hp h1 h2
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
private theorem exists_block_128_147 (k : ℕ) (hlo : 128 ≤ k) (hhi : k ≤ 147) (hp : (6 * k + 5).Prime) (h1 : ¬ (12 * k + 7).Prime) (h2 : ¬ (12 * k + 5).Prime) :
    ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * k ∧ (6 * a + 1).Prime ∧ (6 * (2 * k + 1 - a) + 5).Prime := by
  interval_cases k
  · exact exists_128 hp h1 h2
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
private theorem exists_block_148_167 (k : ℕ) (hlo : 148 ≤ k) (hhi : k ≤ 167) (hp : (6 * k + 5).Prime) (h1 : ¬ (12 * k + 7).Prime) (h2 : ¬ (12 * k + 5).Prime) :
    ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * k ∧ (6 * a + 1).Prime ∧ (6 * (2 * k + 1 - a) + 5).Prime := by
  interval_cases k
  · exact exists_148 hp h1 h2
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
private theorem exists_block_168_187 (k : ℕ) (hlo : 168 ≤ k) (hhi : k ≤ 187) (hp : (6 * k + 5).Prime) (h1 : ¬ (12 * k + 7).Prime) (h2 : ¬ (12 * k + 5).Prime) :
    ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * k ∧ (6 * a + 1).Prime ∧ (6 * (2 * k + 1 - a) + 5).Prime := by
  interval_cases k
  · exact exists_168 hp h1 h2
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
private theorem exists_block_188_207 (k : ℕ) (hlo : 188 ≤ k) (hhi : k ≤ 207) (hp : (6 * k + 5).Prime) (h1 : ¬ (12 * k + 7).Prime) (h2 : ¬ (12 * k + 5).Prime) :
    ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * k ∧ (6 * a + 1).Prime ∧ (6 * (2 * k + 1 - a) + 5).Prime := by
  interval_cases k
  · exact exists_188 hp h1 h2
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
private theorem exists_block_208_227 (k : ℕ) (hlo : 208 ≤ k) (hhi : k ≤ 227) (hp : (6 * k + 5).Prime) (h1 : ¬ (12 * k + 7).Prime) (h2 : ¬ (12 * k + 5).Prime) :
    ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * k ∧ (6 * a + 1).Prime ∧ (6 * (2 * k + 1 - a) + 5).Prime := by
  interval_cases k
  · exact exists_208 hp h1 h2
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
private theorem exists_block_228_247 (k : ℕ) (hlo : 228 ≤ k) (hhi : k ≤ 247) (hp : (6 * k + 5).Prime) (h1 : ¬ (12 * k + 7).Prime) (h2 : ¬ (12 * k + 5).Prime) :
    ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * k ∧ (6 * a + 1).Prime ∧ (6 * (2 * k + 1 - a) + 5).Prime := by
  interval_cases k
  · exact exists_228 hp h1 h2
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
private theorem exists_block_248_267 (k : ℕ) (hlo : 248 ≤ k) (hhi : k ≤ 267) (hp : (6 * k + 5).Prime) (h1 : ¬ (12 * k + 7).Prime) (h2 : ¬ (12 * k + 5).Prime) :
    ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * k ∧ (6 * a + 1).Prime ∧ (6 * (2 * k + 1 - a) + 5).Prime := by
  interval_cases k
  · exact exists_248 hp h1 h2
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
private theorem exists_block_268_287 (k : ℕ) (hlo : 268 ≤ k) (hhi : k ≤ 287) (hp : (6 * k + 5).Prime) (h1 : ¬ (12 * k + 7).Prime) (h2 : ¬ (12 * k + 5).Prime) :
    ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * k ∧ (6 * a + 1).Prime ∧ (6 * (2 * k + 1 - a) + 5).Prime := by
  interval_cases k
  · exact exists_268 hp h1 h2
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
private theorem exists_block_288_300 (k : ℕ) (hlo : 288 ≤ k) (hhi : k ≤ 300) (hp : (6 * k + 5).Prime) (h1 : ¬ (12 * k + 7).Prime) (h2 : ¬ (12 * k + 5).Prime) :
    ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * k ∧ (6 * a + 1).Prime ∧ (6 * (2 * k + 1 - a) + 5).Prime := by
  interval_cases k
  · exact exists_288 hp h1 h2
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

private theorem exists_of_range (k : ℕ) (hn : 7 < k) (hN : k ≤ 300) (hp : (6 * k + 5).Prime) (h1 : ¬ (12 * k + 7).Prime) (h2 : ¬ (12 * k + 5).Prime) :
    ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * k ∧ (6 * a + 1).Prime ∧ (6 * (2 * k + 1 - a) + 5).Prime := by
  rcases Nat.lt_or_ge k 28 with h28 | h28
  · exact exists_block_8_27 k (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h28) hp h1 h2
  rcases Nat.lt_or_ge k 48 with h48 | h48
  · exact exists_block_28_47 k h28 (Nat.lt_succ_iff.mp h48) hp h1 h2
  rcases Nat.lt_or_ge k 68 with h68 | h68
  · exact exists_block_48_67 k h48 (Nat.lt_succ_iff.mp h68) hp h1 h2
  rcases Nat.lt_or_ge k 88 with h88 | h88
  · exact exists_block_68_87 k h68 (Nat.lt_succ_iff.mp h88) hp h1 h2
  rcases Nat.lt_or_ge k 108 with h108 | h108
  · exact exists_block_88_107 k h88 (Nat.lt_succ_iff.mp h108) hp h1 h2
  rcases Nat.lt_or_ge k 128 with h128 | h128
  · exact exists_block_108_127 k h108 (Nat.lt_succ_iff.mp h128) hp h1 h2
  rcases Nat.lt_or_ge k 148 with h148 | h148
  · exact exists_block_128_147 k h128 (Nat.lt_succ_iff.mp h148) hp h1 h2
  rcases Nat.lt_or_ge k 168 with h168 | h168
  · exact exists_block_148_167 k h148 (Nat.lt_succ_iff.mp h168) hp h1 h2
  rcases Nat.lt_or_ge k 188 with h188 | h188
  · exact exists_block_168_187 k h168 (Nat.lt_succ_iff.mp h188) hp h1 h2
  rcases Nat.lt_or_ge k 208 with h208 | h208
  · exact exists_block_188_207 k h188 (Nat.lt_succ_iff.mp h208) hp h1 h2
  rcases Nat.lt_or_ge k 228 with h228 | h228
  · exact exists_block_208_227 k h208 (Nat.lt_succ_iff.mp h228) hp h1 h2
  rcases Nat.lt_or_ge k 248 with h248 | h248
  · exact exists_block_228_247 k h228 (Nat.lt_succ_iff.mp h248) hp h1 h2
  rcases Nat.lt_or_ge k 268 with h268 | h268
  · exact exists_block_248_267 k h248 (Nat.lt_succ_iff.mp h268) hp h1 h2
  rcases Nat.lt_or_ge k 288 with h288 | h288
  · exact exists_block_268_287 k h268 (Nat.lt_succ_iff.mp h288) hp h1 h2
  exact exists_block_288_300 k h288 hN hp h1 h2

def H1 : Prop :=
  ∀ k : ℕ, 7 < k → k ≤ 300 → (6 * k + 5).Prime → ¬ (12 * k + 7).Prime → ¬ (12 * k + 5).Prime → ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * k ∧ (6 * a + 1).Prime ∧ (6 * (2 * k + 1 - a) + 5).Prime

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → (6 * k + 5).Prime → ¬ (12 * k + 7).Prime → ¬ (12 * k + 5).Prime → ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * k ∧ (6 * a + 1).Prime ∧ (6 * (2 * k + 1 - a) + 5).Prime

theorem H1_holds : H1 := by
  intro k hk hN hp h1 h2
  exact exists_of_range k hk hN hp h1 h2

theorem main : H1 → H2 → OMA.R_oeis_a387947_R1_H2_R1_H1_R2.H2 := by
  intro h1 h2 k hk hp hn1 hn2
  rcases Nat.lt_or_ge 300 k with h | h
  · exact h2 k h hp hn1 hn2
  · exact h1 k (by omega) h hp hn1 hn2

end OMA.R_oeis_a387947_R1_H2_R1_H1_R2_H2_R1
