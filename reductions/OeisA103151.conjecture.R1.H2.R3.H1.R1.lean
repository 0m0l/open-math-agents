import OMAReductions.R_OeisA103151_conjecture_R1_H2_R3
import Mathlib

/-
  Every k with 1 ≤ k ≤ 200 and 6*k-1, 3*k+1 composite has 2*u + v + 1 = k with 6*u+5 and 6*v+1 prime.
  The leftover is every k > 200.
-/

namespace OMA.R_OeisA103151_conjecture_R1_H2_R3_H1_R1

private theorem exists_1 (h1 : ¬ Nat.Prime (6 * 1 - 1)) (_ : ¬ Nat.Prime (3 * 1 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 1 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h1
private theorem exists_2 (h1 : ¬ Nat.Prime (6 * 2 - 1)) (_ : ¬ Nat.Prime (3 * 2 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 2 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h1
private theorem exists_3 (h1 : ¬ Nat.Prime (6 * 3 - 1)) (_ : ¬ Nat.Prime (3 * 3 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 3 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h1
private theorem exists_4 (h1 : ¬ Nat.Prime (6 * 4 - 1)) (_ : ¬ Nat.Prime (3 * 4 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 4 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h1
private theorem exists_5 (h1 : ¬ Nat.Prime (6 * 5 - 1)) (_ : ¬ Nat.Prime (3 * 5 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 5 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h1
private theorem exists_6 (_ : ¬ Nat.Prime (6 * 6 - 1)) (h2 : ¬ Nat.Prime (3 * 6 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 6 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h2
private theorem exists_7 (h1 : ¬ Nat.Prime (6 * 7 - 1)) (_ : ¬ Nat.Prime (3 * 7 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 7 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h1
private theorem exists_8 (h1 : ¬ Nat.Prime (6 * 8 - 1)) (_ : ¬ Nat.Prime (3 * 8 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 8 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h1
private theorem exists_9 (h1 : ¬ Nat.Prime (6 * 9 - 1)) (_ : ¬ Nat.Prime (3 * 9 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 9 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h1
private theorem exists_10 (h1 : ¬ Nat.Prime (6 * 10 - 1)) (_ : ¬ Nat.Prime (3 * 10 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 10 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h1
private theorem exists_11 (_ : ¬ Nat.Prime (6 * 11 - 1)) (_ : ¬ Nat.Prime (3 * 11 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 11 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  ⟨0, 10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_12 (h1 : ¬ Nat.Prime (6 * 12 - 1)) (_ : ¬ Nat.Prime (3 * 12 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 12 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h1
private theorem exists_13 (_ : ¬ Nat.Prime (6 * 13 - 1)) (_ : ¬ Nat.Prime (3 * 13 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 13 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  ⟨0, 12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_14 (h1 : ¬ Nat.Prime (6 * 14 - 1)) (_ : ¬ Nat.Prime (3 * 14 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 14 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h1
private theorem exists_15 (h1 : ¬ Nat.Prime (6 * 15 - 1)) (_ : ¬ Nat.Prime (3 * 15 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 15 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h1
private theorem exists_16 (_ : ¬ Nat.Prime (6 * 16 - 1)) (_ : ¬ Nat.Prime (3 * 16 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 16 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  ⟨1, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17 (h1 : ¬ Nat.Prime (6 * 17 - 1)) (_ : ¬ Nat.Prime (3 * 17 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 17 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h1
private theorem exists_18 (h1 : ¬ Nat.Prime (6 * 18 - 1)) (_ : ¬ Nat.Prime (3 * 18 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 18 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h1
private theorem exists_19 (h1 : ¬ Nat.Prime (6 * 19 - 1)) (_ : ¬ Nat.Prime (3 * 19 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 19 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h1
private theorem exists_20 (_ : ¬ Nat.Prime (6 * 20 - 1)) (h2 : ¬ Nat.Prime (3 * 20 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 20 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h2
private theorem exists_21 (_ : ¬ Nat.Prime (6 * 21 - 1)) (_ : ¬ Nat.Prime (3 * 21 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 21 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  ⟨1, 18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_22 (h1 : ¬ Nat.Prime (6 * 22 - 1)) (_ : ¬ Nat.Prime (3 * 22 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 22 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h1
private theorem exists_23 (h1 : ¬ Nat.Prime (6 * 23 - 1)) (_ : ¬ Nat.Prime (3 * 23 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 23 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h1
private theorem exists_24 (_ : ¬ Nat.Prime (6 * 24 - 1)) (h2 : ¬ Nat.Prime (3 * 24 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 24 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h2
private theorem exists_25 (h1 : ¬ Nat.Prime (6 * 25 - 1)) (_ : ¬ Nat.Prime (3 * 25 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 25 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h1
private theorem exists_26 (_ : ¬ Nat.Prime (6 * 26 - 1)) (h2 : ¬ Nat.Prime (3 * 26 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 26 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h2
private theorem exists_27 (_ : ¬ Nat.Prime (6 * 27 - 1)) (_ : ¬ Nat.Prime (3 * 27 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 27 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  ⟨0, 26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_28 (h1 : ¬ Nat.Prime (6 * 28 - 1)) (_ : ¬ Nat.Prime (3 * 28 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 28 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h1
private theorem exists_29 (h1 : ¬ Nat.Prime (6 * 29 - 1)) (_ : ¬ Nat.Prime (3 * 29 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 29 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h1
private theorem exists_30 (h1 : ¬ Nat.Prime (6 * 30 - 1)) (_ : ¬ Nat.Prime (3 * 30 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 30 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h1
private theorem exists_31 (_ : ¬ Nat.Prime (6 * 31 - 1)) (_ : ¬ Nat.Prime (3 * 31 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 31 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  ⟨0, 30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_32 (h1 : ¬ Nat.Prime (6 * 32 - 1)) (_ : ¬ Nat.Prime (3 * 32 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 32 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h1
private theorem exists_33 (h1 : ¬ Nat.Prime (6 * 33 - 1)) (_ : ¬ Nat.Prime (3 * 33 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 33 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h1
private theorem exists_34 (_ : ¬ Nat.Prime (6 * 34 - 1)) (h2 : ¬ Nat.Prime (3 * 34 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 34 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h2
private theorem exists_35 (_ : ¬ Nat.Prime (6 * 35 - 1)) (_ : ¬ Nat.Prime (3 * 35 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 35 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  ⟨1, 32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_36 (_ : ¬ Nat.Prime (6 * 36 - 1)) (h2 : ¬ Nat.Prime (3 * 36 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 36 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h2
private theorem exists_37 (_ : ¬ Nat.Prime (6 * 37 - 1)) (_ : ¬ Nat.Prime (3 * 37 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 37 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  ⟨2, 32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_38 (h1 : ¬ Nat.Prime (6 * 38 - 1)) (_ : ¬ Nat.Prime (3 * 38 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 38 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h1
private theorem exists_39 (h1 : ¬ Nat.Prime (6 * 39 - 1)) (_ : ¬ Nat.Prime (3 * 39 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 39 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h1
private theorem exists_40 (h1 : ¬ Nat.Prime (6 * 40 - 1)) (_ : ¬ Nat.Prime (3 * 40 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 40 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h1
private theorem exists_41 (_ : ¬ Nat.Prime (6 * 41 - 1)) (_ : ¬ Nat.Prime (3 * 41 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 41 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  ⟨0, 40, by norm_num, by norm_num, by norm_num⟩
private theorem exists_42 (h1 : ¬ Nat.Prime (6 * 42 - 1)) (_ : ¬ Nat.Prime (3 * 42 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 42 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h1
private theorem exists_43 (h1 : ¬ Nat.Prime (6 * 43 - 1)) (_ : ¬ Nat.Prime (3 * 43 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 43 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h1
private theorem exists_44 (h1 : ¬ Nat.Prime (6 * 44 - 1)) (_ : ¬ Nat.Prime (3 * 44 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 44 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h1
private theorem exists_45 (h1 : ¬ Nat.Prime (6 * 45 - 1)) (_ : ¬ Nat.Prime (3 * 45 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 45 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h1
private theorem exists_46 (_ : ¬ Nat.Prime (6 * 46 - 1)) (h2 : ¬ Nat.Prime (3 * 46 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 46 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h2
private theorem exists_47 (h1 : ¬ Nat.Prime (6 * 47 - 1)) (_ : ¬ Nat.Prime (3 * 47 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 47 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h1
private theorem exists_48 (_ : ¬ Nat.Prime (6 * 48 - 1)) (_ : ¬ Nat.Prime (3 * 48 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 48 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  ⟨0, 47, by norm_num, by norm_num, by norm_num⟩
private theorem exists_49 (h1 : ¬ Nat.Prime (6 * 49 - 1)) (_ : ¬ Nat.Prime (3 * 49 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 49 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h1
private theorem exists_50 (_ : ¬ Nat.Prime (6 * 50 - 1)) (h2 : ¬ Nat.Prime (3 * 50 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 50 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h2
private theorem exists_51 (_ : ¬ Nat.Prime (6 * 51 - 1)) (_ : ¬ Nat.Prime (3 * 51 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 51 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  ⟨2, 46, by norm_num, by norm_num, by norm_num⟩
private theorem exists_52 (h1 : ¬ Nat.Prime (6 * 52 - 1)) (_ : ¬ Nat.Prime (3 * 52 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 52 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h1
private theorem exists_53 (h1 : ¬ Nat.Prime (6 * 53 - 1)) (_ : ¬ Nat.Prime (3 * 53 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 53 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h1
private theorem exists_54 (_ : ¬ Nat.Prime (6 * 54 - 1)) (h2 : ¬ Nat.Prime (3 * 54 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 54 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h2
private theorem exists_55 (_ : ¬ Nat.Prime (6 * 55 - 1)) (_ : ¬ Nat.Prime (3 * 55 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 55 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  ⟨1, 52, by norm_num, by norm_num, by norm_num⟩
private theorem exists_56 (_ : ¬ Nat.Prime (6 * 56 - 1)) (_ : ¬ Nat.Prime (3 * 56 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 56 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  ⟨0, 55, by norm_num, by norm_num, by norm_num⟩
private theorem exists_57 (_ : ¬ Nat.Prime (6 * 57 - 1)) (_ : ¬ Nat.Prime (3 * 57 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 57 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  ⟨0, 56, by norm_num, by norm_num, by norm_num⟩
private theorem exists_58 (h1 : ¬ Nat.Prime (6 * 58 - 1)) (_ : ¬ Nat.Prime (3 * 58 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 58 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h1
private theorem exists_59 (h1 : ¬ Nat.Prime (6 * 59 - 1)) (_ : ¬ Nat.Prime (3 * 59 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 59 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h1
private theorem exists_60 (h1 : ¬ Nat.Prime (6 * 60 - 1)) (_ : ¬ Nat.Prime (3 * 60 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 60 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h1
private theorem exists_61 (_ : ¬ Nat.Prime (6 * 61 - 1)) (_ : ¬ Nat.Prime (3 * 61 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 61 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  ⟨1, 58, by norm_num, by norm_num, by norm_num⟩
private theorem exists_62 (_ : ¬ Nat.Prime (6 * 62 - 1)) (_ : ¬ Nat.Prime (3 * 62 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 62 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  ⟨0, 61, by norm_num, by norm_num, by norm_num⟩
private theorem exists_63 (_ : ¬ Nat.Prime (6 * 63 - 1)) (_ : ¬ Nat.Prime (3 * 63 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 63 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  ⟨0, 62, by norm_num, by norm_num, by norm_num⟩
private theorem exists_64 (h1 : ¬ Nat.Prime (6 * 64 - 1)) (_ : ¬ Nat.Prime (3 * 64 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 64 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h1
private theorem exists_65 (h1 : ¬ Nat.Prime (6 * 65 - 1)) (_ : ¬ Nat.Prime (3 * 65 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 65 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h1
private theorem exists_66 (_ : ¬ Nat.Prime (6 * 66 - 1)) (h2 : ¬ Nat.Prime (3 * 66 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 66 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h2
private theorem exists_67 (h1 : ¬ Nat.Prime (6 * 67 - 1)) (_ : ¬ Nat.Prime (3 * 67 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 67 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h1
private theorem exists_68 (_ : ¬ Nat.Prime (6 * 68 - 1)) (_ : ¬ Nat.Prime (3 * 68 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 68 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  ⟨2, 63, by norm_num, by norm_num, by norm_num⟩
private theorem exists_69 (_ : ¬ Nat.Prime (6 * 69 - 1)) (_ : ¬ Nat.Prime (3 * 69 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 69 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  ⟨0, 68, by norm_num, by norm_num, by norm_num⟩
private theorem exists_70 (h1 : ¬ Nat.Prime (6 * 70 - 1)) (_ : ¬ Nat.Prime (3 * 70 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 70 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h1
private theorem exists_71 (_ : ¬ Nat.Prime (6 * 71 - 1)) (_ : ¬ Nat.Prime (3 * 71 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 71 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  ⟨0, 70, by norm_num, by norm_num, by norm_num⟩
private theorem exists_72 (h1 : ¬ Nat.Prime (6 * 72 - 1)) (_ : ¬ Nat.Prime (3 * 72 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 72 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h1
private theorem exists_73 (_ : ¬ Nat.Prime (6 * 73 - 1)) (_ : ¬ Nat.Prime (3 * 73 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 73 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  ⟨0, 72, by norm_num, by norm_num, by norm_num⟩
private theorem exists_74 (h1 : ¬ Nat.Prime (6 * 74 - 1)) (_ : ¬ Nat.Prime (3 * 74 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 74 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h1
private theorem exists_75 (h1 : ¬ Nat.Prime (6 * 75 - 1)) (_ : ¬ Nat.Prime (3 * 75 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 75 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h1
private theorem exists_76 (_ : ¬ Nat.Prime (6 * 76 - 1)) (h2 : ¬ Nat.Prime (3 * 76 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 76 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h2
private theorem exists_77 (h1 : ¬ Nat.Prime (6 * 77 - 1)) (_ : ¬ Nat.Prime (3 * 77 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 77 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h1
private theorem exists_78 (h1 : ¬ Nat.Prime (6 * 78 - 1)) (_ : ¬ Nat.Prime (3 * 78 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 78 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h1
private theorem exists_79 (_ : ¬ Nat.Prime (6 * 79 - 1)) (_ : ¬ Nat.Prime (3 * 79 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 79 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  ⟨1, 76, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80 (h1 : ¬ Nat.Prime (6 * 80 - 1)) (_ : ¬ Nat.Prime (3 * 80 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 80 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h1
private theorem exists_81 (_ : ¬ Nat.Prime (6 * 81 - 1)) (_ : ¬ Nat.Prime (3 * 81 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 81 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  ⟨2, 76, by norm_num, by norm_num, by norm_num⟩
private theorem exists_82 (h1 : ¬ Nat.Prime (6 * 82 - 1)) (_ : ¬ Nat.Prime (3 * 82 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 82 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h1
private theorem exists_83 (_ : ¬ Nat.Prime (6 * 83 - 1)) (_ : ¬ Nat.Prime (3 * 83 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 83 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  ⟨3, 76, by norm_num, by norm_num, by norm_num⟩
private theorem exists_84 (h1 : ¬ Nat.Prime (6 * 84 - 1)) (_ : ¬ Nat.Prime (3 * 84 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 84 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h1
private theorem exists_85 (h1 : ¬ Nat.Prime (6 * 85 - 1)) (_ : ¬ Nat.Prime (3 * 85 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 85 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h1
private theorem exists_86 (_ : ¬ Nat.Prime (6 * 86 - 1)) (_ : ¬ Nat.Prime (3 * 86 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 86 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  ⟨1, 83, by norm_num, by norm_num, by norm_num⟩
private theorem exists_87 (h1 : ¬ Nat.Prime (6 * 87 - 1)) (_ : ¬ Nat.Prime (3 * 87 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 87 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h1
private theorem exists_88 (_ : ¬ Nat.Prime (6 * 88 - 1)) (_ : ¬ Nat.Prime (3 * 88 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 88 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  ⟨0, 87, by norm_num, by norm_num, by norm_num⟩
private theorem exists_89 (_ : ¬ Nat.Prime (6 * 89 - 1)) (_ : ¬ Nat.Prime (3 * 89 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 89 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  ⟨6, 76, by norm_num, by norm_num, by norm_num⟩
private theorem exists_90 (_ : ¬ Nat.Prime (6 * 90 - 1)) (h2 : ¬ Nat.Prime (3 * 90 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 90 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h2
private theorem exists_91 (_ : ¬ Nat.Prime (6 * 91 - 1)) (_ : ¬ Nat.Prime (3 * 91 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 91 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  ⟨0, 90, by norm_num, by norm_num, by norm_num⟩
private theorem exists_92 (_ : ¬ Nat.Prime (6 * 92 - 1)) (h2 : ¬ Nat.Prime (3 * 92 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 92 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h2
private theorem exists_93 (h1 : ¬ Nat.Prime (6 * 93 - 1)) (_ : ¬ Nat.Prime (3 * 93 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 93 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h1
private theorem exists_94 (h1 : ¬ Nat.Prime (6 * 94 - 1)) (_ : ¬ Nat.Prime (3 * 94 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 94 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h1
private theorem exists_95 (h1 : ¬ Nat.Prime (6 * 95 - 1)) (_ : ¬ Nat.Prime (3 * 95 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 95 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h1
private theorem exists_96 (_ : ¬ Nat.Prime (6 * 96 - 1)) (_ : ¬ Nat.Prime (3 * 96 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 96 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  ⟨0, 95, by norm_num, by norm_num, by norm_num⟩
private theorem exists_97 (_ : ¬ Nat.Prime (6 * 97 - 1)) (_ : ¬ Nat.Prime (3 * 97 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 97 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  ⟨0, 96, by norm_num, by norm_num, by norm_num⟩
private theorem exists_98 (h1 : ¬ Nat.Prime (6 * 98 - 1)) (_ : ¬ Nat.Prime (3 * 98 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 98 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h1
private theorem exists_99 (h1 : ¬ Nat.Prime (6 * 99 - 1)) (_ : ¬ Nat.Prime (3 * 99 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 99 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h1
private theorem exists_100 (h1 : ¬ Nat.Prime (6 * 100 - 1)) (_ : ¬ Nat.Prime (3 * 100 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 100 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h1
private theorem exists_101 (_ : ¬ Nat.Prime (6 * 101 - 1)) (_ : ¬ Nat.Prime (3 * 101 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 101 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  ⟨0, 100, by norm_num, by norm_num, by norm_num⟩
private theorem exists_102 (_ : ¬ Nat.Prime (6 * 102 - 1)) (h2 : ¬ Nat.Prime (3 * 102 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 102 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h2
private theorem exists_103 (h1 : ¬ Nat.Prime (6 * 103 - 1)) (_ : ¬ Nat.Prime (3 * 103 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 103 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h1
private theorem exists_104 (_ : ¬ Nat.Prime (6 * 104 - 1)) (h2 : ¬ Nat.Prime (3 * 104 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 104 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h2
private theorem exists_105 (_ : ¬ Nat.Prime (6 * 105 - 1)) (_ : ¬ Nat.Prime (3 * 105 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 105 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  ⟨1, 102, by norm_num, by norm_num, by norm_num⟩
private theorem exists_106 (_ : ¬ Nat.Prime (6 * 106 - 1)) (_ : ¬ Nat.Prime (3 * 106 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 106 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  ⟨0, 105, by norm_num, by norm_num, by norm_num⟩
private theorem exists_107 (h1 : ¬ Nat.Prime (6 * 107 - 1)) (_ : ¬ Nat.Prime (3 * 107 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 107 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h1
private theorem exists_108 (h1 : ¬ Nat.Prime (6 * 108 - 1)) (_ : ¬ Nat.Prime (3 * 108 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 108 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h1
private theorem exists_109 (h1 : ¬ Nat.Prime (6 * 109 - 1)) (_ : ¬ Nat.Prime (3 * 109 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 109 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h1
private theorem exists_110 (h1 : ¬ Nat.Prime (6 * 110 - 1)) (_ : ¬ Nat.Prime (3 * 110 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 110 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h1
private theorem exists_111 (_ : ¬ Nat.Prime (6 * 111 - 1)) (_ : ¬ Nat.Prime (3 * 111 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 111 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  ⟨0, 110, by norm_num, by norm_num, by norm_num⟩
private theorem exists_112 (_ : ¬ Nat.Prime (6 * 112 - 1)) (h2 : ¬ Nat.Prime (3 * 112 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 112 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h2
private theorem exists_113 (h1 : ¬ Nat.Prime (6 * 113 - 1)) (_ : ¬ Nat.Prime (3 * 113 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 113 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h1
private theorem exists_114 (h1 : ¬ Nat.Prime (6 * 114 - 1)) (_ : ¬ Nat.Prime (3 * 114 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 114 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h1
private theorem exists_115 (_ : ¬ Nat.Prime (6 * 115 - 1)) (_ : ¬ Nat.Prime (3 * 115 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 115 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  ⟨1, 112, by norm_num, by norm_num, by norm_num⟩
private theorem exists_116 (_ : ¬ Nat.Prime (6 * 116 - 1)) (h2 : ¬ Nat.Prime (3 * 116 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 116 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h2
private theorem exists_117 (h1 : ¬ Nat.Prime (6 * 117 - 1)) (_ : ¬ Nat.Prime (3 * 117 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 117 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h1
private theorem exists_118 (_ : ¬ Nat.Prime (6 * 118 - 1)) (_ : ¬ Nat.Prime (3 * 118 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 118 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  ⟨1, 115, by norm_num, by norm_num, by norm_num⟩
private theorem exists_119 (_ : ¬ Nat.Prime (6 * 119 - 1)) (_ : ¬ Nat.Prime (3 * 119 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 119 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  ⟨0, 118, by norm_num, by norm_num, by norm_num⟩
private theorem exists_120 (h1 : ¬ Nat.Prime (6 * 120 - 1)) (_ : ¬ Nat.Prime (3 * 120 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 120 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h1
private theorem exists_121 (_ : ¬ Nat.Prime (6 * 121 - 1)) (_ : ¬ Nat.Prime (3 * 121 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 121 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  ⟨1, 118, by norm_num, by norm_num, by norm_num⟩
private theorem exists_122 (_ : ¬ Nat.Prime (6 * 122 - 1)) (h2 : ¬ Nat.Prime (3 * 122 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 122 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h2
private theorem exists_123 (_ : ¬ Nat.Prime (6 * 123 - 1)) (_ : ¬ Nat.Prime (3 * 123 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 123 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  ⟨0, 122, by norm_num, by norm_num, by norm_num⟩
private theorem exists_124 (h1 : ¬ Nat.Prime (6 * 124 - 1)) (_ : ¬ Nat.Prime (3 * 124 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 124 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h1
private theorem exists_125 (_ : ¬ Nat.Prime (6 * 125 - 1)) (_ : ¬ Nat.Prime (3 * 125 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 125 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  ⟨1, 122, by norm_num, by norm_num, by norm_num⟩
private theorem exists_126 (_ : ¬ Nat.Prime (6 * 126 - 1)) (h2 : ¬ Nat.Prime (3 * 126 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 126 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h2
private theorem exists_127 (h1 : ¬ Nat.Prime (6 * 127 - 1)) (_ : ¬ Nat.Prime (3 * 127 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 127 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h1
private theorem exists_128 (_ : ¬ Nat.Prime (6 * 128 - 1)) (_ : ¬ Nat.Prime (3 * 128 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 128 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  ⟨1, 125, by norm_num, by norm_num, by norm_num⟩
private theorem exists_129 (h1 : ¬ Nat.Prime (6 * 129 - 1)) (_ : ¬ Nat.Prime (3 * 129 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 129 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h1
private theorem exists_130 (_ : ¬ Nat.Prime (6 * 130 - 1)) (_ : ¬ Nat.Prime (3 * 130 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 130 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  ⟨2, 125, by norm_num, by norm_num, by norm_num⟩
private theorem exists_131 (_ : ¬ Nat.Prime (6 * 131 - 1)) (_ : ¬ Nat.Prime (3 * 131 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 131 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  ⟨1, 128, by norm_num, by norm_num, by norm_num⟩
private theorem exists_132 (_ : ¬ Nat.Prime (6 * 132 - 1)) (h2 : ¬ Nat.Prime (3 * 132 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 132 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h2
private theorem exists_133 (h1 : ¬ Nat.Prime (6 * 133 - 1)) (_ : ¬ Nat.Prime (3 * 133 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 133 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h1
private theorem exists_134 (_ : ¬ Nat.Prime (6 * 134 - 1)) (_ : ¬ Nat.Prime (3 * 134 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 134 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  ⟨1, 131, by norm_num, by norm_num, by norm_num⟩
private theorem exists_135 (h1 : ¬ Nat.Prime (6 * 135 - 1)) (_ : ¬ Nat.Prime (3 * 135 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 135 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h1
private theorem exists_136 (_ : ¬ Nat.Prime (6 * 136 - 1)) (h2 : ¬ Nat.Prime (3 * 136 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 136 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h2
private theorem exists_137 (h1 : ¬ Nat.Prime (6 * 137 - 1)) (_ : ¬ Nat.Prime (3 * 137 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 137 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h1
private theorem exists_138 (h1 : ¬ Nat.Prime (6 * 138 - 1)) (_ : ¬ Nat.Prime (3 * 138 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 138 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h1
private theorem exists_139 (_ : ¬ Nat.Prime (6 * 139 - 1)) (_ : ¬ Nat.Prime (3 * 139 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 139 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  ⟨0, 138, by norm_num, by norm_num, by norm_num⟩
private theorem exists_140 (h1 : ¬ Nat.Prime (6 * 140 - 1)) (_ : ¬ Nat.Prime (3 * 140 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 140 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h1
private theorem exists_141 (_ : ¬ Nat.Prime (6 * 141 - 1)) (_ : ¬ Nat.Prime (3 * 141 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 141 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  ⟨1, 138, by norm_num, by norm_num, by norm_num⟩
private theorem exists_142 (_ : ¬ Nat.Prime (6 * 142 - 1)) (_ : ¬ Nat.Prime (3 * 142 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 142 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  ⟨2, 137, by norm_num, by norm_num, by norm_num⟩
private theorem exists_143 (h1 : ¬ Nat.Prime (6 * 143 - 1)) (_ : ¬ Nat.Prime (3 * 143 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 143 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h1
private theorem exists_144 (h1 : ¬ Nat.Prime (6 * 144 - 1)) (_ : ¬ Nat.Prime (3 * 144 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 144 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h1
private theorem exists_145 (_ : ¬ Nat.Prime (6 * 145 - 1)) (_ : ¬ Nat.Prime (3 * 145 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 145 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  ⟨1, 142, by norm_num, by norm_num, by norm_num⟩
private theorem exists_146 (_ : ¬ Nat.Prime (6 * 146 - 1)) (h2 : ¬ Nat.Prime (3 * 146 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 146 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h2
private theorem exists_147 (h1 : ¬ Nat.Prime (6 * 147 - 1)) (_ : ¬ Nat.Prime (3 * 147 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 147 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h1
private theorem exists_148 (h1 : ¬ Nat.Prime (6 * 148 - 1)) (_ : ¬ Nat.Prime (3 * 148 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 148 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h1
private theorem exists_149 (_ : ¬ Nat.Prime (6 * 149 - 1)) (_ : ¬ Nat.Prime (3 * 149 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 149 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  ⟨1, 146, by norm_num, by norm_num, by norm_num⟩
private theorem exists_150 (_ : ¬ Nat.Prime (6 * 150 - 1)) (_ : ¬ Nat.Prime (3 * 150 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 150 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  ⟨1, 147, by norm_num, by norm_num, by norm_num⟩
private theorem exists_151 (_ : ¬ Nat.Prime (6 * 151 - 1)) (_ : ¬ Nat.Prime (3 * 151 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 151 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  ⟨2, 146, by norm_num, by norm_num, by norm_num⟩
private theorem exists_152 (h1 : ¬ Nat.Prime (6 * 152 - 1)) (_ : ¬ Nat.Prime (3 * 152 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 152 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h1
private theorem exists_153 (_ : ¬ Nat.Prime (6 * 153 - 1)) (_ : ¬ Nat.Prime (3 * 153 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 153 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  ⟨3, 146, by norm_num, by norm_num, by norm_num⟩
private theorem exists_154 (_ : ¬ Nat.Prime (6 * 154 - 1)) (h2 : ¬ Nat.Prime (3 * 154 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 154 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h2
private theorem exists_155 (h1 : ¬ Nat.Prime (6 * 155 - 1)) (_ : ¬ Nat.Prime (3 * 155 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 155 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h1
private theorem exists_156 (_ : ¬ Nat.Prime (6 * 156 - 1)) (_ : ¬ Nat.Prime (3 * 156 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 156 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  ⟨1, 153, by norm_num, by norm_num, by norm_num⟩
private theorem exists_157 (h1 : ¬ Nat.Prime (6 * 157 - 1)) (_ : ¬ Nat.Prime (3 * 157 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 157 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h1
private theorem exists_158 (h1 : ¬ Nat.Prime (6 * 158 - 1)) (_ : ¬ Nat.Prime (3 * 158 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 158 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h1
private theorem exists_159 (h1 : ¬ Nat.Prime (6 * 159 - 1)) (_ : ¬ Nat.Prime (3 * 159 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 159 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h1
private theorem exists_160 (_ : ¬ Nat.Prime (6 * 160 - 1)) (_ : ¬ Nat.Prime (3 * 160 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 160 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  ⟨3, 153, by norm_num, by norm_num, by norm_num⟩
private theorem exists_161 (_ : ¬ Nat.Prime (6 * 161 - 1)) (_ : ¬ Nat.Prime (3 * 161 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 161 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  ⟨2, 156, by norm_num, by norm_num, by norm_num⟩
private theorem exists_162 (h1 : ¬ Nat.Prime (6 * 162 - 1)) (_ : ¬ Nat.Prime (3 * 162 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 162 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h1
private theorem exists_163 (h1 : ¬ Nat.Prime (6 * 163 - 1)) (_ : ¬ Nat.Prime (3 * 163 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 163 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h1
private theorem exists_164 (h1 : ¬ Nat.Prime (6 * 164 - 1)) (_ : ¬ Nat.Prime (3 * 164 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 164 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h1
private theorem exists_165 (_ : ¬ Nat.Prime (6 * 165 - 1)) (_ : ¬ Nat.Prime (3 * 165 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 165 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  ⟨4, 156, by norm_num, by norm_num, by norm_num⟩
private theorem exists_166 (_ : ¬ Nat.Prime (6 * 166 - 1)) (h2 : ¬ Nat.Prime (3 * 166 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 166 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h2
private theorem exists_167 (_ : ¬ Nat.Prime (6 * 167 - 1)) (_ : ¬ Nat.Prime (3 * 167 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 167 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  ⟨0, 166, by norm_num, by norm_num, by norm_num⟩
private theorem exists_168 (_ : ¬ Nat.Prime (6 * 168 - 1)) (_ : ¬ Nat.Prime (3 * 168 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 168 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  ⟨1, 165, by norm_num, by norm_num, by norm_num⟩
private theorem exists_169 (h1 : ¬ Nat.Prime (6 * 169 - 1)) (_ : ¬ Nat.Prime (3 * 169 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 169 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h1
private theorem exists_170 (h1 : ¬ Nat.Prime (6 * 170 - 1)) (_ : ¬ Nat.Prime (3 * 170 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 170 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h1
private theorem exists_171 (_ : ¬ Nat.Prime (6 * 171 - 1)) (_ : ¬ Nat.Prime (3 * 171 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 171 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  ⟨0, 170, by norm_num, by norm_num, by norm_num⟩
private theorem exists_172 (h1 : ¬ Nat.Prime (6 * 172 - 1)) (_ : ¬ Nat.Prime (3 * 172 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 172 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h1
private theorem exists_173 (_ : ¬ Nat.Prime (6 * 173 - 1)) (_ : ¬ Nat.Prime (3 * 173 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 173 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  ⟨0, 172, by norm_num, by norm_num, by norm_num⟩
private theorem exists_174 (_ : ¬ Nat.Prime (6 * 174 - 1)) (h2 : ¬ Nat.Prime (3 * 174 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 174 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h2
private theorem exists_175 (h1 : ¬ Nat.Prime (6 * 175 - 1)) (_ : ¬ Nat.Prime (3 * 175 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 175 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h1
private theorem exists_176 (_ : ¬ Nat.Prime (6 * 176 - 1)) (_ : ¬ Nat.Prime (3 * 176 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 176 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  ⟨0, 175, by norm_num, by norm_num, by norm_num⟩
private theorem exists_177 (h1 : ¬ Nat.Prime (6 * 177 - 1)) (_ : ¬ Nat.Prime (3 * 177 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 177 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h1
private theorem exists_178 (_ : ¬ Nat.Prime (6 * 178 - 1)) (_ : ¬ Nat.Prime (3 * 178 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 178 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  ⟨0, 177, by norm_num, by norm_num, by norm_num⟩
private theorem exists_179 (_ : ¬ Nat.Prime (6 * 179 - 1)) (_ : ¬ Nat.Prime (3 * 179 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 179 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  ⟨0, 178, by norm_num, by norm_num, by norm_num⟩
private theorem exists_180 (_ : ¬ Nat.Prime (6 * 180 - 1)) (h2 : ¬ Nat.Prime (3 * 180 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 180 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h2
private theorem exists_181 (_ : ¬ Nat.Prime (6 * 181 - 1)) (_ : ¬ Nat.Prime (3 * 181 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 181 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  ⟨1, 178, by norm_num, by norm_num, by norm_num⟩
private theorem exists_182 (h1 : ¬ Nat.Prime (6 * 182 - 1)) (_ : ¬ Nat.Prime (3 * 182 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 182 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h1
private theorem exists_183 (h1 : ¬ Nat.Prime (6 * 183 - 1)) (_ : ¬ Nat.Prime (3 * 183 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 183 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h1
private theorem exists_184 (h1 : ¬ Nat.Prime (6 * 184 - 1)) (_ : ¬ Nat.Prime (3 * 184 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 184 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h1
private theorem exists_185 (h1 : ¬ Nat.Prime (6 * 185 - 1)) (_ : ¬ Nat.Prime (3 * 185 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 185 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h1
private theorem exists_186 (_ : ¬ Nat.Prime (6 * 186 - 1)) (_ : ¬ Nat.Prime (3 * 186 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 186 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  ⟨2, 181, by norm_num, by norm_num, by norm_num⟩
private theorem exists_187 (_ : ¬ Nat.Prime (6 * 187 - 1)) (_ : ¬ Nat.Prime (3 * 187 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 187 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  ⟨0, 186, by norm_num, by norm_num, by norm_num⟩
private theorem exists_188 (_ : ¬ Nat.Prime (6 * 188 - 1)) (_ : ¬ Nat.Prime (3 * 188 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 188 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  ⟨0, 187, by norm_num, by norm_num, by norm_num⟩
private theorem exists_189 (_ : ¬ Nat.Prime (6 * 189 - 1)) (_ : ¬ Nat.Prime (3 * 189 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 189 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  ⟨0, 188, by norm_num, by norm_num, by norm_num⟩
private theorem exists_190 (_ : ¬ Nat.Prime (6 * 190 - 1)) (h2 : ¬ Nat.Prime (3 * 190 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 190 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h2
private theorem exists_191 (_ : ¬ Nat.Prime (6 * 191 - 1)) (_ : ¬ Nat.Prime (3 * 191 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 191 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  ⟨1, 188, by norm_num, by norm_num, by norm_num⟩
private theorem exists_192 (h1 : ¬ Nat.Prime (6 * 192 - 1)) (_ : ¬ Nat.Prime (3 * 192 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 192 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h1
private theorem exists_193 (_ : ¬ Nat.Prime (6 * 193 - 1)) (_ : ¬ Nat.Prime (3 * 193 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 193 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  ⟨0, 192, by norm_num, by norm_num, by norm_num⟩
private theorem exists_194 (h1 : ¬ Nat.Prime (6 * 194 - 1)) (_ : ¬ Nat.Prime (3 * 194 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 194 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h1
private theorem exists_195 (_ : ¬ Nat.Prime (6 * 195 - 1)) (_ : ¬ Nat.Prime (3 * 195 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 195 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  ⟨1, 192, by norm_num, by norm_num, by norm_num⟩
private theorem exists_196 (_ : ¬ Nat.Prime (6 * 196 - 1)) (_ : ¬ Nat.Prime (3 * 196 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 196 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  ⟨0, 195, by norm_num, by norm_num, by norm_num⟩
private theorem exists_197 (h1 : ¬ Nat.Prime (6 * 197 - 1)) (_ : ¬ Nat.Prime (3 * 197 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 197 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h1
private theorem exists_198 (h1 : ¬ Nat.Prime (6 * 198 - 1)) (_ : ¬ Nat.Prime (3 * 198 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 198 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h1
private theorem exists_199 (h1 : ¬ Nat.Prime (6 * 199 - 1)) (_ : ¬ Nat.Prime (3 * 199 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 199 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h1
private theorem exists_200 (_ : ¬ Nat.Prime (6 * 200 - 1)) (h2 : ¬ Nat.Prime (3 * 200 + 1)) : ∃ u v : ℕ, 2 * u + v + 1 = 200 ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) :=
  absurd (by norm_num) h2
private theorem exists_block_1_20 (k : ℕ) (hlo : 1 ≤ k) (hhi : k ≤ 20) (hnp1 : ¬ Nat.Prime (6 * k - 1)) (hnp2 : ¬ Nat.Prime (3 * k + 1)) :
    ∃ u v : ℕ, 2 * u + v + 1 = k ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) := by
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
private theorem exists_block_21_40 (k : ℕ) (hlo : 21 ≤ k) (hhi : k ≤ 40) (hnp1 : ¬ Nat.Prime (6 * k - 1)) (hnp2 : ¬ Nat.Prime (3 * k + 1)) :
    ∃ u v : ℕ, 2 * u + v + 1 = k ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) := by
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
private theorem exists_block_41_60 (k : ℕ) (hlo : 41 ≤ k) (hhi : k ≤ 60) (hnp1 : ¬ Nat.Prime (6 * k - 1)) (hnp2 : ¬ Nat.Prime (3 * k + 1)) :
    ∃ u v : ℕ, 2 * u + v + 1 = k ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) := by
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
private theorem exists_block_61_80 (k : ℕ) (hlo : 61 ≤ k) (hhi : k ≤ 80) (hnp1 : ¬ Nat.Prime (6 * k - 1)) (hnp2 : ¬ Nat.Prime (3 * k + 1)) :
    ∃ u v : ℕ, 2 * u + v + 1 = k ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) := by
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
private theorem exists_block_81_100 (k : ℕ) (hlo : 81 ≤ k) (hhi : k ≤ 100) (hnp1 : ¬ Nat.Prime (6 * k - 1)) (hnp2 : ¬ Nat.Prime (3 * k + 1)) :
    ∃ u v : ℕ, 2 * u + v + 1 = k ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) := by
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
private theorem exists_block_101_120 (k : ℕ) (hlo : 101 ≤ k) (hhi : k ≤ 120) (hnp1 : ¬ Nat.Prime (6 * k - 1)) (hnp2 : ¬ Nat.Prime (3 * k + 1)) :
    ∃ u v : ℕ, 2 * u + v + 1 = k ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) := by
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
private theorem exists_block_121_140 (k : ℕ) (hlo : 121 ≤ k) (hhi : k ≤ 140) (hnp1 : ¬ Nat.Prime (6 * k - 1)) (hnp2 : ¬ Nat.Prime (3 * k + 1)) :
    ∃ u v : ℕ, 2 * u + v + 1 = k ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) := by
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
private theorem exists_block_141_160 (k : ℕ) (hlo : 141 ≤ k) (hhi : k ≤ 160) (hnp1 : ¬ Nat.Prime (6 * k - 1)) (hnp2 : ¬ Nat.Prime (3 * k + 1)) :
    ∃ u v : ℕ, 2 * u + v + 1 = k ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) := by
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
private theorem exists_block_161_180 (k : ℕ) (hlo : 161 ≤ k) (hhi : k ≤ 180) (hnp1 : ¬ Nat.Prime (6 * k - 1)) (hnp2 : ¬ Nat.Prime (3 * k + 1)) :
    ∃ u v : ℕ, 2 * u + v + 1 = k ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) := by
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
private theorem exists_block_181_200 (k : ℕ) (hlo : 181 ≤ k) (hhi : k ≤ 200) (hnp1 : ¬ Nat.Prime (6 * k - 1)) (hnp2 : ¬ Nat.Prime (3 * k + 1)) :
    ∃ u v : ℕ, 2 * u + v + 1 = k ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) := by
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

private theorem exists_of_range (k : ℕ) (hn : 0 < k) (hN : k ≤ 200) (hnp1 : ¬ Nat.Prime (6 * k - 1)) (hnp2 : ¬ Nat.Prime (3 * k + 1)) :
    ∃ u v : ℕ, 2 * u + v + 1 = k ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1) := by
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
  ∀ k : ℕ, 0 < k → k ≤ 200 → ¬ Nat.Prime (6 * k - 1) → ¬ Nat.Prime (3 * k + 1) → ∃ u v : ℕ, 2 * u + v + 1 = k ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1)

def H2 : Prop :=
  ∀ k : ℕ, 200 < k → ¬ Nat.Prime (6 * k - 1) → ¬ Nat.Prime (3 * k + 1) → ∃ u v : ℕ, 2 * u + v + 1 = k ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1)

theorem H1_holds : H1 := by
  intro k hk hN hnp1 hnp2
  exact exists_of_range k hk hN hnp1 hnp2

theorem main : H1 → H2 → OMA.R_OeisA103151_conjecture_R1_H2_R3.H1 := by
  intro h1 h2 k hk hnp1 hnp2
  rcases Nat.lt_or_ge 200 k with h | h
  · exact h2 k h hnp1 hnp2
  · exact h1 k (by omega) h hnp1 hnp2

end OMA.R_OeisA103151_conjecture_R1_H2_R3_H1_R1
