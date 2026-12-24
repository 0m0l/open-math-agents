import OMAReductions.R_oeis_a059965_R2
import Mathlib

/-
  Every n with 6 ≤ n ≤ 155: if n is odd it is a sum of three primes.
  The leftover is every n > 155.
-/

namespace OMA.R_oeis_a059965_R2_H1_R1

private theorem exists_6 (ho : 6 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 6 :=
  absurd ho (by decide)
private theorem exists_7 (ho : 7 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 7 :=
  ⟨2, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8 (ho : 8 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 8 :=
  absurd ho (by decide)
private theorem exists_9 (ho : 9 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 9 :=
  ⟨2, 2, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10 (ho : 10 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 10 :=
  absurd ho (by decide)
private theorem exists_11 (ho : 11 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 11 :=
  ⟨2, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_12 (ho : 12 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 12 :=
  absurd ho (by decide)
private theorem exists_13 (ho : 13 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 13 :=
  ⟨3, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_14 (ho : 14 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 14 :=
  absurd ho (by decide)
private theorem exists_15 (ho : 15 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 15 :=
  ⟨2, 2, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16 (ho : 16 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 16 :=
  absurd ho (by decide)
private theorem exists_17 (ho : 17 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 17 :=
  ⟨2, 2, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18 (ho : 18 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 18 :=
  absurd ho (by decide)
private theorem exists_19 (ho : 19 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 19 :=
  ⟨3, 3, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20 (ho : 20 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 20 :=
  absurd ho (by decide)
private theorem exists_21 (ho : 21 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 21 :=
  ⟨2, 2, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_22 (ho : 22 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 22 :=
  absurd ho (by decide)
private theorem exists_23 (ho : 23 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 23 :=
  ⟨2, 2, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_24 (ho : 24 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 24 :=
  absurd ho (by decide)
private theorem exists_25 (ho : 25 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 25 :=
  ⟨3, 3, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_26 (ho : 26 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 26 :=
  absurd ho (by decide)
private theorem exists_27 (ho : 27 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 27 :=
  ⟨2, 2, 23, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_28 (ho : 28 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 28 :=
  absurd ho (by decide)
private theorem exists_29 (ho : 29 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 29 :=
  ⟨3, 3, 23, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_30 (ho : 30 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 30 :=
  absurd ho (by decide)
private theorem exists_31 (ho : 31 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 31 :=
  ⟨3, 5, 23, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_32 (ho : 32 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 32 :=
  absurd ho (by decide)
private theorem exists_33 (ho : 33 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 33 :=
  ⟨2, 2, 29, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_34 (ho : 34 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 34 :=
  absurd ho (by decide)
private theorem exists_35 (ho : 35 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 35 :=
  ⟨2, 2, 31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_36 (ho : 36 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 36 :=
  absurd ho (by decide)
private theorem exists_37 (ho : 37 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 37 :=
  ⟨3, 3, 31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_38 (ho : 38 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 38 :=
  absurd ho (by decide)
private theorem exists_39 (ho : 39 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 39 :=
  ⟨3, 5, 31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40 (ho : 40 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 40 :=
  absurd ho (by decide)
private theorem exists_41 (ho : 41 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 41 :=
  ⟨2, 2, 37, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_42 (ho : 42 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 42 :=
  absurd ho (by decide)
private theorem exists_43 (ho : 43 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 43 :=
  ⟨3, 3, 37, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_44 (ho : 44 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 44 :=
  absurd ho (by decide)
private theorem exists_45 (ho : 45 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 45 :=
  ⟨2, 2, 41, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_46 (ho : 46 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 46 :=
  absurd ho (by decide)
private theorem exists_47 (ho : 47 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 47 :=
  ⟨2, 2, 43, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48 (ho : 48 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 48 :=
  absurd ho (by decide)
private theorem exists_49 (ho : 49 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 49 :=
  ⟨3, 3, 43, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50 (ho : 50 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 50 :=
  absurd ho (by decide)
private theorem exists_51 (ho : 51 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 51 :=
  ⟨2, 2, 47, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_52 (ho : 52 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 52 :=
  absurd ho (by decide)
private theorem exists_53 (ho : 53 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 53 :=
  ⟨3, 3, 47, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_54 (ho : 54 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 54 :=
  absurd ho (by decide)
private theorem exists_55 (ho : 55 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 55 :=
  ⟨3, 5, 47, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_56 (ho : 56 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 56 :=
  absurd ho (by decide)
private theorem exists_57 (ho : 57 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 57 :=
  ⟨2, 2, 53, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_58 (ho : 58 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 58 :=
  absurd ho (by decide)
private theorem exists_59 (ho : 59 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 59 :=
  ⟨3, 3, 53, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_60 (ho : 60 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 60 :=
  absurd ho (by decide)
private theorem exists_61 (ho : 61 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 61 :=
  ⟨3, 5, 53, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_62 (ho : 62 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 62 :=
  absurd ho (by decide)
private theorem exists_63 (ho : 63 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 63 :=
  ⟨2, 2, 59, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_64 (ho : 64 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 64 :=
  absurd ho (by decide)
private theorem exists_65 (ho : 65 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 65 :=
  ⟨2, 2, 61, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_66 (ho : 66 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 66 :=
  absurd ho (by decide)
private theorem exists_67 (ho : 67 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 67 :=
  ⟨3, 3, 61, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_68 (ho : 68 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 68 :=
  absurd ho (by decide)
private theorem exists_69 (ho : 69 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 69 :=
  ⟨3, 5, 61, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_70 (ho : 70 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 70 :=
  absurd ho (by decide)
private theorem exists_71 (ho : 71 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 71 :=
  ⟨2, 2, 67, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_72 (ho : 72 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 72 :=
  absurd ho (by decide)
private theorem exists_73 (ho : 73 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 73 :=
  ⟨3, 3, 67, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_74 (ho : 74 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 74 :=
  absurd ho (by decide)
private theorem exists_75 (ho : 75 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 75 :=
  ⟨2, 2, 71, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_76 (ho : 76 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 76 :=
  absurd ho (by decide)
private theorem exists_77 (ho : 77 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 77 :=
  ⟨2, 2, 73, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_78 (ho : 78 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 78 :=
  absurd ho (by decide)
private theorem exists_79 (ho : 79 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 79 :=
  ⟨3, 3, 73, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80 (ho : 80 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 80 :=
  absurd ho (by decide)
private theorem exists_81 (ho : 81 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 81 :=
  ⟨3, 5, 73, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_82 (ho : 82 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 82 :=
  absurd ho (by decide)
private theorem exists_83 (ho : 83 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 83 :=
  ⟨2, 2, 79, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_84 (ho : 84 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 84 :=
  absurd ho (by decide)
private theorem exists_85 (ho : 85 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 85 :=
  ⟨3, 3, 79, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_86 (ho : 86 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 86 :=
  absurd ho (by decide)
private theorem exists_87 (ho : 87 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 87 :=
  ⟨2, 2, 83, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_88 (ho : 88 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 88 :=
  absurd ho (by decide)
private theorem exists_89 (ho : 89 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 89 :=
  ⟨3, 3, 83, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_90 (ho : 90 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 90 :=
  absurd ho (by decide)
private theorem exists_91 (ho : 91 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 91 :=
  ⟨3, 5, 83, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_92 (ho : 92 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 92 :=
  absurd ho (by decide)
private theorem exists_93 (ho : 93 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 93 :=
  ⟨2, 2, 89, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_94 (ho : 94 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 94 :=
  absurd ho (by decide)
private theorem exists_95 (ho : 95 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 95 :=
  ⟨3, 3, 89, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_96 (ho : 96 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 96 :=
  absurd ho (by decide)
private theorem exists_97 (ho : 97 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 97 :=
  ⟨3, 5, 89, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_98 (ho : 98 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 98 :=
  absurd ho (by decide)
private theorem exists_99 (ho : 99 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 99 :=
  ⟨3, 7, 89, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100 (ho : 100 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 100 :=
  absurd ho (by decide)
private theorem exists_101 (ho : 101 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 101 :=
  ⟨2, 2, 97, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_102 (ho : 102 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 102 :=
  absurd ho (by decide)
private theorem exists_103 (ho : 103 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 103 :=
  ⟨3, 3, 97, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_104 (ho : 104 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 104 :=
  absurd ho (by decide)
private theorem exists_105 (ho : 105 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 105 :=
  ⟨2, 2, 101, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_106 (ho : 106 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 106 :=
  absurd ho (by decide)
private theorem exists_107 (ho : 107 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 107 :=
  ⟨2, 2, 103, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_108 (ho : 108 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 108 :=
  absurd ho (by decide)
private theorem exists_109 (ho : 109 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 109 :=
  ⟨3, 3, 103, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_110 (ho : 110 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 110 :=
  absurd ho (by decide)
private theorem exists_111 (ho : 111 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 111 :=
  ⟨2, 2, 107, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_112 (ho : 112 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 112 :=
  absurd ho (by decide)
private theorem exists_113 (ho : 113 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 113 :=
  ⟨2, 2, 109, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_114 (ho : 114 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 114 :=
  absurd ho (by decide)
private theorem exists_115 (ho : 115 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 115 :=
  ⟨3, 3, 109, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_116 (ho : 116 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 116 :=
  absurd ho (by decide)
private theorem exists_117 (ho : 117 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 117 :=
  ⟨2, 2, 113, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_118 (ho : 118 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 118 :=
  absurd ho (by decide)
private theorem exists_119 (ho : 119 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 119 :=
  ⟨3, 3, 113, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_120 (ho : 120 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 120 :=
  absurd ho (by decide)
private theorem exists_121 (ho : 121 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 121 :=
  ⟨3, 5, 113, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_122 (ho : 122 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 122 :=
  absurd ho (by decide)
private theorem exists_123 (ho : 123 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 123 :=
  ⟨3, 7, 113, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_124 (ho : 124 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 124 :=
  absurd ho (by decide)
private theorem exists_125 (ho : 125 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 125 :=
  ⟨3, 13, 109, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_126 (ho : 126 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 126 :=
  absurd ho (by decide)
private theorem exists_127 (ho : 127 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 127 :=
  ⟨3, 11, 113, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_128 (ho : 128 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 128 :=
  absurd ho (by decide)
private theorem exists_129 (ho : 129 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 129 :=
  ⟨3, 13, 113, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_130 (ho : 130 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 130 :=
  absurd ho (by decide)
private theorem exists_131 (ho : 131 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 131 :=
  ⟨2, 2, 127, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_132 (ho : 132 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 132 :=
  absurd ho (by decide)
private theorem exists_133 (ho : 133 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 133 :=
  ⟨3, 3, 127, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_134 (ho : 134 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 134 :=
  absurd ho (by decide)
private theorem exists_135 (ho : 135 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 135 :=
  ⟨2, 2, 131, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_136 (ho : 136 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 136 :=
  absurd ho (by decide)
private theorem exists_137 (ho : 137 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 137 :=
  ⟨3, 3, 131, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_138 (ho : 138 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 138 :=
  absurd ho (by decide)
private theorem exists_139 (ho : 139 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 139 :=
  ⟨3, 5, 131, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_140 (ho : 140 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 140 :=
  absurd ho (by decide)
private theorem exists_141 (ho : 141 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 141 :=
  ⟨2, 2, 137, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_142 (ho : 142 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 142 :=
  absurd ho (by decide)
private theorem exists_143 (ho : 143 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 143 :=
  ⟨2, 2, 139, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_144 (ho : 144 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 144 :=
  absurd ho (by decide)
private theorem exists_145 (ho : 145 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 145 :=
  ⟨3, 3, 139, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_146 (ho : 146 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 146 :=
  absurd ho (by decide)
private theorem exists_147 (ho : 147 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 147 :=
  ⟨3, 5, 139, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_148 (ho : 148 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 148 :=
  absurd ho (by decide)
private theorem exists_149 (ho : 149 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 149 :=
  ⟨3, 7, 139, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_150 (ho : 150 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 150 :=
  absurd ho (by decide)
private theorem exists_151 (ho : 151 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 151 :=
  ⟨3, 11, 137, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_152 (ho : 152 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 152 :=
  absurd ho (by decide)
private theorem exists_153 (ho : 153 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 153 :=
  ⟨2, 2, 149, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_154 (ho : 154 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 154 :=
  absurd ho (by decide)
private theorem exists_155 (ho : 155 % 2 = 1) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 155 :=
  ⟨2, 2, 151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_6_25 (n : ℕ) (hlo : 6 ≤ n) (hhi : n ≤ 25) (ho : n % 2 = 1) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = n := by
  interval_cases n
  · exact exists_6 ho
  · exact exists_7 ho
  · exact exists_8 ho
  · exact exists_9 ho
  · exact exists_10 ho
  · exact exists_11 ho
  · exact exists_12 ho
  · exact exists_13 ho
  · exact exists_14 ho
  · exact exists_15 ho
  · exact exists_16 ho
  · exact exists_17 ho
  · exact exists_18 ho
  · exact exists_19 ho
  · exact exists_20 ho
  · exact exists_21 ho
  · exact exists_22 ho
  · exact exists_23 ho
  · exact exists_24 ho
  · exact exists_25 ho
private theorem exists_block_26_45 (n : ℕ) (hlo : 26 ≤ n) (hhi : n ≤ 45) (ho : n % 2 = 1) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = n := by
  interval_cases n
  · exact exists_26 ho
  · exact exists_27 ho
  · exact exists_28 ho
  · exact exists_29 ho
  · exact exists_30 ho
  · exact exists_31 ho
  · exact exists_32 ho
  · exact exists_33 ho
  · exact exists_34 ho
  · exact exists_35 ho
  · exact exists_36 ho
  · exact exists_37 ho
  · exact exists_38 ho
  · exact exists_39 ho
  · exact exists_40 ho
  · exact exists_41 ho
  · exact exists_42 ho
  · exact exists_43 ho
  · exact exists_44 ho
  · exact exists_45 ho
private theorem exists_block_46_65 (n : ℕ) (hlo : 46 ≤ n) (hhi : n ≤ 65) (ho : n % 2 = 1) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = n := by
  interval_cases n
  · exact exists_46 ho
  · exact exists_47 ho
  · exact exists_48 ho
  · exact exists_49 ho
  · exact exists_50 ho
  · exact exists_51 ho
  · exact exists_52 ho
  · exact exists_53 ho
  · exact exists_54 ho
  · exact exists_55 ho
  · exact exists_56 ho
  · exact exists_57 ho
  · exact exists_58 ho
  · exact exists_59 ho
  · exact exists_60 ho
  · exact exists_61 ho
  · exact exists_62 ho
  · exact exists_63 ho
  · exact exists_64 ho
  · exact exists_65 ho
private theorem exists_block_66_85 (n : ℕ) (hlo : 66 ≤ n) (hhi : n ≤ 85) (ho : n % 2 = 1) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = n := by
  interval_cases n
  · exact exists_66 ho
  · exact exists_67 ho
  · exact exists_68 ho
  · exact exists_69 ho
  · exact exists_70 ho
  · exact exists_71 ho
  · exact exists_72 ho
  · exact exists_73 ho
  · exact exists_74 ho
  · exact exists_75 ho
  · exact exists_76 ho
  · exact exists_77 ho
  · exact exists_78 ho
  · exact exists_79 ho
  · exact exists_80 ho
  · exact exists_81 ho
  · exact exists_82 ho
  · exact exists_83 ho
  · exact exists_84 ho
  · exact exists_85 ho
private theorem exists_block_86_105 (n : ℕ) (hlo : 86 ≤ n) (hhi : n ≤ 105) (ho : n % 2 = 1) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = n := by
  interval_cases n
  · exact exists_86 ho
  · exact exists_87 ho
  · exact exists_88 ho
  · exact exists_89 ho
  · exact exists_90 ho
  · exact exists_91 ho
  · exact exists_92 ho
  · exact exists_93 ho
  · exact exists_94 ho
  · exact exists_95 ho
  · exact exists_96 ho
  · exact exists_97 ho
  · exact exists_98 ho
  · exact exists_99 ho
  · exact exists_100 ho
  · exact exists_101 ho
  · exact exists_102 ho
  · exact exists_103 ho
  · exact exists_104 ho
  · exact exists_105 ho
private theorem exists_block_106_125 (n : ℕ) (hlo : 106 ≤ n) (hhi : n ≤ 125) (ho : n % 2 = 1) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = n := by
  interval_cases n
  · exact exists_106 ho
  · exact exists_107 ho
  · exact exists_108 ho
  · exact exists_109 ho
  · exact exists_110 ho
  · exact exists_111 ho
  · exact exists_112 ho
  · exact exists_113 ho
  · exact exists_114 ho
  · exact exists_115 ho
  · exact exists_116 ho
  · exact exists_117 ho
  · exact exists_118 ho
  · exact exists_119 ho
  · exact exists_120 ho
  · exact exists_121 ho
  · exact exists_122 ho
  · exact exists_123 ho
  · exact exists_124 ho
  · exact exists_125 ho
private theorem exists_block_126_145 (n : ℕ) (hlo : 126 ≤ n) (hhi : n ≤ 145) (ho : n % 2 = 1) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = n := by
  interval_cases n
  · exact exists_126 ho
  · exact exists_127 ho
  · exact exists_128 ho
  · exact exists_129 ho
  · exact exists_130 ho
  · exact exists_131 ho
  · exact exists_132 ho
  · exact exists_133 ho
  · exact exists_134 ho
  · exact exists_135 ho
  · exact exists_136 ho
  · exact exists_137 ho
  · exact exists_138 ho
  · exact exists_139 ho
  · exact exists_140 ho
  · exact exists_141 ho
  · exact exists_142 ho
  · exact exists_143 ho
  · exact exists_144 ho
  · exact exists_145 ho
private theorem exists_block_146_155 (n : ℕ) (hlo : 146 ≤ n) (hhi : n ≤ 155) (ho : n % 2 = 1) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = n := by
  interval_cases n
  · exact exists_146 ho
  · exact exists_147 ho
  · exact exists_148 ho
  · exact exists_149 ho
  · exact exists_150 ho
  · exact exists_151 ho
  · exact exists_152 ho
  · exact exists_153 ho
  · exact exists_154 ho
  · exact exists_155 ho

private theorem exists_of_range (n : ℕ) (hn : 5 < n) (hN : n ≤ 155) (ho : n % 2 = 1) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = n := by
  rcases Nat.lt_or_ge n 26 with h26 | h26
  · exact exists_block_6_25 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h26) ho
  rcases Nat.lt_or_ge n 46 with h46 | h46
  · exact exists_block_26_45 n h26 (Nat.lt_succ_iff.mp h46) ho
  rcases Nat.lt_or_ge n 66 with h66 | h66
  · exact exists_block_46_65 n h46 (Nat.lt_succ_iff.mp h66) ho
  rcases Nat.lt_or_ge n 86 with h86 | h86
  · exact exists_block_66_85 n h66 (Nat.lt_succ_iff.mp h86) ho
  rcases Nat.lt_or_ge n 106 with h106 | h106
  · exact exists_block_86_105 n h86 (Nat.lt_succ_iff.mp h106) ho
  rcases Nat.lt_or_ge n 126 with h126 | h126
  · exact exists_block_106_125 n h106 (Nat.lt_succ_iff.mp h126) ho
  rcases Nat.lt_or_ge n 146 with h146 | h146
  · exact exists_block_126_145 n h126 (Nat.lt_succ_iff.mp h146) ho
  exact exists_block_146_155 n h146 hN ho

def H1 : Prop :=
  ∀ n : ℕ, 5 < n → n ≤ 155 → n % 2 = 1 → ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = n

def H2 : Prop :=
  ∀ n : ℕ, 155 < n → n % 2 = 1 → ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = n

theorem H1_holds : H1 := by
  intro n hn hN ho
  exact exists_of_range n hn hN ho

theorem main : H1 → H2 → OMA.R_oeis_a059965_R2.H1 := by
  intro h1 h2 n ho hl
  rcases Nat.lt_or_ge 155 n with h | h
  · exact h2 n h ho
  · exact h1 n hl h ho

end OMA.R_oeis_a059965_R2_H1_R1
