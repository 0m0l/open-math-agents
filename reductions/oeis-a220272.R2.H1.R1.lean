import OMAReductions.R_oeis_a220272_R2
import Mathlib

/-
  Every n with 4 ≤ n ≤ 153: if 3 ∣ n, n = x^2 + y with x, y > 0 and 2xy - 1 prime.
  The leftover is every n > 153.
-/

namespace OMA.R_oeis_a220272_R2_H1_R1

private theorem exists_4 (hm : 4 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 4 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_5 (hm : 5 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 5 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_6 (hm : 6 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 6 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_7 (hm : 7 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 7 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_8 (hm : 8 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 8 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_9 (hm : 9 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 9 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10 (hm : 10 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 10 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_11 (hm : 11 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 11 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_12 (hm : 12 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 12 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_13 (hm : 13 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 13 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_14 (hm : 14 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 14 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_15 (hm : 15 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 15 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16 (hm : 16 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 16 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_17 (hm : 17 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 17 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_18 (hm : 18 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 18 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_19 (hm : 19 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 19 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_20 (hm : 20 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 20 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_21 (hm : 21 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 21 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_22 (hm : 22 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 22 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_23 (hm : 23 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 23 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_24 (hm : 24 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 24 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 20, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_25 (hm : 25 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 25 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_26 (hm : 26 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 26 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_27 (hm : 27 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 27 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 18, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_28 (hm : 28 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 28 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_29 (hm : 29 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 29 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_30 (hm : 30 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 30 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 26, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_31 (hm : 31 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 31 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_32 (hm : 32 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 32 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_33 (hm : 33 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 33 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨5, 8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_34 (hm : 34 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 34 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_35 (hm : 35 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 35 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_36 (hm : 36 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 36 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 32, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_37 (hm : 37 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 37 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_38 (hm : 38 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 38 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_39 (hm : 39 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 39 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 35, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40 (hm : 40 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 40 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_41 (hm : 41 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 41 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_42 (hm : 42 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 42 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 38, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_43 (hm : 43 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 43 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_44 (hm : 44 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 44 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_45 (hm : 45 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 45 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 41, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_46 (hm : 46 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 46 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_47 (hm : 47 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 47 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_48 (hm : 48 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 48 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 39, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_49 (hm : 49 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 49 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_50 (hm : 50 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 50 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_51 (hm : 51 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 51 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 42, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_52 (hm : 52 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 52 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_53 (hm : 53 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 53 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_54 (hm : 54 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 54 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 50, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_55 (hm : 55 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 55 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_56 (hm : 56 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 56 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_57 (hm : 57 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 57 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 53, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_58 (hm : 58 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 58 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_59 (hm : 59 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 59 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_60 (hm : 60 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 60 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 56, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_61 (hm : 61 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 61 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_62 (hm : 62 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 62 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_63 (hm : 63 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 63 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨5, 38, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_64 (hm : 64 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 64 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_65 (hm : 65 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 65 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_66 (hm : 66 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 66 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨5, 41, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_67 (hm : 67 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 67 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_68 (hm : 68 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 68 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_69 (hm : 69 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 69 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 60, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_70 (hm : 70 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 70 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_71 (hm : 71 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 71 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_72 (hm : 72 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 72 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 68, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_73 (hm : 73 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 73 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_74 (hm : 74 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 74 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_75 (hm : 75 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 75 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 71, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_76 (hm : 76 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 76 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_77 (hm : 77 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 77 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_78 (hm : 78 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 78 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨6, 42, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_79 (hm : 79 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 79 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_80 (hm : 80 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 80 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_81 (hm : 81 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 81 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 77, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_82 (hm : 82 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 82 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_83 (hm : 83 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 83 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_84 (hm : 84 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 84 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 75, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_85 (hm : 85 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 85 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_86 (hm : 86 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 86 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_87 (hm : 87 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 87 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 83, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_88 (hm : 88 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 88 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_89 (hm : 89 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 89 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_90 (hm : 90 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 90 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨6, 54, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_91 (hm : 91 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 91 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_92 (hm : 92 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 92 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_93 (hm : 93 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 93 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 84, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_94 (hm : 94 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 94 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_95 (hm : 95 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 95 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_96 (hm : 96 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 96 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 92, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_97 (hm : 97 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 97 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_98 (hm : 98 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 98 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_99 (hm : 99 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 99 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 95, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100 (hm : 100 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 100 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_101 (hm : 101 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 101 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_102 (hm : 102 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 102 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 93, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_103 (hm : 103 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 103 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_104 (hm : 104 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 104 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_105 (hm : 105 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 105 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨6, 69, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_106 (hm : 106 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 106 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_107 (hm : 107 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 107 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_108 (hm : 108 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 108 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 99, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_109 (hm : 109 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 109 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_110 (hm : 110 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 110 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_111 (hm : 111 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 111 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨5, 86, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_112 (hm : 112 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 112 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_113 (hm : 113 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 113 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_114 (hm : 114 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 114 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 110, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_115 (hm : 115 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 115 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_116 (hm : 116 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 116 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_117 (hm : 117 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 117 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 108, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_118 (hm : 118 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 118 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_119 (hm : 119 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 119 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_120 (hm : 120 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 120 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 116, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_121 (hm : 121 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 121 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_122 (hm : 122 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 122 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_123 (hm : 123 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 123 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 114, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_124 (hm : 124 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 124 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_125 (hm : 125 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 125 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_126 (hm : 126 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 126 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 122, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_127 (hm : 127 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 127 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_128 (hm : 128 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 128 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_129 (hm : 129 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 129 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 125, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_130 (hm : 130 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 130 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_131 (hm : 131 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 131 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_132 (hm : 132 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 132 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨5, 107, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_133 (hm : 133 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 133 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_134 (hm : 134 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 134 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_135 (hm : 135 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 135 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 131, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_136 (hm : 136 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 136 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_137 (hm : 137 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 137 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_138 (hm : 138 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 138 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 129, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_139 (hm : 139 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 139 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_140 (hm : 140 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 140 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_141 (hm : 141 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 141 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 137, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_142 (hm : 142 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 142 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_143 (hm : 143 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 143 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_144 (hm : 144 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 144 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 135, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_145 (hm : 145 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 145 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_146 (hm : 146 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 146 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_147 (hm : 147 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 147 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 143, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_148 (hm : 148 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 148 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_149 (hm : 149 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 149 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_150 (hm : 150 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 150 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨5, 125, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_151 (hm : 151 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 151 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_152 (hm : 152 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 152 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_153 (hm : 153 % 3 = 0) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 153 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 144, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_4_23 (n : ℕ) (hlo : 4 ≤ n) (hhi : n ≤ 23) (hm : n % 3 = 0) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  interval_cases n
  · exact exists_4 hm
  · exact exists_5 hm
  · exact exists_6 hm
  · exact exists_7 hm
  · exact exists_8 hm
  · exact exists_9 hm
  · exact exists_10 hm
  · exact exists_11 hm
  · exact exists_12 hm
  · exact exists_13 hm
  · exact exists_14 hm
  · exact exists_15 hm
  · exact exists_16 hm
  · exact exists_17 hm
  · exact exists_18 hm
  · exact exists_19 hm
  · exact exists_20 hm
  · exact exists_21 hm
  · exact exists_22 hm
  · exact exists_23 hm
private theorem exists_block_24_43 (n : ℕ) (hlo : 24 ≤ n) (hhi : n ≤ 43) (hm : n % 3 = 0) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  interval_cases n
  · exact exists_24 hm
  · exact exists_25 hm
  · exact exists_26 hm
  · exact exists_27 hm
  · exact exists_28 hm
  · exact exists_29 hm
  · exact exists_30 hm
  · exact exists_31 hm
  · exact exists_32 hm
  · exact exists_33 hm
  · exact exists_34 hm
  · exact exists_35 hm
  · exact exists_36 hm
  · exact exists_37 hm
  · exact exists_38 hm
  · exact exists_39 hm
  · exact exists_40 hm
  · exact exists_41 hm
  · exact exists_42 hm
  · exact exists_43 hm
private theorem exists_block_44_63 (n : ℕ) (hlo : 44 ≤ n) (hhi : n ≤ 63) (hm : n % 3 = 0) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  interval_cases n
  · exact exists_44 hm
  · exact exists_45 hm
  · exact exists_46 hm
  · exact exists_47 hm
  · exact exists_48 hm
  · exact exists_49 hm
  · exact exists_50 hm
  · exact exists_51 hm
  · exact exists_52 hm
  · exact exists_53 hm
  · exact exists_54 hm
  · exact exists_55 hm
  · exact exists_56 hm
  · exact exists_57 hm
  · exact exists_58 hm
  · exact exists_59 hm
  · exact exists_60 hm
  · exact exists_61 hm
  · exact exists_62 hm
  · exact exists_63 hm
private theorem exists_block_64_83 (n : ℕ) (hlo : 64 ≤ n) (hhi : n ≤ 83) (hm : n % 3 = 0) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  interval_cases n
  · exact exists_64 hm
  · exact exists_65 hm
  · exact exists_66 hm
  · exact exists_67 hm
  · exact exists_68 hm
  · exact exists_69 hm
  · exact exists_70 hm
  · exact exists_71 hm
  · exact exists_72 hm
  · exact exists_73 hm
  · exact exists_74 hm
  · exact exists_75 hm
  · exact exists_76 hm
  · exact exists_77 hm
  · exact exists_78 hm
  · exact exists_79 hm
  · exact exists_80 hm
  · exact exists_81 hm
  · exact exists_82 hm
  · exact exists_83 hm
private theorem exists_block_84_103 (n : ℕ) (hlo : 84 ≤ n) (hhi : n ≤ 103) (hm : n % 3 = 0) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  interval_cases n
  · exact exists_84 hm
  · exact exists_85 hm
  · exact exists_86 hm
  · exact exists_87 hm
  · exact exists_88 hm
  · exact exists_89 hm
  · exact exists_90 hm
  · exact exists_91 hm
  · exact exists_92 hm
  · exact exists_93 hm
  · exact exists_94 hm
  · exact exists_95 hm
  · exact exists_96 hm
  · exact exists_97 hm
  · exact exists_98 hm
  · exact exists_99 hm
  · exact exists_100 hm
  · exact exists_101 hm
  · exact exists_102 hm
  · exact exists_103 hm
private theorem exists_block_104_123 (n : ℕ) (hlo : 104 ≤ n) (hhi : n ≤ 123) (hm : n % 3 = 0) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  interval_cases n
  · exact exists_104 hm
  · exact exists_105 hm
  · exact exists_106 hm
  · exact exists_107 hm
  · exact exists_108 hm
  · exact exists_109 hm
  · exact exists_110 hm
  · exact exists_111 hm
  · exact exists_112 hm
  · exact exists_113 hm
  · exact exists_114 hm
  · exact exists_115 hm
  · exact exists_116 hm
  · exact exists_117 hm
  · exact exists_118 hm
  · exact exists_119 hm
  · exact exists_120 hm
  · exact exists_121 hm
  · exact exists_122 hm
  · exact exists_123 hm
private theorem exists_block_124_143 (n : ℕ) (hlo : 124 ≤ n) (hhi : n ≤ 143) (hm : n % 3 = 0) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  interval_cases n
  · exact exists_124 hm
  · exact exists_125 hm
  · exact exists_126 hm
  · exact exists_127 hm
  · exact exists_128 hm
  · exact exists_129 hm
  · exact exists_130 hm
  · exact exists_131 hm
  · exact exists_132 hm
  · exact exists_133 hm
  · exact exists_134 hm
  · exact exists_135 hm
  · exact exists_136 hm
  · exact exists_137 hm
  · exact exists_138 hm
  · exact exists_139 hm
  · exact exists_140 hm
  · exact exists_141 hm
  · exact exists_142 hm
  · exact exists_143 hm
private theorem exists_block_144_153 (n : ℕ) (hlo : 144 ≤ n) (hhi : n ≤ 153) (hm : n % 3 = 0) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  interval_cases n
  · exact exists_144 hm
  · exact exists_145 hm
  · exact exists_146 hm
  · exact exists_147 hm
  · exact exists_148 hm
  · exact exists_149 hm
  · exact exists_150 hm
  · exact exists_151 hm
  · exact exists_152 hm
  · exact exists_153 hm

private theorem exists_of_range (n : ℕ) (hn : 3 < n) (hN : n ≤ 153) (hm : n % 3 = 0) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  rcases Nat.lt_or_ge n 24 with h24 | h24
  · exact exists_block_4_23 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h24) hm
  rcases Nat.lt_or_ge n 44 with h44 | h44
  · exact exists_block_24_43 n h24 (Nat.lt_succ_iff.mp h44) hm
  rcases Nat.lt_or_ge n 64 with h64 | h64
  · exact exists_block_44_63 n h44 (Nat.lt_succ_iff.mp h64) hm
  rcases Nat.lt_or_ge n 84 with h84 | h84
  · exact exists_block_64_83 n h64 (Nat.lt_succ_iff.mp h84) hm
  rcases Nat.lt_or_ge n 104 with h104 | h104
  · exact exists_block_84_103 n h84 (Nat.lt_succ_iff.mp h104) hm
  rcases Nat.lt_or_ge n 124 with h124 | h124
  · exact exists_block_104_123 n h104 (Nat.lt_succ_iff.mp h124) hm
  rcases Nat.lt_or_ge n 144 with h144 | h144
  · exact exists_block_124_143 n h124 (Nat.lt_succ_iff.mp h144) hm
  exact exists_block_144_153 n h144 hN hm

def H1 : Prop :=
  ∀ n : ℕ, 3 < n → n ≤ 153 → n % 3 = 0 → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x ^ 2 + y ∧ (2 * x * y - 1).Prime

def H2 : Prop :=
  ∀ n : ℕ, 153 < n → n % 3 = 0 → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x ^ 2 + y ∧ (2 * x * y - 1).Prime

theorem H1_holds : H1 := by
  intro n hn hN hm
  exact exists_of_range n hn hN hm

theorem main : H1 → H2 → OMA.R_oeis_a220272_R2.H1 := by
  intro h1 h2 n hl hm
  rcases Nat.lt_or_ge 153 n with h | h
  · exact h2 n h hm
  · exact h1 n hl h hm

end OMA.R_oeis_a220272_R2_H1_R1
