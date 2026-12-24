import OMAReductions.R_oeis_a220272_R2
import Mathlib

/-
  Every n with 3 ≤ n ≤ 152: if 3 ∤ n and 2n - 3 is not prime, n = x^2 + y with x, y > 0 and 2xy - 1 prime.
  The leftover is every n > 152.
-/

namespace OMA.R_oeis_a220272_R2_H2_R1

private theorem exists_3 (hm : 3 % 3 ≠ 0) (hq : ¬ (2 * 3 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 3 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_4 (hm : 4 % 3 ≠ 0) (hq : ¬ (2 * 4 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 4 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by norm_num)
private theorem exists_5 (hm : 5 % 3 ≠ 0) (hq : ¬ (2 * 5 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 5 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by norm_num)
private theorem exists_6 (hm : 6 % 3 ≠ 0) (hq : ¬ (2 * 6 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 6 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_7 (hm : 7 % 3 ≠ 0) (hq : ¬ (2 * 7 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 7 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by norm_num)
private theorem exists_8 (hm : 8 % 3 ≠ 0) (hq : ¬ (2 * 8 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 8 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by norm_num)
private theorem exists_9 (hm : 9 % 3 ≠ 0) (hq : ¬ (2 * 9 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 9 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_10 (hm : 10 % 3 ≠ 0) (hq : ¬ (2 * 10 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 10 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by norm_num)
private theorem exists_11 (hm : 11 % 3 ≠ 0) (hq : ¬ (2 * 11 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 11 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by norm_num)
private theorem exists_12 (hm : 12 % 3 ≠ 0) (hq : ¬ (2 * 12 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 12 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_13 (hm : 13 % 3 ≠ 0) (hq : ¬ (2 * 13 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 13 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by norm_num)
private theorem exists_14 (hm : 14 % 3 ≠ 0) (hq : ¬ (2 * 14 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 14 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_15 (hm : 15 % 3 ≠ 0) (hq : ¬ (2 * 15 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 15 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_16 (hm : 16 % 3 ≠ 0) (hq : ¬ (2 * 16 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 16 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by norm_num)
private theorem exists_17 (hm : 17 % 3 ≠ 0) (hq : ¬ (2 * 17 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 17 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by norm_num)
private theorem exists_18 (hm : 18 % 3 ≠ 0) (hq : ¬ (2 * 18 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 18 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_19 (hm : 19 % 3 ≠ 0) (hq : ¬ (2 * 19 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 19 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 15, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20 (hm : 20 % 3 ≠ 0) (hq : ¬ (2 * 20 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 20 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by norm_num)
private theorem exists_21 (hm : 21 % 3 ≠ 0) (hq : ¬ (2 * 21 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 21 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_22 (hm : 22 % 3 ≠ 0) (hq : ¬ (2 * 22 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 22 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by norm_num)
private theorem exists_23 (hm : 23 % 3 ≠ 0) (hq : ¬ (2 * 23 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 23 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by norm_num)
private theorem exists_24 (hm : 24 % 3 ≠ 0) (hq : ¬ (2 * 24 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 24 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_25 (hm : 25 % 3 ≠ 0) (hq : ¬ (2 * 25 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 25 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by norm_num)
private theorem exists_26 (hm : 26 % 3 ≠ 0) (hq : ¬ (2 * 26 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 26 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_27 (hm : 27 % 3 ≠ 0) (hq : ¬ (2 * 27 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 27 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_28 (hm : 28 % 3 ≠ 0) (hq : ¬ (2 * 28 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 28 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by norm_num)
private theorem exists_29 (hm : 29 % 3 ≠ 0) (hq : ¬ (2 * 29 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 29 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨4, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_30 (hm : 30 % 3 ≠ 0) (hq : ¬ (2 * 30 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 30 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_31 (hm : 31 % 3 ≠ 0) (hq : ¬ (2 * 31 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 31 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by norm_num)
private theorem exists_32 (hm : 32 % 3 ≠ 0) (hq : ¬ (2 * 32 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 32 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by norm_num)
private theorem exists_33 (hm : 33 % 3 ≠ 0) (hq : ¬ (2 * 33 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 33 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_34 (hm : 34 % 3 ≠ 0) (hq : ¬ (2 * 34 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 34 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 25, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_35 (hm : 35 % 3 ≠ 0) (hq : ¬ (2 * 35 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 35 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by norm_num)
private theorem exists_36 (hm : 36 % 3 ≠ 0) (hq : ¬ (2 * 36 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 36 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_37 (hm : 37 % 3 ≠ 0) (hq : ¬ (2 * 37 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 37 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by norm_num)
private theorem exists_38 (hm : 38 % 3 ≠ 0) (hq : ¬ (2 * 38 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 38 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by norm_num)
private theorem exists_39 (hm : 39 % 3 ≠ 0) (hq : ¬ (2 * 39 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 39 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_40 (hm : 40 % 3 ≠ 0) (hq : ¬ (2 * 40 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 40 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨4, 24, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_41 (hm : 41 % 3 ≠ 0) (hq : ¬ (2 * 41 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 41 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by norm_num)
private theorem exists_42 (hm : 42 % 3 ≠ 0) (hq : ¬ (2 * 42 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 42 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_43 (hm : 43 % 3 ≠ 0) (hq : ¬ (2 * 43 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 43 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by norm_num)
private theorem exists_44 (hm : 44 % 3 ≠ 0) (hq : ¬ (2 * 44 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 44 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨4, 28, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_45 (hm : 45 % 3 ≠ 0) (hq : ¬ (2 * 45 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 45 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_46 (hm : 46 % 3 ≠ 0) (hq : ¬ (2 * 46 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 46 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by norm_num)
private theorem exists_47 (hm : 47 % 3 ≠ 0) (hq : ¬ (2 * 47 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 47 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 38, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48 (hm : 48 % 3 ≠ 0) (hq : ¬ (2 * 48 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 48 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_49 (hm : 49 % 3 ≠ 0) (hq : ¬ (2 * 49 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 49 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 45, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50 (hm : 50 % 3 ≠ 0) (hq : ¬ (2 * 50 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 50 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by norm_num)
private theorem exists_51 (hm : 51 % 3 ≠ 0) (hq : ¬ (2 * 51 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 51 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_52 (hm : 52 % 3 ≠ 0) (hq : ¬ (2 * 52 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 52 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by norm_num)
private theorem exists_53 (hm : 53 % 3 ≠ 0) (hq : ¬ (2 * 53 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 53 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by norm_num)
private theorem exists_54 (hm : 54 % 3 ≠ 0) (hq : ¬ (2 * 54 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 54 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_55 (hm : 55 % 3 ≠ 0) (hq : ¬ (2 * 55 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 55 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by norm_num)
private theorem exists_56 (hm : 56 % 3 ≠ 0) (hq : ¬ (2 * 56 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 56 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by norm_num)
private theorem exists_57 (hm : 57 % 3 ≠ 0) (hq : ¬ (2 * 57 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 57 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_58 (hm : 58 % 3 ≠ 0) (hq : ¬ (2 * 58 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 58 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by norm_num)
private theorem exists_59 (hm : 59 % 3 ≠ 0) (hq : ¬ (2 * 59 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 59 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨7, 10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_60 (hm : 60 % 3 ≠ 0) (hq : ¬ (2 * 60 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 60 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_61 (hm : 61 % 3 ≠ 0) (hq : ¬ (2 * 61 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 61 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 57, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_62 (hm : 62 % 3 ≠ 0) (hq : ¬ (2 * 62 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 62 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 53, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_63 (hm : 63 % 3 ≠ 0) (hq : ¬ (2 * 63 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 63 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_64 (hm : 64 % 3 ≠ 0) (hq : ¬ (2 * 64 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 64 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 60, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65 (hm : 65 % 3 ≠ 0) (hq : ¬ (2 * 65 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 65 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by norm_num)
private theorem exists_66 (hm : 66 % 3 ≠ 0) (hq : ¬ (2 * 66 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 66 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_67 (hm : 67 % 3 ≠ 0) (hq : ¬ (2 * 67 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 67 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by norm_num)
private theorem exists_68 (hm : 68 % 3 ≠ 0) (hq : ¬ (2 * 68 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 68 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 59, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_69 (hm : 69 % 3 ≠ 0) (hq : ¬ (2 * 69 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 69 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_70 (hm : 70 % 3 ≠ 0) (hq : ¬ (2 * 70 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 70 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by norm_num)
private theorem exists_71 (hm : 71 % 3 ≠ 0) (hq : ¬ (2 * 71 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 71 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by norm_num)
private theorem exists_72 (hm : 72 % 3 ≠ 0) (hq : ¬ (2 * 72 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 72 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_73 (hm : 73 % 3 ≠ 0) (hq : ¬ (2 * 73 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 73 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 64, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_74 (hm : 74 % 3 ≠ 0) (hq : ¬ (2 * 74 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 74 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 65, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_75 (hm : 75 % 3 ≠ 0) (hq : ¬ (2 * 75 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 75 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_76 (hm : 76 % 3 ≠ 0) (hq : ¬ (2 * 76 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 76 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by norm_num)
private theorem exists_77 (hm : 77 % 3 ≠ 0) (hq : ¬ (2 * 77 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 77 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by norm_num)
private theorem exists_78 (hm : 78 % 3 ≠ 0) (hq : ¬ (2 * 78 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 78 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_79 (hm : 79 % 3 ≠ 0) (hq : ¬ (2 * 79 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 79 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 70, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80 (hm : 80 % 3 ≠ 0) (hq : ¬ (2 * 80 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 80 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by norm_num)
private theorem exists_81 (hm : 81 % 3 ≠ 0) (hq : ¬ (2 * 81 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 81 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_82 (hm : 82 % 3 ≠ 0) (hq : ¬ (2 * 82 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 82 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 78, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_83 (hm : 83 % 3 ≠ 0) (hq : ¬ (2 * 83 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 83 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by norm_num)
private theorem exists_84 (hm : 84 % 3 ≠ 0) (hq : ¬ (2 * 84 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 84 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_85 (hm : 85 % 3 ≠ 0) (hq : ¬ (2 * 85 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 85 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by norm_num)
private theorem exists_86 (hm : 86 % 3 ≠ 0) (hq : ¬ (2 * 86 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 86 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 77, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_87 (hm : 87 % 3 ≠ 0) (hq : ¬ (2 * 87 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 87 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_88 (hm : 88 % 3 ≠ 0) (hq : ¬ (2 * 88 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 88 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by norm_num)
private theorem exists_89 (hm : 89 % 3 ≠ 0) (hq : ¬ (2 * 89 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 89 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 80, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_90 (hm : 90 % 3 ≠ 0) (hq : ¬ (2 * 90 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 90 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_91 (hm : 91 % 3 ≠ 0) (hq : ¬ (2 * 91 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 91 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by norm_num)
private theorem exists_92 (hm : 92 % 3 ≠ 0) (hq : ¬ (2 * 92 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 92 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by norm_num)
private theorem exists_93 (hm : 93 % 3 ≠ 0) (hq : ¬ (2 * 93 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 93 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_94 (hm : 94 % 3 ≠ 0) (hq : ¬ (2 * 94 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 94 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 90, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_95 (hm : 95 % 3 ≠ 0) (hq : ¬ (2 * 95 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 95 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨4, 79, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_96 (hm : 96 % 3 ≠ 0) (hq : ¬ (2 * 96 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 96 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_97 (hm : 97 % 3 ≠ 0) (hq : ¬ (2 * 97 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 97 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by norm_num)
private theorem exists_98 (hm : 98 % 3 ≠ 0) (hq : ¬ (2 * 98 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 98 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by norm_num)
private theorem exists_99 (hm : 99 % 3 ≠ 0) (hq : ¬ (2 * 99 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 99 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_100 (hm : 100 % 3 ≠ 0) (hq : ¬ (2 * 100 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 100 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by norm_num)
private theorem exists_101 (hm : 101 % 3 ≠ 0) (hq : ¬ (2 * 101 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 101 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by norm_num)
private theorem exists_102 (hm : 102 % 3 ≠ 0) (hq : ¬ (2 * 102 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 102 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_103 (hm : 103 % 3 ≠ 0) (hq : ¬ (2 * 103 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 103 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 94, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_104 (hm : 104 % 3 ≠ 0) (hq : ¬ (2 * 104 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 104 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 95, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_105 (hm : 105 % 3 ≠ 0) (hq : ¬ (2 * 105 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 105 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_106 (hm : 106 % 3 ≠ 0) (hq : ¬ (2 * 106 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 106 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨4, 90, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_107 (hm : 107 % 3 ≠ 0) (hq : ¬ (2 * 107 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 107 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by norm_num)
private theorem exists_108 (hm : 108 % 3 ≠ 0) (hq : ¬ (2 * 108 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 108 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_109 (hm : 109 % 3 ≠ 0) (hq : ¬ (2 * 109 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 109 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 105, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_110 (hm : 110 % 3 ≠ 0) (hq : ¬ (2 * 110 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 110 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨4, 94, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_111 (hm : 111 % 3 ≠ 0) (hq : ¬ (2 * 111 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 111 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_112 (hm : 112 % 3 ≠ 0) (hq : ¬ (2 * 112 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 112 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 108, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_113 (hm : 113 % 3 ≠ 0) (hq : ¬ (2 * 113 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 113 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by norm_num)
private theorem exists_114 (hm : 114 % 3 ≠ 0) (hq : ¬ (2 * 114 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 114 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_115 (hm : 115 % 3 ≠ 0) (hq : ¬ (2 * 115 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 115 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by norm_num)
private theorem exists_116 (hm : 116 % 3 ≠ 0) (hq : ¬ (2 * 116 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 116 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by norm_num)
private theorem exists_117 (hm : 117 % 3 ≠ 0) (hq : ¬ (2 * 117 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 117 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_118 (hm : 118 % 3 ≠ 0) (hq : ¬ (2 * 118 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 118 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by norm_num)
private theorem exists_119 (hm : 119 % 3 ≠ 0) (hq : ¬ (2 * 119 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 119 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 110, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_120 (hm : 120 % 3 ≠ 0) (hq : ¬ (2 * 120 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 120 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_121 (hm : 121 % 3 ≠ 0) (hq : ¬ (2 * 121 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 121 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by norm_num)
private theorem exists_122 (hm : 122 % 3 ≠ 0) (hq : ¬ (2 * 122 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 122 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by norm_num)
private theorem exists_123 (hm : 123 % 3 ≠ 0) (hq : ¬ (2 * 123 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 123 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_124 (hm : 124 % 3 ≠ 0) (hq : ¬ (2 * 124 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 124 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 120, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_125 (hm : 125 % 3 ≠ 0) (hq : ¬ (2 * 125 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 125 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨7, 76, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_126 (hm : 126 % 3 ≠ 0) (hq : ¬ (2 * 126 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 126 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_127 (hm : 127 % 3 ≠ 0) (hq : ¬ (2 * 127 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 127 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by norm_num)
private theorem exists_128 (hm : 128 % 3 ≠ 0) (hq : ¬ (2 * 128 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 128 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨6, 92, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_129 (hm : 129 % 3 ≠ 0) (hq : ¬ (2 * 129 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 129 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_130 (hm : 130 % 3 ≠ 0) (hq : ¬ (2 * 130 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 130 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by norm_num)
private theorem exists_131 (hm : 131 % 3 ≠ 0) (hq : ¬ (2 * 131 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 131 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨4, 115, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_132 (hm : 132 % 3 ≠ 0) (hq : ¬ (2 * 132 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 132 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_133 (hm : 133 % 3 ≠ 0) (hq : ¬ (2 * 133 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 133 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by norm_num)
private theorem exists_134 (hm : 134 % 3 ≠ 0) (hq : ¬ (2 * 134 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 134 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨9, 53, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_135 (hm : 135 % 3 ≠ 0) (hq : ¬ (2 * 135 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 135 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_136 (hm : 136 % 3 ≠ 0) (hq : ¬ (2 * 136 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 136 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by norm_num)
private theorem exists_137 (hm : 137 % 3 ≠ 0) (hq : ¬ (2 * 137 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 137 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by norm_num)
private theorem exists_138 (hm : 138 % 3 ≠ 0) (hq : ¬ (2 * 138 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 138 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_139 (hm : 139 % 3 ≠ 0) (hq : ¬ (2 * 139 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 139 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨4, 123, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_140 (hm : 140 % 3 ≠ 0) (hq : ¬ (2 * 140 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 140 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by norm_num)
private theorem exists_141 (hm : 141 % 3 ≠ 0) (hq : ¬ (2 * 141 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 141 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_142 (hm : 142 % 3 ≠ 0) (hq : ¬ (2 * 142 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 142 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by norm_num)
private theorem exists_143 (hm : 143 % 3 ≠ 0) (hq : ¬ (2 * 143 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 143 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by norm_num)
private theorem exists_144 (hm : 144 % 3 ≠ 0) (hq : ¬ (2 * 144 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 144 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_145 (hm : 145 % 3 ≠ 0) (hq : ¬ (2 * 145 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 145 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 141, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_146 (hm : 146 % 3 ≠ 0) (hq : ¬ (2 * 146 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 146 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 137, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_147 (hm : 147 % 3 ≠ 0) (hq : ¬ (2 * 147 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 147 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_148 (hm : 148 % 3 ≠ 0) (hq : ¬ (2 * 148 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 148 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hq (by norm_num)
private theorem exists_149 (hm : 149 % 3 ≠ 0) (hq : ¬ (2 * 149 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 149 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 140, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_150 (hm : 150 % 3 ≠ 0) (hq : ¬ (2 * 150 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 150 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  absurd hm (by decide)
private theorem exists_151 (hm : 151 % 3 ≠ 0) (hq : ¬ (2 * 151 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 151 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 147, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_152 (hm : 152 % 3 ≠ 0) (hq : ¬ (2 * 152 - 3).Prime) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 152 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 143, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_3_22 (n : ℕ) (hlo : 3 ≤ n) (hhi : n ≤ 22) (hm : n % 3 ≠ 0) (hq : ¬ (2 * n - 3).Prime) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  interval_cases n
  · exact exists_3 hm hq
  · exact exists_4 hm hq
  · exact exists_5 hm hq
  · exact exists_6 hm hq
  · exact exists_7 hm hq
  · exact exists_8 hm hq
  · exact exists_9 hm hq
  · exact exists_10 hm hq
  · exact exists_11 hm hq
  · exact exists_12 hm hq
  · exact exists_13 hm hq
  · exact exists_14 hm hq
  · exact exists_15 hm hq
  · exact exists_16 hm hq
  · exact exists_17 hm hq
  · exact exists_18 hm hq
  · exact exists_19 hm hq
  · exact exists_20 hm hq
  · exact exists_21 hm hq
  · exact exists_22 hm hq
private theorem exists_block_23_42 (n : ℕ) (hlo : 23 ≤ n) (hhi : n ≤ 42) (hm : n % 3 ≠ 0) (hq : ¬ (2 * n - 3).Prime) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  interval_cases n
  · exact exists_23 hm hq
  · exact exists_24 hm hq
  · exact exists_25 hm hq
  · exact exists_26 hm hq
  · exact exists_27 hm hq
  · exact exists_28 hm hq
  · exact exists_29 hm hq
  · exact exists_30 hm hq
  · exact exists_31 hm hq
  · exact exists_32 hm hq
  · exact exists_33 hm hq
  · exact exists_34 hm hq
  · exact exists_35 hm hq
  · exact exists_36 hm hq
  · exact exists_37 hm hq
  · exact exists_38 hm hq
  · exact exists_39 hm hq
  · exact exists_40 hm hq
  · exact exists_41 hm hq
  · exact exists_42 hm hq
private theorem exists_block_43_62 (n : ℕ) (hlo : 43 ≤ n) (hhi : n ≤ 62) (hm : n % 3 ≠ 0) (hq : ¬ (2 * n - 3).Prime) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  interval_cases n
  · exact exists_43 hm hq
  · exact exists_44 hm hq
  · exact exists_45 hm hq
  · exact exists_46 hm hq
  · exact exists_47 hm hq
  · exact exists_48 hm hq
  · exact exists_49 hm hq
  · exact exists_50 hm hq
  · exact exists_51 hm hq
  · exact exists_52 hm hq
  · exact exists_53 hm hq
  · exact exists_54 hm hq
  · exact exists_55 hm hq
  · exact exists_56 hm hq
  · exact exists_57 hm hq
  · exact exists_58 hm hq
  · exact exists_59 hm hq
  · exact exists_60 hm hq
  · exact exists_61 hm hq
  · exact exists_62 hm hq
private theorem exists_block_63_82 (n : ℕ) (hlo : 63 ≤ n) (hhi : n ≤ 82) (hm : n % 3 ≠ 0) (hq : ¬ (2 * n - 3).Prime) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  interval_cases n
  · exact exists_63 hm hq
  · exact exists_64 hm hq
  · exact exists_65 hm hq
  · exact exists_66 hm hq
  · exact exists_67 hm hq
  · exact exists_68 hm hq
  · exact exists_69 hm hq
  · exact exists_70 hm hq
  · exact exists_71 hm hq
  · exact exists_72 hm hq
  · exact exists_73 hm hq
  · exact exists_74 hm hq
  · exact exists_75 hm hq
  · exact exists_76 hm hq
  · exact exists_77 hm hq
  · exact exists_78 hm hq
  · exact exists_79 hm hq
  · exact exists_80 hm hq
  · exact exists_81 hm hq
  · exact exists_82 hm hq
private theorem exists_block_83_102 (n : ℕ) (hlo : 83 ≤ n) (hhi : n ≤ 102) (hm : n % 3 ≠ 0) (hq : ¬ (2 * n - 3).Prime) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  interval_cases n
  · exact exists_83 hm hq
  · exact exists_84 hm hq
  · exact exists_85 hm hq
  · exact exists_86 hm hq
  · exact exists_87 hm hq
  · exact exists_88 hm hq
  · exact exists_89 hm hq
  · exact exists_90 hm hq
  · exact exists_91 hm hq
  · exact exists_92 hm hq
  · exact exists_93 hm hq
  · exact exists_94 hm hq
  · exact exists_95 hm hq
  · exact exists_96 hm hq
  · exact exists_97 hm hq
  · exact exists_98 hm hq
  · exact exists_99 hm hq
  · exact exists_100 hm hq
  · exact exists_101 hm hq
  · exact exists_102 hm hq
private theorem exists_block_103_122 (n : ℕ) (hlo : 103 ≤ n) (hhi : n ≤ 122) (hm : n % 3 ≠ 0) (hq : ¬ (2 * n - 3).Prime) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  interval_cases n
  · exact exists_103 hm hq
  · exact exists_104 hm hq
  · exact exists_105 hm hq
  · exact exists_106 hm hq
  · exact exists_107 hm hq
  · exact exists_108 hm hq
  · exact exists_109 hm hq
  · exact exists_110 hm hq
  · exact exists_111 hm hq
  · exact exists_112 hm hq
  · exact exists_113 hm hq
  · exact exists_114 hm hq
  · exact exists_115 hm hq
  · exact exists_116 hm hq
  · exact exists_117 hm hq
  · exact exists_118 hm hq
  · exact exists_119 hm hq
  · exact exists_120 hm hq
  · exact exists_121 hm hq
  · exact exists_122 hm hq
private theorem exists_block_123_142 (n : ℕ) (hlo : 123 ≤ n) (hhi : n ≤ 142) (hm : n % 3 ≠ 0) (hq : ¬ (2 * n - 3).Prime) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  interval_cases n
  · exact exists_123 hm hq
  · exact exists_124 hm hq
  · exact exists_125 hm hq
  · exact exists_126 hm hq
  · exact exists_127 hm hq
  · exact exists_128 hm hq
  · exact exists_129 hm hq
  · exact exists_130 hm hq
  · exact exists_131 hm hq
  · exact exists_132 hm hq
  · exact exists_133 hm hq
  · exact exists_134 hm hq
  · exact exists_135 hm hq
  · exact exists_136 hm hq
  · exact exists_137 hm hq
  · exact exists_138 hm hq
  · exact exists_139 hm hq
  · exact exists_140 hm hq
  · exact exists_141 hm hq
  · exact exists_142 hm hq
private theorem exists_block_143_152 (n : ℕ) (hlo : 143 ≤ n) (hhi : n ≤ 152) (hm : n % 3 ≠ 0) (hq : ¬ (2 * n - 3).Prime) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  interval_cases n
  · exact exists_143 hm hq
  · exact exists_144 hm hq
  · exact exists_145 hm hq
  · exact exists_146 hm hq
  · exact exists_147 hm hq
  · exact exists_148 hm hq
  · exact exists_149 hm hq
  · exact exists_150 hm hq
  · exact exists_151 hm hq
  · exact exists_152 hm hq

private theorem exists_of_range (n : ℕ) (hn : 2 < n) (hN : n ≤ 152) (hm : n % 3 ≠ 0) (hq : ¬ (2 * n - 3).Prime) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  rcases Nat.lt_or_ge n 23 with h23 | h23
  · exact exists_block_3_22 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h23) hm hq
  rcases Nat.lt_or_ge n 43 with h43 | h43
  · exact exists_block_23_42 n h23 (Nat.lt_succ_iff.mp h43) hm hq
  rcases Nat.lt_or_ge n 63 with h63 | h63
  · exact exists_block_43_62 n h43 (Nat.lt_succ_iff.mp h63) hm hq
  rcases Nat.lt_or_ge n 83 with h83 | h83
  · exact exists_block_63_82 n h63 (Nat.lt_succ_iff.mp h83) hm hq
  rcases Nat.lt_or_ge n 103 with h103 | h103
  · exact exists_block_83_102 n h83 (Nat.lt_succ_iff.mp h103) hm hq
  rcases Nat.lt_or_ge n 123 with h123 | h123
  · exact exists_block_103_122 n h103 (Nat.lt_succ_iff.mp h123) hm hq
  rcases Nat.lt_or_ge n 143 with h143 | h143
  · exact exists_block_123_142 n h123 (Nat.lt_succ_iff.mp h143) hm hq
  exact exists_block_143_152 n h143 hN hm hq

def H1 : Prop :=
  ∀ n : ℕ, 2 < n → n ≤ 152 → n % 3 ≠ 0 → ¬ (2 * n - 3).Prime → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x ^ 2 + y ∧ (2 * x * y - 1).Prime

def H2 : Prop :=
  ∀ n : ℕ, 152 < n → n % 3 ≠ 0 → ¬ (2 * n - 3).Prime → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x ^ 2 + y ∧ (2 * x * y - 1).Prime

theorem H1_holds : H1 := by
  intro n hn hN hm hq
  exact exists_of_range n hn hN hm hq

theorem main : H1 → H2 → OMA.R_oeis_a220272_R2.H2 := by
  intro h1 h2 n hl hm hq
  rcases Nat.lt_or_ge 152 n with h | h
  · exact h2 n h hm hq
  · exact h1 n hl h hm hq

end OMA.R_oeis_a220272_R2_H2_R1
