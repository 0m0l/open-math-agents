import OMAReductions.R_oeis_a192787_R1
import Mathlib

/-
  Every n with 2 ≤ n ≤ 181 satisfies the leftover claim H2 of oeis-a192787.R1, by explicit witnesses.
  The leftover is every n > 181.
-/

namespace OMA.R_oeis_a192787_R1_H2_R1

private theorem exists_2 (hm : 2 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 2 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_3 (hm : 3 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 3 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_4 (hm : 4 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 4 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_5 (hm : 5 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 5 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_6 (hm : 6 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 6 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_7 (hm : 7 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 7 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_8 (hm : 8 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 8 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_9 (hm : 9 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 9 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_10 (hm : 10 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 10 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_11 (hm : 11 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 11 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_12 (hm : 12 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 12 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_13 (hm : 13 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 13 = 1 / a + 1 / b + 1 / c :=
  ⟨4, 18, 468, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_14 (hm : 14 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 14 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_15 (hm : 15 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 15 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_16 (hm : 16 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 16 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_17 (hm : 17 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 17 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_18 (hm : 18 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 18 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_19 (hm : 19 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 19 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_20 (hm : 20 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 20 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_21 (hm : 21 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 21 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_22 (hm : 22 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 22 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_23 (hm : 23 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 23 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_24 (hm : 24 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 24 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_25 (hm : 25 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 25 = 1 / a + 1 / b + 1 / c :=
  ⟨7, 60, 2100, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_26 (hm : 26 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 26 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_27 (hm : 27 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 27 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_28 (hm : 28 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 28 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_29 (hm : 29 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 29 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_30 (hm : 30 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 30 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_31 (hm : 31 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 31 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_32 (hm : 32 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 32 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_33 (hm : 33 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 33 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_34 (hm : 34 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 34 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_35 (hm : 35 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 35 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_36 (hm : 36 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 36 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_37 (hm : 37 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 37 = 1 / a + 1 / b + 1 / c :=
  ⟨10, 124, 22940, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_38 (hm : 38 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 38 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_39 (hm : 39 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 39 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_40 (hm : 40 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 40 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_41 (hm : 41 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 41 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_42 (hm : 42 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 42 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_43 (hm : 43 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 43 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_44 (hm : 44 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 44 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_45 (hm : 45 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 45 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_46 (hm : 46 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 46 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_47 (hm : 47 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 47 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_48 (hm : 48 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 48 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_49 (hm : 49 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 49 = 1 / a + 1 / b + 1 / c :=
  ⟨14, 99, 9702, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50 (hm : 50 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 50 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_51 (hm : 51 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 51 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_52 (hm : 52 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 52 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_53 (hm : 53 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 53 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_54 (hm : 54 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 54 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_55 (hm : 55 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 55 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_56 (hm : 56 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 56 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_57 (hm : 57 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 57 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_58 (hm : 58 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 58 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_59 (hm : 59 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 59 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_60 (hm : 60 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 60 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_61 (hm : 61 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 61 = 1 / a + 1 / b + 1 / c :=
  ⟨16, 326, 159088, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_62 (hm : 62 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 62 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_63 (hm : 63 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 63 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_64 (hm : 64 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 64 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_65 (hm : 65 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 65 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_66 (hm : 66 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 66 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_67 (hm : 67 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 67 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_68 (hm : 68 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 68 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_69 (hm : 69 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 69 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_70 (hm : 70 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 70 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_71 (hm : 71 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 71 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_72 (hm : 72 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 72 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_73 (hm : 73 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 73 = 1 / a + 1 / b + 1 / c :=
  ⟨20, 210, 30660, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_74 (hm : 74 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 74 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_75 (hm : 75 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 75 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_76 (hm : 76 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 76 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_77 (hm : 77 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 77 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_78 (hm : 78 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 78 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_79 (hm : 79 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 79 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_80 (hm : 80 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 80 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_81 (hm : 81 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 81 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_82 (hm : 82 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 82 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_83 (hm : 83 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 83 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_84 (hm : 84 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 84 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_85 (hm : 85 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 85 = 1 / a + 1 / b + 1 / c :=
  ⟨22, 624, 583440, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_86 (hm : 86 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 86 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_87 (hm : 87 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 87 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_88 (hm : 88 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 88 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_89 (hm : 89 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 89 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_90 (hm : 90 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 90 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_91 (hm : 91 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 91 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_92 (hm : 92 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 92 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_93 (hm : 93 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 93 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_94 (hm : 94 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 94 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_95 (hm : 95 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 95 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_96 (hm : 96 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 96 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_97 (hm : 97 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 97 = 1 / a + 1 / b + 1 / c :=
  ⟨25, 810, 392850, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_98 (hm : 98 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 98 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_99 (hm : 99 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 99 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_100 (hm : 100 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 100 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_101 (hm : 101 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 101 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_102 (hm : 102 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 102 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_103 (hm : 103 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 103 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_104 (hm : 104 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 104 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_105 (hm : 105 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 105 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_106 (hm : 106 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 106 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_107 (hm : 107 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 107 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_108 (hm : 108 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 108 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_109 (hm : 109 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 109 = 1 / a + 1 / b + 1 / c :=
  ⟨28, 1018, 1553468, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_110 (hm : 110 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 110 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_111 (hm : 111 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 111 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_112 (hm : 112 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 112 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_113 (hm : 113 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 113 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_114 (hm : 114 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 114 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_115 (hm : 115 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 115 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_116 (hm : 116 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 116 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_117 (hm : 117 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 117 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_118 (hm : 118 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 118 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_119 (hm : 119 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 119 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_120 (hm : 120 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 120 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_121 (hm : 121 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 121 = 1 / a + 1 / b + 1 / c :=
  ⟨31, 1254, 427614, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_122 (hm : 122 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 122 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_123 (hm : 123 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 123 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_124 (hm : 124 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 124 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_125 (hm : 125 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 125 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_126 (hm : 126 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 126 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_127 (hm : 127 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 127 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_128 (hm : 128 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 128 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_129 (hm : 129 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 129 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_130 (hm : 130 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 130 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_131 (hm : 131 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 131 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_132 (hm : 132 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 132 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_133 (hm : 133 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 133 = 1 / a + 1 / b + 1 / c :=
  ⟨34, 1508, 3409588, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_134 (hm : 134 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 134 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_135 (hm : 135 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 135 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_136 (hm : 136 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 136 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_137 (hm : 137 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 137 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_138 (hm : 138 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 138 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_139 (hm : 139 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 139 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_140 (hm : 140 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 140 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_141 (hm : 141 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 141 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_142 (hm : 142 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 142 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_143 (hm : 143 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 143 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_144 (hm : 144 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 144 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_145 (hm : 145 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 145 = 1 / a + 1 / b + 1 / c :=
  ⟨37, 1790, 1920670, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_146 (hm : 146 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 146 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_147 (hm : 147 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 147 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_148 (hm : 148 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 148 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_149 (hm : 149 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 149 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_150 (hm : 150 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 150 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_151 (hm : 151 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 151 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_152 (hm : 152 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 152 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_153 (hm : 153 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 153 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_154 (hm : 154 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 154 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_155 (hm : 155 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 155 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_156 (hm : 156 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 156 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_157 (hm : 157 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 157 = 1 / a + 1 / b + 1 / c :=
  ⟨40, 2094, 6575160, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_158 (hm : 158 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 158 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_159 (hm : 159 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 159 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_160 (hm : 160 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 160 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_161 (hm : 161 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 161 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_162 (hm : 162 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 162 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_163 (hm : 163 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 163 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_164 (hm : 164 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 164 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_165 (hm : 165 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 165 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_166 (hm : 166 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 166 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_167 (hm : 167 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 167 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_168 (hm : 168 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 168 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_169 (hm : 169 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 169 = 1 / a + 1 / b + 1 / c :=
  ⟨44, 1066, 304876, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_170 (hm : 170 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 170 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_171 (hm : 171 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 171 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_172 (hm : 172 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 172 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_173 (hm : 173 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 173 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_174 (hm : 174 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 174 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_175 (hm : 175 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 175 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_176 (hm : 176 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 176 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_177 (hm : 177 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 177 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_178 (hm : 178 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 178 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_179 (hm : 179 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 179 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_180 (hm : 180 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 180 = 1 / a + 1 / b + 1 / c :=
  absurd hm (by decide)
private theorem exists_181 (hm : 181 % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / 181 = 1 / a + 1 / b + 1 / c :=
  ⟨46, 2776, 11556488, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_2_21 (n : ℕ) (hlo : 2 ≤ n) (hhi : n ≤ 21) (hm : n % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / n = 1 / a + 1 / b + 1 / c := by
  interval_cases n
  · exact exists_2 hm
  · exact exists_3 hm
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
private theorem exists_block_22_41 (n : ℕ) (hlo : 22 ≤ n) (hhi : n ≤ 41) (hm : n % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / n = 1 / a + 1 / b + 1 / c := by
  interval_cases n
  · exact exists_22 hm
  · exact exists_23 hm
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
private theorem exists_block_42_61 (n : ℕ) (hlo : 42 ≤ n) (hhi : n ≤ 61) (hm : n % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / n = 1 / a + 1 / b + 1 / c := by
  interval_cases n
  · exact exists_42 hm
  · exact exists_43 hm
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
private theorem exists_block_62_81 (n : ℕ) (hlo : 62 ≤ n) (hhi : n ≤ 81) (hm : n % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / n = 1 / a + 1 / b + 1 / c := by
  interval_cases n
  · exact exists_62 hm
  · exact exists_63 hm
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
private theorem exists_block_82_101 (n : ℕ) (hlo : 82 ≤ n) (hhi : n ≤ 101) (hm : n % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / n = 1 / a + 1 / b + 1 / c := by
  interval_cases n
  · exact exists_82 hm
  · exact exists_83 hm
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
private theorem exists_block_102_121 (n : ℕ) (hlo : 102 ≤ n) (hhi : n ≤ 121) (hm : n % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / n = 1 / a + 1 / b + 1 / c := by
  interval_cases n
  · exact exists_102 hm
  · exact exists_103 hm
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
private theorem exists_block_122_141 (n : ℕ) (hlo : 122 ≤ n) (hhi : n ≤ 141) (hm : n % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / n = 1 / a + 1 / b + 1 / c := by
  interval_cases n
  · exact exists_122 hm
  · exact exists_123 hm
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
private theorem exists_block_142_161 (n : ℕ) (hlo : 142 ≤ n) (hhi : n ≤ 161) (hm : n % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / n = 1 / a + 1 / b + 1 / c := by
  interval_cases n
  · exact exists_142 hm
  · exact exists_143 hm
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
  · exact exists_154 hm
  · exact exists_155 hm
  · exact exists_156 hm
  · exact exists_157 hm
  · exact exists_158 hm
  · exact exists_159 hm
  · exact exists_160 hm
  · exact exists_161 hm
private theorem exists_block_162_181 (n : ℕ) (hlo : 162 ≤ n) (hhi : n ≤ 181) (hm : n % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / n = 1 / a + 1 / b + 1 / c := by
  interval_cases n
  · exact exists_162 hm
  · exact exists_163 hm
  · exact exists_164 hm
  · exact exists_165 hm
  · exact exists_166 hm
  · exact exists_167 hm
  · exact exists_168 hm
  · exact exists_169 hm
  · exact exists_170 hm
  · exact exists_171 hm
  · exact exists_172 hm
  · exact exists_173 hm
  · exact exists_174 hm
  · exact exists_175 hm
  · exact exists_176 hm
  · exact exists_177 hm
  · exact exists_178 hm
  · exact exists_179 hm
  · exact exists_180 hm
  · exact exists_181 hm

private theorem exists_of_range (n : ℕ) (hn : 2 ≤ n) (hN : n ≤ 181) (hm : n % 12 = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / n = 1 / a + 1 / b + 1 / c := by
  rcases Nat.lt_or_ge n 22 with h22 | h22
  · exact exists_block_2_21 n hn (Nat.lt_succ_iff.mp h22) hm
  rcases Nat.lt_or_ge n 42 with h42 | h42
  · exact exists_block_22_41 n h22 (Nat.lt_succ_iff.mp h42) hm
  rcases Nat.lt_or_ge n 62 with h62 | h62
  · exact exists_block_42_61 n h42 (Nat.lt_succ_iff.mp h62) hm
  rcases Nat.lt_or_ge n 82 with h82 | h82
  · exact exists_block_62_81 n h62 (Nat.lt_succ_iff.mp h82) hm
  rcases Nat.lt_or_ge n 102 with h102 | h102
  · exact exists_block_82_101 n h82 (Nat.lt_succ_iff.mp h102) hm
  rcases Nat.lt_or_ge n 122 with h122 | h122
  · exact exists_block_102_121 n h102 (Nat.lt_succ_iff.mp h122) hm
  rcases Nat.lt_or_ge n 142 with h142 | h142
  · exact exists_block_122_141 n h122 (Nat.lt_succ_iff.mp h142) hm
  rcases Nat.lt_or_ge n 162 with h162 | h162
  · exact exists_block_142_161 n h142 (Nat.lt_succ_iff.mp h162) hm
  exact exists_block_162_181 n h162 hN hm

def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ≤ 181 → 1 < n → n % 12 = 1 →
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / n = 1 / a + 1 / b + 1 / c

def H2 : Prop :=
  ∀ n : ℕ, 181 < n → 1 < n → n % 12 = 1 →
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / n = 1 / a + 1 / b + 1 / c

theorem H1_holds : H1 := by
  intro n hn hN hl hm
  exact exists_of_range n hn hN hm

theorem main : H1 → H2 → OMA.R_oeis_a192787_R1.H2 := by
  intro h1 h2 n hl hm
  rcases Nat.lt_or_ge 181 n with h | h
  · exact h2 n h hl hm
  · exact h1 n (by omega) h hl hm

end OMA.R_oeis_a192787_R1_H2_R1
