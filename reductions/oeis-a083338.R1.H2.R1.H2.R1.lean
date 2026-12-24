import OMAReductions.R_oeis_a083338_R1_H2_R1
import Mathlib

/-
  Every odd n ≡ 3 (mod 4) with 7 ≤ n ≤ 300 is a sum of three primes.
  The leftover is every odd n ≡ 3 (mod 4) with n > 300.
-/

namespace OMA.R_oeis_a083338_R1_H2_R1_H2_R1

private theorem exists_7 (_ : 7 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 7 :=
  ⟨2, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8 (hm : 8 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 8 :=
  by omega
private theorem exists_9 (hm : 9 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 9 :=
  by omega
private theorem exists_10 (hm : 10 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 10 :=
  by omega
private theorem exists_11 (_ : 11 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 11 :=
  ⟨2, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_12 (hm : 12 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 12 :=
  by omega
private theorem exists_13 (hm : 13 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 13 :=
  by omega
private theorem exists_14 (hm : 14 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 14 :=
  by omega
private theorem exists_15 (_ : 15 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 15 :=
  ⟨2, 2, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16 (hm : 16 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 16 :=
  by omega
private theorem exists_17 (hm : 17 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 17 :=
  by omega
private theorem exists_18 (hm : 18 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18 :=
  by omega
private theorem exists_19 (_ : 19 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 19 :=
  ⟨3, 3, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20 (hm : 20 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 20 :=
  by omega
private theorem exists_21 (hm : 21 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 21 :=
  by omega
private theorem exists_22 (hm : 22 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 22 :=
  by omega
private theorem exists_23 (_ : 23 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 23 :=
  ⟨2, 2, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_24 (hm : 24 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 24 :=
  by omega
private theorem exists_25 (hm : 25 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 25 :=
  by omega
private theorem exists_26 (hm : 26 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 26 :=
  by omega
private theorem exists_27 (_ : 27 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 27 :=
  ⟨2, 2, 23, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_28 (hm : 28 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 28 :=
  by omega
private theorem exists_29 (hm : 29 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 29 :=
  by omega
private theorem exists_30 (hm : 30 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 30 :=
  by omega
private theorem exists_31 (_ : 31 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 31 :=
  ⟨3, 5, 23, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_32 (hm : 32 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 32 :=
  by omega
private theorem exists_33 (hm : 33 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 33 :=
  by omega
private theorem exists_34 (hm : 34 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 34 :=
  by omega
private theorem exists_35 (_ : 35 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 35 :=
  ⟨2, 2, 31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_36 (hm : 36 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 36 :=
  by omega
private theorem exists_37 (hm : 37 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 37 :=
  by omega
private theorem exists_38 (hm : 38 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 38 :=
  by omega
private theorem exists_39 (_ : 39 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 39 :=
  ⟨3, 5, 31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40 (hm : 40 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 40 :=
  by omega
private theorem exists_41 (hm : 41 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 41 :=
  by omega
private theorem exists_42 (hm : 42 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 42 :=
  by omega
private theorem exists_43 (_ : 43 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 43 :=
  ⟨3, 3, 37, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_44 (hm : 44 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 44 :=
  by omega
private theorem exists_45 (hm : 45 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 45 :=
  by omega
private theorem exists_46 (hm : 46 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 46 :=
  by omega
private theorem exists_47 (_ : 47 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 47 :=
  ⟨2, 2, 43, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48 (hm : 48 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 48 :=
  by omega
private theorem exists_49 (hm : 49 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 49 :=
  by omega
private theorem exists_50 (hm : 50 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 50 :=
  by omega
private theorem exists_51 (_ : 51 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 51 :=
  ⟨2, 2, 47, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_52 (hm : 52 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 52 :=
  by omega
private theorem exists_53 (hm : 53 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 53 :=
  by omega
private theorem exists_54 (hm : 54 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 54 :=
  by omega
private theorem exists_55 (_ : 55 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 55 :=
  ⟨3, 5, 47, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_56 (hm : 56 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 56 :=
  by omega
private theorem exists_57 (hm : 57 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 57 :=
  by omega
private theorem exists_58 (hm : 58 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 58 :=
  by omega
private theorem exists_59 (_ : 59 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 59 :=
  ⟨3, 3, 53, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_60 (hm : 60 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 60 :=
  by omega
private theorem exists_61 (hm : 61 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 61 :=
  by omega
private theorem exists_62 (hm : 62 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 62 :=
  by omega
private theorem exists_63 (_ : 63 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 63 :=
  ⟨2, 2, 59, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_64 (hm : 64 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 64 :=
  by omega
private theorem exists_65 (hm : 65 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 65 :=
  by omega
private theorem exists_66 (hm : 66 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 66 :=
  by omega
private theorem exists_67 (_ : 67 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 67 :=
  ⟨3, 3, 61, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_68 (hm : 68 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 68 :=
  by omega
private theorem exists_69 (hm : 69 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 69 :=
  by omega
private theorem exists_70 (hm : 70 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 70 :=
  by omega
private theorem exists_71 (_ : 71 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 71 :=
  ⟨2, 2, 67, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_72 (hm : 72 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 72 :=
  by omega
private theorem exists_73 (hm : 73 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 73 :=
  by omega
private theorem exists_74 (hm : 74 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 74 :=
  by omega
private theorem exists_75 (_ : 75 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 75 :=
  ⟨2, 2, 71, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_76 (hm : 76 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 76 :=
  by omega
private theorem exists_77 (hm : 77 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 77 :=
  by omega
private theorem exists_78 (hm : 78 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 78 :=
  by omega
private theorem exists_79 (_ : 79 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 79 :=
  ⟨3, 3, 73, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80 (hm : 80 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 80 :=
  by omega
private theorem exists_81 (hm : 81 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 81 :=
  by omega
private theorem exists_82 (hm : 82 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 82 :=
  by omega
private theorem exists_83 (_ : 83 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 83 :=
  ⟨2, 2, 79, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_84 (hm : 84 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 84 :=
  by omega
private theorem exists_85 (hm : 85 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 85 :=
  by omega
private theorem exists_86 (hm : 86 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 86 :=
  by omega
private theorem exists_87 (_ : 87 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 87 :=
  ⟨2, 2, 83, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_88 (hm : 88 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 88 :=
  by omega
private theorem exists_89 (hm : 89 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 89 :=
  by omega
private theorem exists_90 (hm : 90 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 90 :=
  by omega
private theorem exists_91 (_ : 91 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 91 :=
  ⟨3, 5, 83, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_92 (hm : 92 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 92 :=
  by omega
private theorem exists_93 (hm : 93 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 93 :=
  by omega
private theorem exists_94 (hm : 94 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 94 :=
  by omega
private theorem exists_95 (_ : 95 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 95 :=
  ⟨3, 3, 89, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_96 (hm : 96 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 96 :=
  by omega
private theorem exists_97 (hm : 97 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 97 :=
  by omega
private theorem exists_98 (hm : 98 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 98 :=
  by omega
private theorem exists_99 (_ : 99 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 99 :=
  ⟨3, 7, 89, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100 (hm : 100 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 100 :=
  by omega
private theorem exists_101 (hm : 101 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 101 :=
  by omega
private theorem exists_102 (hm : 102 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 102 :=
  by omega
private theorem exists_103 (_ : 103 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 103 :=
  ⟨3, 3, 97, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_104 (hm : 104 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 104 :=
  by omega
private theorem exists_105 (hm : 105 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 105 :=
  by omega
private theorem exists_106 (hm : 106 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 106 :=
  by omega
private theorem exists_107 (_ : 107 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 107 :=
  ⟨2, 2, 103, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_108 (hm : 108 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 108 :=
  by omega
private theorem exists_109 (hm : 109 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 109 :=
  by omega
private theorem exists_110 (hm : 110 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 110 :=
  by omega
private theorem exists_111 (_ : 111 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 111 :=
  ⟨2, 2, 107, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_112 (hm : 112 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 112 :=
  by omega
private theorem exists_113 (hm : 113 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 113 :=
  by omega
private theorem exists_114 (hm : 114 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 114 :=
  by omega
private theorem exists_115 (_ : 115 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 115 :=
  ⟨3, 3, 109, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_116 (hm : 116 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 116 :=
  by omega
private theorem exists_117 (hm : 117 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 117 :=
  by omega
private theorem exists_118 (hm : 118 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 118 :=
  by omega
private theorem exists_119 (_ : 119 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 119 :=
  ⟨3, 3, 113, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_120 (hm : 120 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 120 :=
  by omega
private theorem exists_121 (hm : 121 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 121 :=
  by omega
private theorem exists_122 (hm : 122 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 122 :=
  by omega
private theorem exists_123 (_ : 123 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 123 :=
  ⟨3, 7, 113, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_124 (hm : 124 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 124 :=
  by omega
private theorem exists_125 (hm : 125 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 125 :=
  by omega
private theorem exists_126 (hm : 126 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 126 :=
  by omega
private theorem exists_127 (_ : 127 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 127 :=
  ⟨3, 11, 113, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_128 (hm : 128 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 128 :=
  by omega
private theorem exists_129 (hm : 129 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 129 :=
  by omega
private theorem exists_130 (hm : 130 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 130 :=
  by omega
private theorem exists_131 (_ : 131 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 131 :=
  ⟨2, 2, 127, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_132 (hm : 132 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 132 :=
  by omega
private theorem exists_133 (hm : 133 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 133 :=
  by omega
private theorem exists_134 (hm : 134 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 134 :=
  by omega
private theorem exists_135 (_ : 135 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 135 :=
  ⟨2, 2, 131, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_136 (hm : 136 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 136 :=
  by omega
private theorem exists_137 (hm : 137 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 137 :=
  by omega
private theorem exists_138 (hm : 138 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 138 :=
  by omega
private theorem exists_139 (_ : 139 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 139 :=
  ⟨3, 5, 131, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_140 (hm : 140 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 140 :=
  by omega
private theorem exists_141 (hm : 141 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 141 :=
  by omega
private theorem exists_142 (hm : 142 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 142 :=
  by omega
private theorem exists_143 (_ : 143 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 143 :=
  ⟨2, 2, 139, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_144 (hm : 144 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 144 :=
  by omega
private theorem exists_145 (hm : 145 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 145 :=
  by omega
private theorem exists_146 (hm : 146 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 146 :=
  by omega
private theorem exists_147 (_ : 147 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 147 :=
  ⟨3, 5, 139, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_148 (hm : 148 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 148 :=
  by omega
private theorem exists_149 (hm : 149 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 149 :=
  by omega
private theorem exists_150 (hm : 150 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 150 :=
  by omega
private theorem exists_151 (_ : 151 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 151 :=
  ⟨3, 11, 137, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_152 (hm : 152 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 152 :=
  by omega
private theorem exists_153 (hm : 153 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 153 :=
  by omega
private theorem exists_154 (hm : 154 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 154 :=
  by omega
private theorem exists_155 (_ : 155 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 155 :=
  ⟨2, 2, 151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_156 (hm : 156 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 156 :=
  by omega
private theorem exists_157 (hm : 157 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 157 :=
  by omega
private theorem exists_158 (hm : 158 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 158 :=
  by omega
private theorem exists_159 (_ : 159 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 159 :=
  ⟨3, 5, 151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_160 (hm : 160 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 160 :=
  by omega
private theorem exists_161 (hm : 161 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 161 :=
  by omega
private theorem exists_162 (hm : 162 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 162 :=
  by omega
private theorem exists_163 (_ : 163 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 163 :=
  ⟨3, 3, 157, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_164 (hm : 164 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 164 :=
  by omega
private theorem exists_165 (hm : 165 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 165 :=
  by omega
private theorem exists_166 (hm : 166 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 166 :=
  by omega
private theorem exists_167 (_ : 167 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 167 :=
  ⟨2, 2, 163, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_168 (hm : 168 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 168 :=
  by omega
private theorem exists_169 (hm : 169 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 169 :=
  by omega
private theorem exists_170 (hm : 170 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 170 :=
  by omega
private theorem exists_171 (_ : 171 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 171 :=
  ⟨2, 2, 167, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_172 (hm : 172 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 172 :=
  by omega
private theorem exists_173 (hm : 173 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 173 :=
  by omega
private theorem exists_174 (hm : 174 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 174 :=
  by omega
private theorem exists_175 (_ : 175 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 175 :=
  ⟨3, 5, 167, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_176 (hm : 176 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 176 :=
  by omega
private theorem exists_177 (hm : 177 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 177 :=
  by omega
private theorem exists_178 (hm : 178 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 178 :=
  by omega
private theorem exists_179 (_ : 179 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 179 :=
  ⟨3, 3, 173, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_180 (hm : 180 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 180 :=
  by omega
private theorem exists_181 (hm : 181 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 181 :=
  by omega
private theorem exists_182 (hm : 182 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 182 :=
  by omega
private theorem exists_183 (_ : 183 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 183 :=
  ⟨2, 2, 179, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_184 (hm : 184 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 184 :=
  by omega
private theorem exists_185 (hm : 185 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 185 :=
  by omega
private theorem exists_186 (hm : 186 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 186 :=
  by omega
private theorem exists_187 (_ : 187 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 187 :=
  ⟨3, 3, 181, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_188 (hm : 188 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 188 :=
  by omega
private theorem exists_189 (hm : 189 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 189 :=
  by omega
private theorem exists_190 (hm : 190 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 190 :=
  by omega
private theorem exists_191 (_ : 191 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 191 :=
  ⟨3, 7, 181, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_192 (hm : 192 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 192 :=
  by omega
private theorem exists_193 (hm : 193 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 193 :=
  by omega
private theorem exists_194 (hm : 194 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 194 :=
  by omega
private theorem exists_195 (_ : 195 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 195 :=
  ⟨2, 2, 191, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_196 (hm : 196 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 196 :=
  by omega
private theorem exists_197 (hm : 197 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 197 :=
  by omega
private theorem exists_198 (hm : 198 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 198 :=
  by omega
private theorem exists_199 (_ : 199 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 199 :=
  ⟨3, 3, 193, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_200 (hm : 200 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 200 :=
  by omega
private theorem exists_201 (hm : 201 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 201 :=
  by omega
private theorem exists_202 (hm : 202 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 202 :=
  by omega
private theorem exists_203 (_ : 203 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 203 :=
  ⟨2, 2, 199, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_204 (hm : 204 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 204 :=
  by omega
private theorem exists_205 (hm : 205 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 205 :=
  by omega
private theorem exists_206 (hm : 206 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 206 :=
  by omega
private theorem exists_207 (_ : 207 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 207 :=
  ⟨3, 5, 199, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_208 (hm : 208 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 208 :=
  by omega
private theorem exists_209 (hm : 209 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 209 :=
  by omega
private theorem exists_210 (hm : 210 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 210 :=
  by omega
private theorem exists_211 (_ : 211 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 211 :=
  ⟨3, 11, 197, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_212 (hm : 212 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 212 :=
  by omega
private theorem exists_213 (hm : 213 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 213 :=
  by omega
private theorem exists_214 (hm : 214 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 214 :=
  by omega
private theorem exists_215 (_ : 215 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 215 :=
  ⟨2, 2, 211, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_216 (hm : 216 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 216 :=
  by omega
private theorem exists_217 (hm : 217 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 217 :=
  by omega
private theorem exists_218 (hm : 218 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 218 :=
  by omega
private theorem exists_219 (_ : 219 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 219 :=
  ⟨3, 5, 211, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_220 (hm : 220 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 220 :=
  by omega
private theorem exists_221 (hm : 221 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 221 :=
  by omega
private theorem exists_222 (hm : 222 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 222 :=
  by omega
private theorem exists_223 (_ : 223 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 223 :=
  ⟨3, 23, 197, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_224 (hm : 224 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 224 :=
  by omega
private theorem exists_225 (hm : 225 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 225 :=
  by omega
private theorem exists_226 (hm : 226 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 226 :=
  by omega
private theorem exists_227 (_ : 227 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 227 :=
  ⟨2, 2, 223, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_228 (hm : 228 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 228 :=
  by omega
private theorem exists_229 (hm : 229 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 229 :=
  by omega
private theorem exists_230 (hm : 230 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 230 :=
  by omega
private theorem exists_231 (_ : 231 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 231 :=
  ⟨2, 2, 227, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_232 (hm : 232 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 232 :=
  by omega
private theorem exists_233 (hm : 233 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 233 :=
  by omega
private theorem exists_234 (hm : 234 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 234 :=
  by omega
private theorem exists_235 (_ : 235 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 235 :=
  ⟨3, 3, 229, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_236 (hm : 236 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 236 :=
  by omega
private theorem exists_237 (hm : 237 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 237 :=
  by omega
private theorem exists_238 (hm : 238 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 238 :=
  by omega
private theorem exists_239 (_ : 239 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 239 :=
  ⟨3, 3, 233, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_240 (hm : 240 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 240 :=
  by omega
private theorem exists_241 (hm : 241 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 241 :=
  by omega
private theorem exists_242 (hm : 242 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 242 :=
  by omega
private theorem exists_243 (_ : 243 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 243 :=
  ⟨2, 2, 239, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_244 (hm : 244 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 244 :=
  by omega
private theorem exists_245 (hm : 245 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 245 :=
  by omega
private theorem exists_246 (hm : 246 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 246 :=
  by omega
private theorem exists_247 (_ : 247 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 247 :=
  ⟨3, 3, 241, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_248 (hm : 248 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 248 :=
  by omega
private theorem exists_249 (hm : 249 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 249 :=
  by omega
private theorem exists_250 (hm : 250 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 250 :=
  by omega
private theorem exists_251 (_ : 251 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 251 :=
  ⟨3, 7, 241, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_252 (hm : 252 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 252 :=
  by omega
private theorem exists_253 (hm : 253 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 253 :=
  by omega
private theorem exists_254 (hm : 254 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 254 :=
  by omega
private theorem exists_255 (_ : 255 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 255 :=
  ⟨2, 2, 251, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_256 (hm : 256 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 256 :=
  by omega
private theorem exists_257 (hm : 257 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 257 :=
  by omega
private theorem exists_258 (hm : 258 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 258 :=
  by omega
private theorem exists_259 (_ : 259 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 259 :=
  ⟨3, 5, 251, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_260 (hm : 260 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 260 :=
  by omega
private theorem exists_261 (hm : 261 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 261 :=
  by omega
private theorem exists_262 (hm : 262 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 262 :=
  by omega
private theorem exists_263 (_ : 263 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 263 :=
  ⟨3, 3, 257, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_264 (hm : 264 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 264 :=
  by omega
private theorem exists_265 (hm : 265 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 265 :=
  by omega
private theorem exists_266 (hm : 266 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 266 :=
  by omega
private theorem exists_267 (_ : 267 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 267 :=
  ⟨2, 2, 263, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_268 (hm : 268 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 268 :=
  by omega
private theorem exists_269 (hm : 269 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 269 :=
  by omega
private theorem exists_270 (hm : 270 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 270 :=
  by omega
private theorem exists_271 (_ : 271 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 271 :=
  ⟨3, 5, 263, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_272 (hm : 272 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 272 :=
  by omega
private theorem exists_273 (hm : 273 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 273 :=
  by omega
private theorem exists_274 (hm : 274 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 274 :=
  by omega
private theorem exists_275 (_ : 275 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 275 :=
  ⟨2, 2, 271, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_276 (hm : 276 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 276 :=
  by omega
private theorem exists_277 (hm : 277 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 277 :=
  by omega
private theorem exists_278 (hm : 278 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 278 :=
  by omega
private theorem exists_279 (_ : 279 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 279 :=
  ⟨3, 5, 271, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_280 (hm : 280 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 280 :=
  by omega
private theorem exists_281 (hm : 281 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 281 :=
  by omega
private theorem exists_282 (hm : 282 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 282 :=
  by omega
private theorem exists_283 (_ : 283 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 283 :=
  ⟨3, 3, 277, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_284 (hm : 284 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 284 :=
  by omega
private theorem exists_285 (hm : 285 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 285 :=
  by omega
private theorem exists_286 (hm : 286 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 286 :=
  by omega
private theorem exists_287 (_ : 287 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 287 :=
  ⟨2, 2, 283, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_288 (hm : 288 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 288 :=
  by omega
private theorem exists_289 (hm : 289 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 289 :=
  by omega
private theorem exists_290 (hm : 290 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 290 :=
  by omega
private theorem exists_291 (_ : 291 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 291 :=
  ⟨3, 5, 283, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_292 (hm : 292 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 292 :=
  by omega
private theorem exists_293 (hm : 293 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 293 :=
  by omega
private theorem exists_294 (hm : 294 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 294 :=
  by omega
private theorem exists_295 (_ : 295 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 295 :=
  ⟨3, 11, 281, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_296 (hm : 296 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 296 :=
  by omega
private theorem exists_297 (hm : 297 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 297 :=
  by omega
private theorem exists_298 (hm : 298 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 298 :=
  by omega
private theorem exists_299 (_ : 299 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 299 :=
  ⟨3, 3, 293, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_300 (hm : 300 % 4 = 3) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 300 :=
  by omega
private theorem exists_block_7_26 (n : ℕ) (hlo : 7 ≤ n) (hhi : n ≤ 26) (hm : n % 4 = 3) :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = n := by
  interval_cases n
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
  · exact exists_24 hm
  · exact exists_25 hm
  · exact exists_26 hm
private theorem exists_block_27_46 (n : ℕ) (hlo : 27 ≤ n) (hhi : n ≤ 46) (hm : n % 4 = 3) :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = n := by
  interval_cases n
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
  · exact exists_44 hm
  · exact exists_45 hm
  · exact exists_46 hm
private theorem exists_block_47_66 (n : ℕ) (hlo : 47 ≤ n) (hhi : n ≤ 66) (hm : n % 4 = 3) :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = n := by
  interval_cases n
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
  · exact exists_64 hm
  · exact exists_65 hm
  · exact exists_66 hm
private theorem exists_block_67_86 (n : ℕ) (hlo : 67 ≤ n) (hhi : n ≤ 86) (hm : n % 4 = 3) :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = n := by
  interval_cases n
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
  · exact exists_84 hm
  · exact exists_85 hm
  · exact exists_86 hm
private theorem exists_block_87_106 (n : ℕ) (hlo : 87 ≤ n) (hhi : n ≤ 106) (hm : n % 4 = 3) :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = n := by
  interval_cases n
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
  · exact exists_104 hm
  · exact exists_105 hm
  · exact exists_106 hm
private theorem exists_block_107_126 (n : ℕ) (hlo : 107 ≤ n) (hhi : n ≤ 126) (hm : n % 4 = 3) :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = n := by
  interval_cases n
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
  · exact exists_124 hm
  · exact exists_125 hm
  · exact exists_126 hm
private theorem exists_block_127_146 (n : ℕ) (hlo : 127 ≤ n) (hhi : n ≤ 146) (hm : n % 4 = 3) :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = n := by
  interval_cases n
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
  · exact exists_144 hm
  · exact exists_145 hm
  · exact exists_146 hm
private theorem exists_block_147_166 (n : ℕ) (hlo : 147 ≤ n) (hhi : n ≤ 166) (hm : n % 4 = 3) :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = n := by
  interval_cases n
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
  · exact exists_162 hm
  · exact exists_163 hm
  · exact exists_164 hm
  · exact exists_165 hm
  · exact exists_166 hm
private theorem exists_block_167_186 (n : ℕ) (hlo : 167 ≤ n) (hhi : n ≤ 186) (hm : n % 4 = 3) :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = n := by
  interval_cases n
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
  · exact exists_182 hm
  · exact exists_183 hm
  · exact exists_184 hm
  · exact exists_185 hm
  · exact exists_186 hm
private theorem exists_block_187_206 (n : ℕ) (hlo : 187 ≤ n) (hhi : n ≤ 206) (hm : n % 4 = 3) :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = n := by
  interval_cases n
  · exact exists_187 hm
  · exact exists_188 hm
  · exact exists_189 hm
  · exact exists_190 hm
  · exact exists_191 hm
  · exact exists_192 hm
  · exact exists_193 hm
  · exact exists_194 hm
  · exact exists_195 hm
  · exact exists_196 hm
  · exact exists_197 hm
  · exact exists_198 hm
  · exact exists_199 hm
  · exact exists_200 hm
  · exact exists_201 hm
  · exact exists_202 hm
  · exact exists_203 hm
  · exact exists_204 hm
  · exact exists_205 hm
  · exact exists_206 hm
private theorem exists_block_207_226 (n : ℕ) (hlo : 207 ≤ n) (hhi : n ≤ 226) (hm : n % 4 = 3) :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = n := by
  interval_cases n
  · exact exists_207 hm
  · exact exists_208 hm
  · exact exists_209 hm
  · exact exists_210 hm
  · exact exists_211 hm
  · exact exists_212 hm
  · exact exists_213 hm
  · exact exists_214 hm
  · exact exists_215 hm
  · exact exists_216 hm
  · exact exists_217 hm
  · exact exists_218 hm
  · exact exists_219 hm
  · exact exists_220 hm
  · exact exists_221 hm
  · exact exists_222 hm
  · exact exists_223 hm
  · exact exists_224 hm
  · exact exists_225 hm
  · exact exists_226 hm
private theorem exists_block_227_246 (n : ℕ) (hlo : 227 ≤ n) (hhi : n ≤ 246) (hm : n % 4 = 3) :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = n := by
  interval_cases n
  · exact exists_227 hm
  · exact exists_228 hm
  · exact exists_229 hm
  · exact exists_230 hm
  · exact exists_231 hm
  · exact exists_232 hm
  · exact exists_233 hm
  · exact exists_234 hm
  · exact exists_235 hm
  · exact exists_236 hm
  · exact exists_237 hm
  · exact exists_238 hm
  · exact exists_239 hm
  · exact exists_240 hm
  · exact exists_241 hm
  · exact exists_242 hm
  · exact exists_243 hm
  · exact exists_244 hm
  · exact exists_245 hm
  · exact exists_246 hm
private theorem exists_block_247_266 (n : ℕ) (hlo : 247 ≤ n) (hhi : n ≤ 266) (hm : n % 4 = 3) :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = n := by
  interval_cases n
  · exact exists_247 hm
  · exact exists_248 hm
  · exact exists_249 hm
  · exact exists_250 hm
  · exact exists_251 hm
  · exact exists_252 hm
  · exact exists_253 hm
  · exact exists_254 hm
  · exact exists_255 hm
  · exact exists_256 hm
  · exact exists_257 hm
  · exact exists_258 hm
  · exact exists_259 hm
  · exact exists_260 hm
  · exact exists_261 hm
  · exact exists_262 hm
  · exact exists_263 hm
  · exact exists_264 hm
  · exact exists_265 hm
  · exact exists_266 hm
private theorem exists_block_267_286 (n : ℕ) (hlo : 267 ≤ n) (hhi : n ≤ 286) (hm : n % 4 = 3) :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = n := by
  interval_cases n
  · exact exists_267 hm
  · exact exists_268 hm
  · exact exists_269 hm
  · exact exists_270 hm
  · exact exists_271 hm
  · exact exists_272 hm
  · exact exists_273 hm
  · exact exists_274 hm
  · exact exists_275 hm
  · exact exists_276 hm
  · exact exists_277 hm
  · exact exists_278 hm
  · exact exists_279 hm
  · exact exists_280 hm
  · exact exists_281 hm
  · exact exists_282 hm
  · exact exists_283 hm
  · exact exists_284 hm
  · exact exists_285 hm
  · exact exists_286 hm
private theorem exists_block_287_300 (n : ℕ) (hlo : 287 ≤ n) (hhi : n ≤ 300) (hm : n % 4 = 3) :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = n := by
  interval_cases n
  · exact exists_287 hm
  · exact exists_288 hm
  · exact exists_289 hm
  · exact exists_290 hm
  · exact exists_291 hm
  · exact exists_292 hm
  · exact exists_293 hm
  · exact exists_294 hm
  · exact exists_295 hm
  · exact exists_296 hm
  · exact exists_297 hm
  · exact exists_298 hm
  · exact exists_299 hm
  · exact exists_300 hm

private theorem exists_of_range (n : ℕ) (hn : 6 < n) (hN : n ≤ 300) (hm : n % 4 = 3) :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = n := by
  rcases Nat.lt_or_ge n 27 with h27 | h27
  · exact exists_block_7_26 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h27) hm
  rcases Nat.lt_or_ge n 47 with h47 | h47
  · exact exists_block_27_46 n h27 (Nat.lt_succ_iff.mp h47) hm
  rcases Nat.lt_or_ge n 67 with h67 | h67
  · exact exists_block_47_66 n h47 (Nat.lt_succ_iff.mp h67) hm
  rcases Nat.lt_or_ge n 87 with h87 | h87
  · exact exists_block_67_86 n h67 (Nat.lt_succ_iff.mp h87) hm
  rcases Nat.lt_or_ge n 107 with h107 | h107
  · exact exists_block_87_106 n h87 (Nat.lt_succ_iff.mp h107) hm
  rcases Nat.lt_or_ge n 127 with h127 | h127
  · exact exists_block_107_126 n h107 (Nat.lt_succ_iff.mp h127) hm
  rcases Nat.lt_or_ge n 147 with h147 | h147
  · exact exists_block_127_146 n h127 (Nat.lt_succ_iff.mp h147) hm
  rcases Nat.lt_or_ge n 167 with h167 | h167
  · exact exists_block_147_166 n h147 (Nat.lt_succ_iff.mp h167) hm
  rcases Nat.lt_or_ge n 187 with h187 | h187
  · exact exists_block_167_186 n h167 (Nat.lt_succ_iff.mp h187) hm
  rcases Nat.lt_or_ge n 207 with h207 | h207
  · exact exists_block_187_206 n h187 (Nat.lt_succ_iff.mp h207) hm
  rcases Nat.lt_or_ge n 227 with h227 | h227
  · exact exists_block_207_226 n h207 (Nat.lt_succ_iff.mp h227) hm
  rcases Nat.lt_or_ge n 247 with h247 | h247
  · exact exists_block_227_246 n h227 (Nat.lt_succ_iff.mp h247) hm
  rcases Nat.lt_or_ge n 267 with h267 | h267
  · exact exists_block_247_266 n h247 (Nat.lt_succ_iff.mp h267) hm
  rcases Nat.lt_or_ge n 287 with h287 | h287
  · exact exists_block_267_286 n h267 (Nat.lt_succ_iff.mp h287) hm
  exact exists_block_287_300 n h287 hN hm

def H1 : Prop :=
  ∀ n : ℕ, Odd n → 7 ≤ n → n ≤ 300 → n % 4 = 3 → ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = n

def H2 : Prop :=
  ∀ n : ℕ, Odd n → 300 < n → n % 4 = 3 → ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = n

theorem H1_holds : H1 := by
  intro n _ hn hN hm
  exact exists_of_range n (by omega) hN hm

theorem main : H1 → H2 → OMA.R_oeis_a083338_R1_H2_R1.H2 := by
  intro h1 h2 n ho hn hm
  rcases Nat.lt_or_ge 300 n with h | h
  · exact h2 n ho h hm
  · exact h1 n ho hn h hm

end OMA.R_oeis_a083338_R1_H2_R1_H2_R1
