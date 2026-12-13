import OMAReductions.R_oeis_a020744_R1
import Mathlib

/-
  Every odd m with 5 < m ≤ 155 is a sum of three primes.
  The leftover is every odd m > 155.
-/

namespace OMA.R_oeis_a020744_R1_H2_R1

private theorem exists_6 (ho : Odd 6) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 6 = p + q + r :=
  absurd ho (by decide)
private theorem exists_7 (ho : Odd 7) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 7 = p + q + r :=
  ⟨2, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8 (ho : Odd 8) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 8 = p + q + r :=
  absurd ho (by decide)
private theorem exists_9 (ho : Odd 9) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 9 = p + q + r :=
  ⟨3, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10 (ho : Odd 10) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 10 = p + q + r :=
  absurd ho (by decide)
private theorem exists_11 (ho : Odd 11) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 11 = p + q + r :=
  ⟨3, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_12 (ho : Odd 12) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 12 = p + q + r :=
  absurd ho (by decide)
private theorem exists_13 (ho : Odd 13) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 13 = p + q + r :=
  ⟨3, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_14 (ho : Odd 14) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 14 = p + q + r :=
  absurd ho (by decide)
private theorem exists_15 (ho : Odd 15) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 15 = p + q + r :=
  ⟨3, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16 (ho : Odd 16) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 16 = p + q + r :=
  absurd ho (by decide)
private theorem exists_17 (ho : Odd 17) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 17 = p + q + r :=
  ⟨3, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18 (ho : Odd 18) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 18 = p + q + r :=
  absurd ho (by decide)
private theorem exists_19 (ho : Odd 19) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 19 = p + q + r :=
  ⟨3, 3, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20 (ho : Odd 20) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 20 = p + q + r :=
  absurd ho (by decide)
private theorem exists_21 (ho : Odd 21) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 21 = p + q + r :=
  ⟨3, 5, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_22 (ho : Odd 22) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 22 = p + q + r :=
  absurd ho (by decide)
private theorem exists_23 (ho : Odd 23) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 23 = p + q + r :=
  ⟨3, 3, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_24 (ho : Odd 24) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 24 = p + q + r :=
  absurd ho (by decide)
private theorem exists_25 (ho : Odd 25) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 25 = p + q + r :=
  ⟨3, 3, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_26 (ho : Odd 26) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 26 = p + q + r :=
  absurd ho (by decide)
private theorem exists_27 (ho : Odd 27) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 27 = p + q + r :=
  ⟨3, 5, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_28 (ho : Odd 28) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 28 = p + q + r :=
  absurd ho (by decide)
private theorem exists_29 (ho : Odd 29) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 29 = p + q + r :=
  ⟨3, 3, 23, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_30 (ho : Odd 30) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 30 = p + q + r :=
  absurd ho (by decide)
private theorem exists_31 (ho : Odd 31) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 31 = p + q + r :=
  ⟨3, 5, 23, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_32 (ho : Odd 32) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 32 = p + q + r :=
  absurd ho (by decide)
private theorem exists_33 (ho : Odd 33) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 33 = p + q + r :=
  ⟨3, 7, 23, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_34 (ho : Odd 34) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 34 = p + q + r :=
  absurd ho (by decide)
private theorem exists_35 (ho : Odd 35) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 35 = p + q + r :=
  ⟨3, 3, 29, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_36 (ho : Odd 36) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 36 = p + q + r :=
  absurd ho (by decide)
private theorem exists_37 (ho : Odd 37) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 37 = p + q + r :=
  ⟨3, 3, 31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_38 (ho : Odd 38) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 38 = p + q + r :=
  absurd ho (by decide)
private theorem exists_39 (ho : Odd 39) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 39 = p + q + r :=
  ⟨3, 5, 31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40 (ho : Odd 40) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 40 = p + q + r :=
  absurd ho (by decide)
private theorem exists_41 (ho : Odd 41) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 41 = p + q + r :=
  ⟨3, 7, 31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_42 (ho : Odd 42) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 42 = p + q + r :=
  absurd ho (by decide)
private theorem exists_43 (ho : Odd 43) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 43 = p + q + r :=
  ⟨3, 3, 37, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_44 (ho : Odd 44) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 44 = p + q + r :=
  absurd ho (by decide)
private theorem exists_45 (ho : Odd 45) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 45 = p + q + r :=
  ⟨3, 5, 37, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_46 (ho : Odd 46) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 46 = p + q + r :=
  absurd ho (by decide)
private theorem exists_47 (ho : Odd 47) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 47 = p + q + r :=
  ⟨3, 3, 41, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48 (ho : Odd 48) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 48 = p + q + r :=
  absurd ho (by decide)
private theorem exists_49 (ho : Odd 49) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 49 = p + q + r :=
  ⟨3, 3, 43, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50 (ho : Odd 50) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 50 = p + q + r :=
  absurd ho (by decide)
private theorem exists_51 (ho : Odd 51) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 51 = p + q + r :=
  ⟨3, 5, 43, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_52 (ho : Odd 52) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 52 = p + q + r :=
  absurd ho (by decide)
private theorem exists_53 (ho : Odd 53) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 53 = p + q + r :=
  ⟨3, 3, 47, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_54 (ho : Odd 54) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 54 = p + q + r :=
  absurd ho (by decide)
private theorem exists_55 (ho : Odd 55) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 55 = p + q + r :=
  ⟨3, 5, 47, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_56 (ho : Odd 56) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 56 = p + q + r :=
  absurd ho (by decide)
private theorem exists_57 (ho : Odd 57) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 57 = p + q + r :=
  ⟨3, 7, 47, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_58 (ho : Odd 58) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 58 = p + q + r :=
  absurd ho (by decide)
private theorem exists_59 (ho : Odd 59) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 59 = p + q + r :=
  ⟨3, 3, 53, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_60 (ho : Odd 60) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 60 = p + q + r :=
  absurd ho (by decide)
private theorem exists_61 (ho : Odd 61) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 61 = p + q + r :=
  ⟨3, 5, 53, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_62 (ho : Odd 62) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 62 = p + q + r :=
  absurd ho (by decide)
private theorem exists_63 (ho : Odd 63) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 63 = p + q + r :=
  ⟨3, 7, 53, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_64 (ho : Odd 64) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 64 = p + q + r :=
  absurd ho (by decide)
private theorem exists_65 (ho : Odd 65) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 65 = p + q + r :=
  ⟨3, 3, 59, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_66 (ho : Odd 66) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 66 = p + q + r :=
  absurd ho (by decide)
private theorem exists_67 (ho : Odd 67) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 67 = p + q + r :=
  ⟨3, 3, 61, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_68 (ho : Odd 68) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 68 = p + q + r :=
  absurd ho (by decide)
private theorem exists_69 (ho : Odd 69) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 69 = p + q + r :=
  ⟨3, 5, 61, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_70 (ho : Odd 70) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 70 = p + q + r :=
  absurd ho (by decide)
private theorem exists_71 (ho : Odd 71) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 71 = p + q + r :=
  ⟨3, 7, 61, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_72 (ho : Odd 72) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 72 = p + q + r :=
  absurd ho (by decide)
private theorem exists_73 (ho : Odd 73) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 73 = p + q + r :=
  ⟨3, 3, 67, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_74 (ho : Odd 74) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 74 = p + q + r :=
  absurd ho (by decide)
private theorem exists_75 (ho : Odd 75) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 75 = p + q + r :=
  ⟨3, 5, 67, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_76 (ho : Odd 76) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 76 = p + q + r :=
  absurd ho (by decide)
private theorem exists_77 (ho : Odd 77) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 77 = p + q + r :=
  ⟨3, 3, 71, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_78 (ho : Odd 78) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 78 = p + q + r :=
  absurd ho (by decide)
private theorem exists_79 (ho : Odd 79) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 79 = p + q + r :=
  ⟨3, 3, 73, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80 (ho : Odd 80) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 80 = p + q + r :=
  absurd ho (by decide)
private theorem exists_81 (ho : Odd 81) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 81 = p + q + r :=
  ⟨3, 5, 73, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_82 (ho : Odd 82) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 82 = p + q + r :=
  absurd ho (by decide)
private theorem exists_83 (ho : Odd 83) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 83 = p + q + r :=
  ⟨3, 7, 73, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_84 (ho : Odd 84) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 84 = p + q + r :=
  absurd ho (by decide)
private theorem exists_85 (ho : Odd 85) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 85 = p + q + r :=
  ⟨3, 3, 79, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_86 (ho : Odd 86) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 86 = p + q + r :=
  absurd ho (by decide)
private theorem exists_87 (ho : Odd 87) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 87 = p + q + r :=
  ⟨3, 5, 79, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_88 (ho : Odd 88) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 88 = p + q + r :=
  absurd ho (by decide)
private theorem exists_89 (ho : Odd 89) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 89 = p + q + r :=
  ⟨3, 3, 83, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_90 (ho : Odd 90) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 90 = p + q + r :=
  absurd ho (by decide)
private theorem exists_91 (ho : Odd 91) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 91 = p + q + r :=
  ⟨3, 5, 83, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_92 (ho : Odd 92) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 92 = p + q + r :=
  absurd ho (by decide)
private theorem exists_93 (ho : Odd 93) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 93 = p + q + r :=
  ⟨3, 7, 83, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_94 (ho : Odd 94) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 94 = p + q + r :=
  absurd ho (by decide)
private theorem exists_95 (ho : Odd 95) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 95 = p + q + r :=
  ⟨3, 3, 89, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_96 (ho : Odd 96) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 96 = p + q + r :=
  absurd ho (by decide)
private theorem exists_97 (ho : Odd 97) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 97 = p + q + r :=
  ⟨3, 5, 89, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_98 (ho : Odd 98) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 98 = p + q + r :=
  absurd ho (by decide)
private theorem exists_99 (ho : Odd 99) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 99 = p + q + r :=
  ⟨3, 7, 89, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100 (ho : Odd 100) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 100 = p + q + r :=
  absurd ho (by decide)
private theorem exists_101 (ho : Odd 101) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 101 = p + q + r :=
  ⟨3, 19, 79, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_102 (ho : Odd 102) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 102 = p + q + r :=
  absurd ho (by decide)
private theorem exists_103 (ho : Odd 103) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 103 = p + q + r :=
  ⟨3, 3, 97, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_104 (ho : Odd 104) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 104 = p + q + r :=
  absurd ho (by decide)
private theorem exists_105 (ho : Odd 105) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 105 = p + q + r :=
  ⟨3, 5, 97, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_106 (ho : Odd 106) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 106 = p + q + r :=
  absurd ho (by decide)
private theorem exists_107 (ho : Odd 107) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 107 = p + q + r :=
  ⟨3, 3, 101, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_108 (ho : Odd 108) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 108 = p + q + r :=
  absurd ho (by decide)
private theorem exists_109 (ho : Odd 109) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 109 = p + q + r :=
  ⟨3, 3, 103, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_110 (ho : Odd 110) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 110 = p + q + r :=
  absurd ho (by decide)
private theorem exists_111 (ho : Odd 111) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 111 = p + q + r :=
  ⟨3, 5, 103, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_112 (ho : Odd 112) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 112 = p + q + r :=
  absurd ho (by decide)
private theorem exists_113 (ho : Odd 113) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 113 = p + q + r :=
  ⟨3, 3, 107, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_114 (ho : Odd 114) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 114 = p + q + r :=
  absurd ho (by decide)
private theorem exists_115 (ho : Odd 115) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 115 = p + q + r :=
  ⟨3, 3, 109, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_116 (ho : Odd 116) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 116 = p + q + r :=
  absurd ho (by decide)
private theorem exists_117 (ho : Odd 117) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 117 = p + q + r :=
  ⟨3, 5, 109, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_118 (ho : Odd 118) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 118 = p + q + r :=
  absurd ho (by decide)
private theorem exists_119 (ho : Odd 119) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 119 = p + q + r :=
  ⟨3, 3, 113, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_120 (ho : Odd 120) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 120 = p + q + r :=
  absurd ho (by decide)
private theorem exists_121 (ho : Odd 121) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 121 = p + q + r :=
  ⟨3, 5, 113, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_122 (ho : Odd 122) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 122 = p + q + r :=
  absurd ho (by decide)
private theorem exists_123 (ho : Odd 123) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 123 = p + q + r :=
  ⟨3, 7, 113, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_124 (ho : Odd 124) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 124 = p + q + r :=
  absurd ho (by decide)
private theorem exists_125 (ho : Odd 125) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 125 = p + q + r :=
  ⟨3, 13, 109, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_126 (ho : Odd 126) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 126 = p + q + r :=
  absurd ho (by decide)
private theorem exists_127 (ho : Odd 127) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 127 = p + q + r :=
  ⟨3, 11, 113, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_128 (ho : Odd 128) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 128 = p + q + r :=
  absurd ho (by decide)
private theorem exists_129 (ho : Odd 129) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 129 = p + q + r :=
  ⟨3, 13, 113, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_130 (ho : Odd 130) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 130 = p + q + r :=
  absurd ho (by decide)
private theorem exists_131 (ho : Odd 131) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 131 = p + q + r :=
  ⟨3, 19, 109, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_132 (ho : Odd 132) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 132 = p + q + r :=
  absurd ho (by decide)
private theorem exists_133 (ho : Odd 133) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 133 = p + q + r :=
  ⟨3, 3, 127, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_134 (ho : Odd 134) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 134 = p + q + r :=
  absurd ho (by decide)
private theorem exists_135 (ho : Odd 135) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 135 = p + q + r :=
  ⟨3, 5, 127, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_136 (ho : Odd 136) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 136 = p + q + r :=
  absurd ho (by decide)
private theorem exists_137 (ho : Odd 137) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 137 = p + q + r :=
  ⟨3, 3, 131, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_138 (ho : Odd 138) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 138 = p + q + r :=
  absurd ho (by decide)
private theorem exists_139 (ho : Odd 139) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 139 = p + q + r :=
  ⟨3, 5, 131, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_140 (ho : Odd 140) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 140 = p + q + r :=
  absurd ho (by decide)
private theorem exists_141 (ho : Odd 141) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 141 = p + q + r :=
  ⟨3, 7, 131, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_142 (ho : Odd 142) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 142 = p + q + r :=
  absurd ho (by decide)
private theorem exists_143 (ho : Odd 143) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 143 = p + q + r :=
  ⟨3, 3, 137, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_144 (ho : Odd 144) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 144 = p + q + r :=
  absurd ho (by decide)
private theorem exists_145 (ho : Odd 145) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 145 = p + q + r :=
  ⟨3, 3, 139, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_146 (ho : Odd 146) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 146 = p + q + r :=
  absurd ho (by decide)
private theorem exists_147 (ho : Odd 147) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 147 = p + q + r :=
  ⟨3, 5, 139, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_148 (ho : Odd 148) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 148 = p + q + r :=
  absurd ho (by decide)
private theorem exists_149 (ho : Odd 149) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 149 = p + q + r :=
  ⟨3, 7, 139, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_150 (ho : Odd 150) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 150 = p + q + r :=
  absurd ho (by decide)
private theorem exists_151 (ho : Odd 151) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 151 = p + q + r :=
  ⟨3, 11, 137, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_152 (ho : Odd 152) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 152 = p + q + r :=
  absurd ho (by decide)
private theorem exists_153 (ho : Odd 153) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 153 = p + q + r :=
  ⟨3, 11, 139, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_154 (ho : Odd 154) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 154 = p + q + r :=
  absurd ho (by decide)
private theorem exists_155 (ho : Odd 155) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 155 = p + q + r :=
  ⟨3, 3, 149, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_6_25 (m : ℕ) (hlo : 6 ≤ m) (hhi : m ≤ 25) (ho : Odd m) :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ m = p + q + r := by
  interval_cases m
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
private theorem exists_block_26_45 (m : ℕ) (hlo : 26 ≤ m) (hhi : m ≤ 45) (ho : Odd m) :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ m = p + q + r := by
  interval_cases m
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
private theorem exists_block_46_65 (m : ℕ) (hlo : 46 ≤ m) (hhi : m ≤ 65) (ho : Odd m) :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ m = p + q + r := by
  interval_cases m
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
private theorem exists_block_66_85 (m : ℕ) (hlo : 66 ≤ m) (hhi : m ≤ 85) (ho : Odd m) :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ m = p + q + r := by
  interval_cases m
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
private theorem exists_block_86_105 (m : ℕ) (hlo : 86 ≤ m) (hhi : m ≤ 105) (ho : Odd m) :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ m = p + q + r := by
  interval_cases m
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
private theorem exists_block_106_125 (m : ℕ) (hlo : 106 ≤ m) (hhi : m ≤ 125) (ho : Odd m) :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ m = p + q + r := by
  interval_cases m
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
private theorem exists_block_126_145 (m : ℕ) (hlo : 126 ≤ m) (hhi : m ≤ 145) (ho : Odd m) :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ m = p + q + r := by
  interval_cases m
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
private theorem exists_block_146_155 (m : ℕ) (hlo : 146 ≤ m) (hhi : m ≤ 155) (ho : Odd m) :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ m = p + q + r := by
  interval_cases m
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

private theorem exists_of_range (m : ℕ) (hn : 5 < m) (hN : m ≤ 155) (ho : Odd m) :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ m = p + q + r := by
  rcases Nat.lt_or_ge m 26 with h26 | h26
  · exact exists_block_6_25 m (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h26) ho
  rcases Nat.lt_or_ge m 46 with h46 | h46
  · exact exists_block_26_45 m h26 (Nat.lt_succ_iff.mp h46) ho
  rcases Nat.lt_or_ge m 66 with h66 | h66
  · exact exists_block_46_65 m h46 (Nat.lt_succ_iff.mp h66) ho
  rcases Nat.lt_or_ge m 86 with h86 | h86
  · exact exists_block_66_85 m h66 (Nat.lt_succ_iff.mp h86) ho
  rcases Nat.lt_or_ge m 106 with h106 | h106
  · exact exists_block_86_105 m h86 (Nat.lt_succ_iff.mp h106) ho
  rcases Nat.lt_or_ge m 126 with h126 | h126
  · exact exists_block_106_125 m h106 (Nat.lt_succ_iff.mp h126) ho
  rcases Nat.lt_or_ge m 146 with h146 | h146
  · exact exists_block_126_145 m h126 (Nat.lt_succ_iff.mp h146) ho
  exact exists_block_146_155 m h146 hN ho

def H1 : Prop :=
  ∀ m : ℕ, 5 < m → m ≤ 155 → Odd m → ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ m = p + q + r

def H2 : Prop :=
  ∀ m : ℕ, 155 < m → Odd m → ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ m = p + q + r

theorem H1_holds : H1 := by
  intro m hn hN ho
  exact exists_of_range m hn hN ho

theorem main : H1 → H2 → OMA.R_oeis_a020744_R1.H2 := by
  intro h1 h2 m hm ho
  rcases Nat.lt_or_ge 155 m with h | h
  · exact h2 m h ho
  · exact h1 m hm h ho

end OMA.R_oeis_a020744_R1_H2_R1
