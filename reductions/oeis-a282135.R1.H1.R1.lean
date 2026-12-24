import OMAReductions.R_oeis_a282135_R1
import Mathlib

/-
  Every m with 7 ≤ m ≤ 156: if m is odd it is a sum of three primes.
  The leftover is every m > 156.
-/

namespace OMA.R_oeis_a282135_R1_H1_R1

private theorem exists_7 (ho : Odd 7) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 7 :=
  ⟨2, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8 (ho : Odd 8) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 8 :=
  absurd ho (by decide)
private theorem exists_9 (ho : Odd 9) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 9 :=
  ⟨2, 2, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10 (ho : Odd 10) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 10 :=
  absurd ho (by decide)
private theorem exists_11 (ho : Odd 11) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 11 :=
  ⟨2, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_12 (ho : Odd 12) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 12 :=
  absurd ho (by decide)
private theorem exists_13 (ho : Odd 13) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 13 :=
  ⟨3, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_14 (ho : Odd 14) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 14 :=
  absurd ho (by decide)
private theorem exists_15 (ho : Odd 15) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 15 :=
  ⟨2, 2, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16 (ho : Odd 16) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 16 :=
  absurd ho (by decide)
private theorem exists_17 (ho : Odd 17) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 17 :=
  ⟨2, 2, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18 (ho : Odd 18) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 18 :=
  absurd ho (by decide)
private theorem exists_19 (ho : Odd 19) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 19 :=
  ⟨3, 3, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20 (ho : Odd 20) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 20 :=
  absurd ho (by decide)
private theorem exists_21 (ho : Odd 21) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 21 :=
  ⟨2, 2, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_22 (ho : Odd 22) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 22 :=
  absurd ho (by decide)
private theorem exists_23 (ho : Odd 23) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 23 :=
  ⟨2, 2, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_24 (ho : Odd 24) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 24 :=
  absurd ho (by decide)
private theorem exists_25 (ho : Odd 25) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 25 :=
  ⟨3, 3, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_26 (ho : Odd 26) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 26 :=
  absurd ho (by decide)
private theorem exists_27 (ho : Odd 27) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 27 :=
  ⟨2, 2, 23, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_28 (ho : Odd 28) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 28 :=
  absurd ho (by decide)
private theorem exists_29 (ho : Odd 29) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 29 :=
  ⟨3, 3, 23, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_30 (ho : Odd 30) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 30 :=
  absurd ho (by decide)
private theorem exists_31 (ho : Odd 31) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 31 :=
  ⟨3, 5, 23, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_32 (ho : Odd 32) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 32 :=
  absurd ho (by decide)
private theorem exists_33 (ho : Odd 33) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 33 :=
  ⟨2, 2, 29, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_34 (ho : Odd 34) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 34 :=
  absurd ho (by decide)
private theorem exists_35 (ho : Odd 35) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 35 :=
  ⟨2, 2, 31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_36 (ho : Odd 36) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 36 :=
  absurd ho (by decide)
private theorem exists_37 (ho : Odd 37) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 37 :=
  ⟨3, 3, 31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_38 (ho : Odd 38) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 38 :=
  absurd ho (by decide)
private theorem exists_39 (ho : Odd 39) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 39 :=
  ⟨3, 5, 31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40 (ho : Odd 40) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 40 :=
  absurd ho (by decide)
private theorem exists_41 (ho : Odd 41) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 41 :=
  ⟨2, 2, 37, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_42 (ho : Odd 42) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 42 :=
  absurd ho (by decide)
private theorem exists_43 (ho : Odd 43) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 43 :=
  ⟨3, 3, 37, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_44 (ho : Odd 44) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 44 :=
  absurd ho (by decide)
private theorem exists_45 (ho : Odd 45) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 45 :=
  ⟨2, 2, 41, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_46 (ho : Odd 46) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 46 :=
  absurd ho (by decide)
private theorem exists_47 (ho : Odd 47) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 47 :=
  ⟨2, 2, 43, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48 (ho : Odd 48) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 48 :=
  absurd ho (by decide)
private theorem exists_49 (ho : Odd 49) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 49 :=
  ⟨3, 3, 43, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50 (ho : Odd 50) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 50 :=
  absurd ho (by decide)
private theorem exists_51 (ho : Odd 51) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 51 :=
  ⟨2, 2, 47, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_52 (ho : Odd 52) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 52 :=
  absurd ho (by decide)
private theorem exists_53 (ho : Odd 53) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 53 :=
  ⟨3, 3, 47, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_54 (ho : Odd 54) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 54 :=
  absurd ho (by decide)
private theorem exists_55 (ho : Odd 55) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 55 :=
  ⟨3, 5, 47, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_56 (ho : Odd 56) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 56 :=
  absurd ho (by decide)
private theorem exists_57 (ho : Odd 57) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 57 :=
  ⟨2, 2, 53, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_58 (ho : Odd 58) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 58 :=
  absurd ho (by decide)
private theorem exists_59 (ho : Odd 59) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 59 :=
  ⟨3, 3, 53, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_60 (ho : Odd 60) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 60 :=
  absurd ho (by decide)
private theorem exists_61 (ho : Odd 61) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 61 :=
  ⟨3, 5, 53, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_62 (ho : Odd 62) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 62 :=
  absurd ho (by decide)
private theorem exists_63 (ho : Odd 63) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 63 :=
  ⟨2, 2, 59, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_64 (ho : Odd 64) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 64 :=
  absurd ho (by decide)
private theorem exists_65 (ho : Odd 65) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 65 :=
  ⟨2, 2, 61, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_66 (ho : Odd 66) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 66 :=
  absurd ho (by decide)
private theorem exists_67 (ho : Odd 67) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 67 :=
  ⟨3, 3, 61, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_68 (ho : Odd 68) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 68 :=
  absurd ho (by decide)
private theorem exists_69 (ho : Odd 69) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 69 :=
  ⟨3, 5, 61, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_70 (ho : Odd 70) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 70 :=
  absurd ho (by decide)
private theorem exists_71 (ho : Odd 71) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 71 :=
  ⟨2, 2, 67, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_72 (ho : Odd 72) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 72 :=
  absurd ho (by decide)
private theorem exists_73 (ho : Odd 73) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 73 :=
  ⟨3, 3, 67, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_74 (ho : Odd 74) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 74 :=
  absurd ho (by decide)
private theorem exists_75 (ho : Odd 75) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 75 :=
  ⟨2, 2, 71, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_76 (ho : Odd 76) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 76 :=
  absurd ho (by decide)
private theorem exists_77 (ho : Odd 77) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 77 :=
  ⟨2, 2, 73, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_78 (ho : Odd 78) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 78 :=
  absurd ho (by decide)
private theorem exists_79 (ho : Odd 79) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 79 :=
  ⟨3, 3, 73, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80 (ho : Odd 80) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 80 :=
  absurd ho (by decide)
private theorem exists_81 (ho : Odd 81) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 81 :=
  ⟨3, 5, 73, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_82 (ho : Odd 82) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 82 :=
  absurd ho (by decide)
private theorem exists_83 (ho : Odd 83) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 83 :=
  ⟨2, 2, 79, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_84 (ho : Odd 84) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 84 :=
  absurd ho (by decide)
private theorem exists_85 (ho : Odd 85) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 85 :=
  ⟨3, 3, 79, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_86 (ho : Odd 86) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 86 :=
  absurd ho (by decide)
private theorem exists_87 (ho : Odd 87) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 87 :=
  ⟨2, 2, 83, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_88 (ho : Odd 88) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 88 :=
  absurd ho (by decide)
private theorem exists_89 (ho : Odd 89) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 89 :=
  ⟨3, 3, 83, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_90 (ho : Odd 90) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 90 :=
  absurd ho (by decide)
private theorem exists_91 (ho : Odd 91) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 91 :=
  ⟨3, 5, 83, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_92 (ho : Odd 92) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 92 :=
  absurd ho (by decide)
private theorem exists_93 (ho : Odd 93) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 93 :=
  ⟨2, 2, 89, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_94 (ho : Odd 94) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 94 :=
  absurd ho (by decide)
private theorem exists_95 (ho : Odd 95) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 95 :=
  ⟨3, 3, 89, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_96 (ho : Odd 96) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 96 :=
  absurd ho (by decide)
private theorem exists_97 (ho : Odd 97) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 97 :=
  ⟨3, 5, 89, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_98 (ho : Odd 98) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 98 :=
  absurd ho (by decide)
private theorem exists_99 (ho : Odd 99) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 99 :=
  ⟨3, 7, 89, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100 (ho : Odd 100) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 100 :=
  absurd ho (by decide)
private theorem exists_101 (ho : Odd 101) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 101 :=
  ⟨2, 2, 97, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_102 (ho : Odd 102) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 102 :=
  absurd ho (by decide)
private theorem exists_103 (ho : Odd 103) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 103 :=
  ⟨3, 3, 97, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_104 (ho : Odd 104) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 104 :=
  absurd ho (by decide)
private theorem exists_105 (ho : Odd 105) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 105 :=
  ⟨2, 2, 101, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_106 (ho : Odd 106) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 106 :=
  absurd ho (by decide)
private theorem exists_107 (ho : Odd 107) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 107 :=
  ⟨2, 2, 103, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_108 (ho : Odd 108) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 108 :=
  absurd ho (by decide)
private theorem exists_109 (ho : Odd 109) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 109 :=
  ⟨3, 3, 103, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_110 (ho : Odd 110) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 110 :=
  absurd ho (by decide)
private theorem exists_111 (ho : Odd 111) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 111 :=
  ⟨2, 2, 107, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_112 (ho : Odd 112) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 112 :=
  absurd ho (by decide)
private theorem exists_113 (ho : Odd 113) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 113 :=
  ⟨2, 2, 109, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_114 (ho : Odd 114) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 114 :=
  absurd ho (by decide)
private theorem exists_115 (ho : Odd 115) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 115 :=
  ⟨3, 3, 109, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_116 (ho : Odd 116) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 116 :=
  absurd ho (by decide)
private theorem exists_117 (ho : Odd 117) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 117 :=
  ⟨2, 2, 113, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_118 (ho : Odd 118) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 118 :=
  absurd ho (by decide)
private theorem exists_119 (ho : Odd 119) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 119 :=
  ⟨3, 3, 113, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_120 (ho : Odd 120) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 120 :=
  absurd ho (by decide)
private theorem exists_121 (ho : Odd 121) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 121 :=
  ⟨3, 5, 113, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_122 (ho : Odd 122) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 122 :=
  absurd ho (by decide)
private theorem exists_123 (ho : Odd 123) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 123 :=
  ⟨3, 7, 113, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_124 (ho : Odd 124) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 124 :=
  absurd ho (by decide)
private theorem exists_125 (ho : Odd 125) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 125 :=
  ⟨3, 13, 109, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_126 (ho : Odd 126) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 126 :=
  absurd ho (by decide)
private theorem exists_127 (ho : Odd 127) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 127 :=
  ⟨3, 11, 113, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_128 (ho : Odd 128) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 128 :=
  absurd ho (by decide)
private theorem exists_129 (ho : Odd 129) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 129 :=
  ⟨3, 13, 113, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_130 (ho : Odd 130) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 130 :=
  absurd ho (by decide)
private theorem exists_131 (ho : Odd 131) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 131 :=
  ⟨2, 2, 127, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_132 (ho : Odd 132) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 132 :=
  absurd ho (by decide)
private theorem exists_133 (ho : Odd 133) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 133 :=
  ⟨3, 3, 127, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_134 (ho : Odd 134) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 134 :=
  absurd ho (by decide)
private theorem exists_135 (ho : Odd 135) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 135 :=
  ⟨2, 2, 131, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_136 (ho : Odd 136) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 136 :=
  absurd ho (by decide)
private theorem exists_137 (ho : Odd 137) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 137 :=
  ⟨3, 3, 131, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_138 (ho : Odd 138) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 138 :=
  absurd ho (by decide)
private theorem exists_139 (ho : Odd 139) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 139 :=
  ⟨3, 5, 131, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_140 (ho : Odd 140) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 140 :=
  absurd ho (by decide)
private theorem exists_141 (ho : Odd 141) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 141 :=
  ⟨2, 2, 137, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_142 (ho : Odd 142) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 142 :=
  absurd ho (by decide)
private theorem exists_143 (ho : Odd 143) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 143 :=
  ⟨2, 2, 139, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_144 (ho : Odd 144) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 144 :=
  absurd ho (by decide)
private theorem exists_145 (ho : Odd 145) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 145 :=
  ⟨3, 3, 139, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_146 (ho : Odd 146) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 146 :=
  absurd ho (by decide)
private theorem exists_147 (ho : Odd 147) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 147 :=
  ⟨3, 5, 139, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_148 (ho : Odd 148) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 148 :=
  absurd ho (by decide)
private theorem exists_149 (ho : Odd 149) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 149 :=
  ⟨3, 7, 139, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_150 (ho : Odd 150) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 150 :=
  absurd ho (by decide)
private theorem exists_151 (ho : Odd 151) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 151 :=
  ⟨3, 11, 137, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_152 (ho : Odd 152) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 152 :=
  absurd ho (by decide)
private theorem exists_153 (ho : Odd 153) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 153 :=
  ⟨2, 2, 149, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_154 (ho : Odd 154) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 154 :=
  absurd ho (by decide)
private theorem exists_155 (ho : Odd 155) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 155 :=
  ⟨2, 2, 151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_156 (ho : Odd 156) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = 156 :=
  absurd ho (by decide)
private theorem exists_block_7_26 (m : ℕ) (hlo : 7 ≤ m) (hhi : m ≤ 26) (ho : Odd m) :
    ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = m := by
  interval_cases m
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
  · exact exists_26 ho
private theorem exists_block_27_46 (m : ℕ) (hlo : 27 ≤ m) (hhi : m ≤ 46) (ho : Odd m) :
    ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = m := by
  interval_cases m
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
  · exact exists_46 ho
private theorem exists_block_47_66 (m : ℕ) (hlo : 47 ≤ m) (hhi : m ≤ 66) (ho : Odd m) :
    ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = m := by
  interval_cases m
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
  · exact exists_66 ho
private theorem exists_block_67_86 (m : ℕ) (hlo : 67 ≤ m) (hhi : m ≤ 86) (ho : Odd m) :
    ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = m := by
  interval_cases m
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
  · exact exists_86 ho
private theorem exists_block_87_106 (m : ℕ) (hlo : 87 ≤ m) (hhi : m ≤ 106) (ho : Odd m) :
    ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = m := by
  interval_cases m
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
  · exact exists_106 ho
private theorem exists_block_107_126 (m : ℕ) (hlo : 107 ≤ m) (hhi : m ≤ 126) (ho : Odd m) :
    ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = m := by
  interval_cases m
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
  · exact exists_126 ho
private theorem exists_block_127_146 (m : ℕ) (hlo : 127 ≤ m) (hhi : m ≤ 146) (ho : Odd m) :
    ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = m := by
  interval_cases m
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
  · exact exists_146 ho
private theorem exists_block_147_156 (m : ℕ) (hlo : 147 ≤ m) (hhi : m ≤ 156) (ho : Odd m) :
    ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = m := by
  interval_cases m
  · exact exists_147 ho
  · exact exists_148 ho
  · exact exists_149 ho
  · exact exists_150 ho
  · exact exists_151 ho
  · exact exists_152 ho
  · exact exists_153 ho
  · exact exists_154 ho
  · exact exists_155 ho
  · exact exists_156 ho

private theorem exists_of_range (m : ℕ) (hn : 6 < m) (hN : m ≤ 156) (ho : Odd m) :
    ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = m := by
  rcases Nat.lt_or_ge m 27 with h27 | h27
  · exact exists_block_7_26 m (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h27) ho
  rcases Nat.lt_or_ge m 47 with h47 | h47
  · exact exists_block_27_46 m h27 (Nat.lt_succ_iff.mp h47) ho
  rcases Nat.lt_or_ge m 67 with h67 | h67
  · exact exists_block_47_66 m h47 (Nat.lt_succ_iff.mp h67) ho
  rcases Nat.lt_or_ge m 87 with h87 | h87
  · exact exists_block_67_86 m h67 (Nat.lt_succ_iff.mp h87) ho
  rcases Nat.lt_or_ge m 107 with h107 | h107
  · exact exists_block_87_106 m h87 (Nat.lt_succ_iff.mp h107) ho
  rcases Nat.lt_or_ge m 127 with h127 | h127
  · exact exists_block_107_126 m h107 (Nat.lt_succ_iff.mp h127) ho
  rcases Nat.lt_or_ge m 147 with h147 | h147
  · exact exists_block_127_146 m h127 (Nat.lt_succ_iff.mp h147) ho
  exact exists_block_147_156 m h147 hN ho

def H1 : Prop :=
  ∀ m : ℕ, 7 ≤ m → m ≤ 156 → Odd m → ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = m

def H2 : Prop :=
  ∀ m : ℕ, 156 < m → Odd m → ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = m

theorem H1_holds : H1 := by
  intro m hn hN ho
  exact exists_of_range m hn hN ho

theorem main : H1 → H2 → OMA.R_oeis_a282135_R1.H1 := by
  intro h1 h2 m ho hl
  rcases Nat.lt_or_ge 156 m with h | h
  · exact h2 m h ho
  · exact h1 m hl h ho

end OMA.R_oeis_a282135_R1_H1_R1
