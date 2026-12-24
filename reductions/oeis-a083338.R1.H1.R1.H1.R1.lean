import OMAReductions.R_oeis_a083338_R1_H1_R1
import Mathlib

/-
  Every n with 4 ≤ n ≤ 153: if n is even with n ≡ 0 mod 4, n is a sum of two primes.
  The leftover is every n > 153.
-/

namespace OMA.R_oeis_a083338_R1_H1_R1_H1_R1

private theorem exists_4 (hE : Even 4) (hm : 4 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 4 :=
  ⟨2, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5 (hE : Even 5) (hm : 5 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 5 :=
  absurd hE (by decide)
private theorem exists_6 (hE : Even 6) (hm : 6 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 6 :=
  absurd hm (by decide)
private theorem exists_7 (hE : Even 7) (hm : 7 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 7 :=
  absurd hE (by decide)
private theorem exists_8 (hE : Even 8) (hm : 8 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 8 :=
  ⟨3, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9 (hE : Even 9) (hm : 9 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 9 :=
  absurd hE (by decide)
private theorem exists_10 (hE : Even 10) (hm : 10 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 10 :=
  absurd hm (by decide)
private theorem exists_11 (hE : Even 11) (hm : 11 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 11 :=
  absurd hE (by decide)
private theorem exists_12 (hE : Even 12) (hm : 12 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 12 :=
  ⟨5, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_13 (hE : Even 13) (hm : 13 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 13 :=
  absurd hE (by decide)
private theorem exists_14 (hE : Even 14) (hm : 14 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 14 :=
  absurd hm (by decide)
private theorem exists_15 (hE : Even 15) (hm : 15 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 15 :=
  absurd hE (by decide)
private theorem exists_16 (hE : Even 16) (hm : 16 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 16 :=
  ⟨3, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17 (hE : Even 17) (hm : 17 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 17 :=
  absurd hE (by decide)
private theorem exists_18 (hE : Even 18) (hm : 18 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 18 :=
  absurd hm (by decide)
private theorem exists_19 (hE : Even 19) (hm : 19 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 19 :=
  absurd hE (by decide)
private theorem exists_20 (hE : Even 20) (hm : 20 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 20 :=
  ⟨3, 17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_21 (hE : Even 21) (hm : 21 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 21 :=
  absurd hE (by decide)
private theorem exists_22 (hE : Even 22) (hm : 22 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 22 :=
  absurd hm (by decide)
private theorem exists_23 (hE : Even 23) (hm : 23 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 23 :=
  absurd hE (by decide)
private theorem exists_24 (hE : Even 24) (hm : 24 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 24 :=
  ⟨5, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_25 (hE : Even 25) (hm : 25 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 25 :=
  absurd hE (by decide)
private theorem exists_26 (hE : Even 26) (hm : 26 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 26 :=
  absurd hm (by decide)
private theorem exists_27 (hE : Even 27) (hm : 27 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 27 :=
  absurd hE (by decide)
private theorem exists_28 (hE : Even 28) (hm : 28 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 28 :=
  ⟨5, 23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_29 (hE : Even 29) (hm : 29 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 29 :=
  absurd hE (by decide)
private theorem exists_30 (hE : Even 30) (hm : 30 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 30 :=
  absurd hm (by decide)
private theorem exists_31 (hE : Even 31) (hm : 31 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 31 :=
  absurd hE (by decide)
private theorem exists_32 (hE : Even 32) (hm : 32 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 32 :=
  ⟨3, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_33 (hE : Even 33) (hm : 33 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 33 :=
  absurd hE (by decide)
private theorem exists_34 (hE : Even 34) (hm : 34 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 34 :=
  absurd hm (by decide)
private theorem exists_35 (hE : Even 35) (hm : 35 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 35 :=
  absurd hE (by decide)
private theorem exists_36 (hE : Even 36) (hm : 36 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 36 :=
  ⟨5, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_37 (hE : Even 37) (hm : 37 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 37 :=
  absurd hE (by decide)
private theorem exists_38 (hE : Even 38) (hm : 38 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 38 :=
  absurd hm (by decide)
private theorem exists_39 (hE : Even 39) (hm : 39 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 39 :=
  absurd hE (by decide)
private theorem exists_40 (hE : Even 40) (hm : 40 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 40 :=
  ⟨3, 37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_41 (hE : Even 41) (hm : 41 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 41 :=
  absurd hE (by decide)
private theorem exists_42 (hE : Even 42) (hm : 42 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 42 :=
  absurd hm (by decide)
private theorem exists_43 (hE : Even 43) (hm : 43 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 43 :=
  absurd hE (by decide)
private theorem exists_44 (hE : Even 44) (hm : 44 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 44 :=
  ⟨3, 41, by norm_num, by norm_num, by norm_num⟩
private theorem exists_45 (hE : Even 45) (hm : 45 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 45 :=
  absurd hE (by decide)
private theorem exists_46 (hE : Even 46) (hm : 46 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 46 :=
  absurd hm (by decide)
private theorem exists_47 (hE : Even 47) (hm : 47 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 47 :=
  absurd hE (by decide)
private theorem exists_48 (hE : Even 48) (hm : 48 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 48 :=
  ⟨5, 43, by norm_num, by norm_num, by norm_num⟩
private theorem exists_49 (hE : Even 49) (hm : 49 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 49 :=
  absurd hE (by decide)
private theorem exists_50 (hE : Even 50) (hm : 50 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 50 :=
  absurd hm (by decide)
private theorem exists_51 (hE : Even 51) (hm : 51 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 51 :=
  absurd hE (by decide)
private theorem exists_52 (hE : Even 52) (hm : 52 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 52 :=
  ⟨5, 47, by norm_num, by norm_num, by norm_num⟩
private theorem exists_53 (hE : Even 53) (hm : 53 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 53 :=
  absurd hE (by decide)
private theorem exists_54 (hE : Even 54) (hm : 54 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 54 :=
  absurd hm (by decide)
private theorem exists_55 (hE : Even 55) (hm : 55 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 55 :=
  absurd hE (by decide)
private theorem exists_56 (hE : Even 56) (hm : 56 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 56 :=
  ⟨3, 53, by norm_num, by norm_num, by norm_num⟩
private theorem exists_57 (hE : Even 57) (hm : 57 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 57 :=
  absurd hE (by decide)
private theorem exists_58 (hE : Even 58) (hm : 58 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 58 :=
  absurd hm (by decide)
private theorem exists_59 (hE : Even 59) (hm : 59 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 59 :=
  absurd hE (by decide)
private theorem exists_60 (hE : Even 60) (hm : 60 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 60 :=
  ⟨7, 53, by norm_num, by norm_num, by norm_num⟩
private theorem exists_61 (hE : Even 61) (hm : 61 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 61 :=
  absurd hE (by decide)
private theorem exists_62 (hE : Even 62) (hm : 62 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 62 :=
  absurd hm (by decide)
private theorem exists_63 (hE : Even 63) (hm : 63 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 63 :=
  absurd hE (by decide)
private theorem exists_64 (hE : Even 64) (hm : 64 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 64 :=
  ⟨3, 61, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65 (hE : Even 65) (hm : 65 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 65 :=
  absurd hE (by decide)
private theorem exists_66 (hE : Even 66) (hm : 66 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 66 :=
  absurd hm (by decide)
private theorem exists_67 (hE : Even 67) (hm : 67 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 67 :=
  absurd hE (by decide)
private theorem exists_68 (hE : Even 68) (hm : 68 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 68 :=
  ⟨7, 61, by norm_num, by norm_num, by norm_num⟩
private theorem exists_69 (hE : Even 69) (hm : 69 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 69 :=
  absurd hE (by decide)
private theorem exists_70 (hE : Even 70) (hm : 70 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 70 :=
  absurd hm (by decide)
private theorem exists_71 (hE : Even 71) (hm : 71 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 71 :=
  absurd hE (by decide)
private theorem exists_72 (hE : Even 72) (hm : 72 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 72 :=
  ⟨5, 67, by norm_num, by norm_num, by norm_num⟩
private theorem exists_73 (hE : Even 73) (hm : 73 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 73 :=
  absurd hE (by decide)
private theorem exists_74 (hE : Even 74) (hm : 74 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 74 :=
  absurd hm (by decide)
private theorem exists_75 (hE : Even 75) (hm : 75 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 75 :=
  absurd hE (by decide)
private theorem exists_76 (hE : Even 76) (hm : 76 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 76 :=
  ⟨3, 73, by norm_num, by norm_num, by norm_num⟩
private theorem exists_77 (hE : Even 77) (hm : 77 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 77 :=
  absurd hE (by decide)
private theorem exists_78 (hE : Even 78) (hm : 78 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 78 :=
  absurd hm (by decide)
private theorem exists_79 (hE : Even 79) (hm : 79 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 79 :=
  absurd hE (by decide)
private theorem exists_80 (hE : Even 80) (hm : 80 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 80 :=
  ⟨7, 73, by norm_num, by norm_num, by norm_num⟩
private theorem exists_81 (hE : Even 81) (hm : 81 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 81 :=
  absurd hE (by decide)
private theorem exists_82 (hE : Even 82) (hm : 82 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 82 :=
  absurd hm (by decide)
private theorem exists_83 (hE : Even 83) (hm : 83 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 83 :=
  absurd hE (by decide)
private theorem exists_84 (hE : Even 84) (hm : 84 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 84 :=
  ⟨5, 79, by norm_num, by norm_num, by norm_num⟩
private theorem exists_85 (hE : Even 85) (hm : 85 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 85 :=
  absurd hE (by decide)
private theorem exists_86 (hE : Even 86) (hm : 86 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 86 :=
  absurd hm (by decide)
private theorem exists_87 (hE : Even 87) (hm : 87 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 87 :=
  absurd hE (by decide)
private theorem exists_88 (hE : Even 88) (hm : 88 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 88 :=
  ⟨5, 83, by norm_num, by norm_num, by norm_num⟩
private theorem exists_89 (hE : Even 89) (hm : 89 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 89 :=
  absurd hE (by decide)
private theorem exists_90 (hE : Even 90) (hm : 90 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 90 :=
  absurd hm (by decide)
private theorem exists_91 (hE : Even 91) (hm : 91 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 91 :=
  absurd hE (by decide)
private theorem exists_92 (hE : Even 92) (hm : 92 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 92 :=
  ⟨3, 89, by norm_num, by norm_num, by norm_num⟩
private theorem exists_93 (hE : Even 93) (hm : 93 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 93 :=
  absurd hE (by decide)
private theorem exists_94 (hE : Even 94) (hm : 94 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 94 :=
  absurd hm (by decide)
private theorem exists_95 (hE : Even 95) (hm : 95 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 95 :=
  absurd hE (by decide)
private theorem exists_96 (hE : Even 96) (hm : 96 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 96 :=
  ⟨7, 89, by norm_num, by norm_num, by norm_num⟩
private theorem exists_97 (hE : Even 97) (hm : 97 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 97 :=
  absurd hE (by decide)
private theorem exists_98 (hE : Even 98) (hm : 98 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 98 :=
  absurd hm (by decide)
private theorem exists_99 (hE : Even 99) (hm : 99 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 99 :=
  absurd hE (by decide)
private theorem exists_100 (hE : Even 100) (hm : 100 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 100 :=
  ⟨3, 97, by norm_num, by norm_num, by norm_num⟩
private theorem exists_101 (hE : Even 101) (hm : 101 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 101 :=
  absurd hE (by decide)
private theorem exists_102 (hE : Even 102) (hm : 102 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 102 :=
  absurd hm (by decide)
private theorem exists_103 (hE : Even 103) (hm : 103 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 103 :=
  absurd hE (by decide)
private theorem exists_104 (hE : Even 104) (hm : 104 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 104 :=
  ⟨3, 101, by norm_num, by norm_num, by norm_num⟩
private theorem exists_105 (hE : Even 105) (hm : 105 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 105 :=
  absurd hE (by decide)
private theorem exists_106 (hE : Even 106) (hm : 106 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 106 :=
  absurd hm (by decide)
private theorem exists_107 (hE : Even 107) (hm : 107 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 107 :=
  absurd hE (by decide)
private theorem exists_108 (hE : Even 108) (hm : 108 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 108 :=
  ⟨5, 103, by norm_num, by norm_num, by norm_num⟩
private theorem exists_109 (hE : Even 109) (hm : 109 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 109 :=
  absurd hE (by decide)
private theorem exists_110 (hE : Even 110) (hm : 110 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 110 :=
  absurd hm (by decide)
private theorem exists_111 (hE : Even 111) (hm : 111 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 111 :=
  absurd hE (by decide)
private theorem exists_112 (hE : Even 112) (hm : 112 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 112 :=
  ⟨3, 109, by norm_num, by norm_num, by norm_num⟩
private theorem exists_113 (hE : Even 113) (hm : 113 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 113 :=
  absurd hE (by decide)
private theorem exists_114 (hE : Even 114) (hm : 114 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 114 :=
  absurd hm (by decide)
private theorem exists_115 (hE : Even 115) (hm : 115 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 115 :=
  absurd hE (by decide)
private theorem exists_116 (hE : Even 116) (hm : 116 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 116 :=
  ⟨3, 113, by norm_num, by norm_num, by norm_num⟩
private theorem exists_117 (hE : Even 117) (hm : 117 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 117 :=
  absurd hE (by decide)
private theorem exists_118 (hE : Even 118) (hm : 118 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 118 :=
  absurd hm (by decide)
private theorem exists_119 (hE : Even 119) (hm : 119 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 119 :=
  absurd hE (by decide)
private theorem exists_120 (hE : Even 120) (hm : 120 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 120 :=
  ⟨7, 113, by norm_num, by norm_num, by norm_num⟩
private theorem exists_121 (hE : Even 121) (hm : 121 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 121 :=
  absurd hE (by decide)
private theorem exists_122 (hE : Even 122) (hm : 122 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 122 :=
  absurd hm (by decide)
private theorem exists_123 (hE : Even 123) (hm : 123 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 123 :=
  absurd hE (by decide)
private theorem exists_124 (hE : Even 124) (hm : 124 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 124 :=
  ⟨11, 113, by norm_num, by norm_num, by norm_num⟩
private theorem exists_125 (hE : Even 125) (hm : 125 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 125 :=
  absurd hE (by decide)
private theorem exists_126 (hE : Even 126) (hm : 126 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 126 :=
  absurd hm (by decide)
private theorem exists_127 (hE : Even 127) (hm : 127 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 127 :=
  absurd hE (by decide)
private theorem exists_128 (hE : Even 128) (hm : 128 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 128 :=
  ⟨19, 109, by norm_num, by norm_num, by norm_num⟩
private theorem exists_129 (hE : Even 129) (hm : 129 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 129 :=
  absurd hE (by decide)
private theorem exists_130 (hE : Even 130) (hm : 130 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 130 :=
  absurd hm (by decide)
private theorem exists_131 (hE : Even 131) (hm : 131 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 131 :=
  absurd hE (by decide)
private theorem exists_132 (hE : Even 132) (hm : 132 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 132 :=
  ⟨5, 127, by norm_num, by norm_num, by norm_num⟩
private theorem exists_133 (hE : Even 133) (hm : 133 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 133 :=
  absurd hE (by decide)
private theorem exists_134 (hE : Even 134) (hm : 134 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 134 :=
  absurd hm (by decide)
private theorem exists_135 (hE : Even 135) (hm : 135 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 135 :=
  absurd hE (by decide)
private theorem exists_136 (hE : Even 136) (hm : 136 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 136 :=
  ⟨5, 131, by norm_num, by norm_num, by norm_num⟩
private theorem exists_137 (hE : Even 137) (hm : 137 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 137 :=
  absurd hE (by decide)
private theorem exists_138 (hE : Even 138) (hm : 138 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 138 :=
  absurd hm (by decide)
private theorem exists_139 (hE : Even 139) (hm : 139 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 139 :=
  absurd hE (by decide)
private theorem exists_140 (hE : Even 140) (hm : 140 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 140 :=
  ⟨3, 137, by norm_num, by norm_num, by norm_num⟩
private theorem exists_141 (hE : Even 141) (hm : 141 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 141 :=
  absurd hE (by decide)
private theorem exists_142 (hE : Even 142) (hm : 142 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 142 :=
  absurd hm (by decide)
private theorem exists_143 (hE : Even 143) (hm : 143 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 143 :=
  absurd hE (by decide)
private theorem exists_144 (hE : Even 144) (hm : 144 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 144 :=
  ⟨5, 139, by norm_num, by norm_num, by norm_num⟩
private theorem exists_145 (hE : Even 145) (hm : 145 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 145 :=
  absurd hE (by decide)
private theorem exists_146 (hE : Even 146) (hm : 146 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 146 :=
  absurd hm (by decide)
private theorem exists_147 (hE : Even 147) (hm : 147 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 147 :=
  absurd hE (by decide)
private theorem exists_148 (hE : Even 148) (hm : 148 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 148 :=
  ⟨11, 137, by norm_num, by norm_num, by norm_num⟩
private theorem exists_149 (hE : Even 149) (hm : 149 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 149 :=
  absurd hE (by decide)
private theorem exists_150 (hE : Even 150) (hm : 150 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 150 :=
  absurd hm (by decide)
private theorem exists_151 (hE : Even 151) (hm : 151 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 151 :=
  absurd hE (by decide)
private theorem exists_152 (hE : Even 152) (hm : 152 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 152 :=
  ⟨3, 149, by norm_num, by norm_num, by norm_num⟩
private theorem exists_153 (hE : Even 153) (hm : 153 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 153 :=
  absurd hE (by decide)
private theorem exists_block_4_23 (n : ℕ) (hlo : 4 ≤ n) (hhi : n ≤ 23) (hE : Even n) (hm : n % 4 = 0) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n := by
  interval_cases n
  · exact exists_4 hE hm
  · exact exists_5 hE hm
  · exact exists_6 hE hm
  · exact exists_7 hE hm
  · exact exists_8 hE hm
  · exact exists_9 hE hm
  · exact exists_10 hE hm
  · exact exists_11 hE hm
  · exact exists_12 hE hm
  · exact exists_13 hE hm
  · exact exists_14 hE hm
  · exact exists_15 hE hm
  · exact exists_16 hE hm
  · exact exists_17 hE hm
  · exact exists_18 hE hm
  · exact exists_19 hE hm
  · exact exists_20 hE hm
  · exact exists_21 hE hm
  · exact exists_22 hE hm
  · exact exists_23 hE hm
private theorem exists_block_24_43 (n : ℕ) (hlo : 24 ≤ n) (hhi : n ≤ 43) (hE : Even n) (hm : n % 4 = 0) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n := by
  interval_cases n
  · exact exists_24 hE hm
  · exact exists_25 hE hm
  · exact exists_26 hE hm
  · exact exists_27 hE hm
  · exact exists_28 hE hm
  · exact exists_29 hE hm
  · exact exists_30 hE hm
  · exact exists_31 hE hm
  · exact exists_32 hE hm
  · exact exists_33 hE hm
  · exact exists_34 hE hm
  · exact exists_35 hE hm
  · exact exists_36 hE hm
  · exact exists_37 hE hm
  · exact exists_38 hE hm
  · exact exists_39 hE hm
  · exact exists_40 hE hm
  · exact exists_41 hE hm
  · exact exists_42 hE hm
  · exact exists_43 hE hm
private theorem exists_block_44_63 (n : ℕ) (hlo : 44 ≤ n) (hhi : n ≤ 63) (hE : Even n) (hm : n % 4 = 0) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n := by
  interval_cases n
  · exact exists_44 hE hm
  · exact exists_45 hE hm
  · exact exists_46 hE hm
  · exact exists_47 hE hm
  · exact exists_48 hE hm
  · exact exists_49 hE hm
  · exact exists_50 hE hm
  · exact exists_51 hE hm
  · exact exists_52 hE hm
  · exact exists_53 hE hm
  · exact exists_54 hE hm
  · exact exists_55 hE hm
  · exact exists_56 hE hm
  · exact exists_57 hE hm
  · exact exists_58 hE hm
  · exact exists_59 hE hm
  · exact exists_60 hE hm
  · exact exists_61 hE hm
  · exact exists_62 hE hm
  · exact exists_63 hE hm
private theorem exists_block_64_83 (n : ℕ) (hlo : 64 ≤ n) (hhi : n ≤ 83) (hE : Even n) (hm : n % 4 = 0) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n := by
  interval_cases n
  · exact exists_64 hE hm
  · exact exists_65 hE hm
  · exact exists_66 hE hm
  · exact exists_67 hE hm
  · exact exists_68 hE hm
  · exact exists_69 hE hm
  · exact exists_70 hE hm
  · exact exists_71 hE hm
  · exact exists_72 hE hm
  · exact exists_73 hE hm
  · exact exists_74 hE hm
  · exact exists_75 hE hm
  · exact exists_76 hE hm
  · exact exists_77 hE hm
  · exact exists_78 hE hm
  · exact exists_79 hE hm
  · exact exists_80 hE hm
  · exact exists_81 hE hm
  · exact exists_82 hE hm
  · exact exists_83 hE hm
private theorem exists_block_84_103 (n : ℕ) (hlo : 84 ≤ n) (hhi : n ≤ 103) (hE : Even n) (hm : n % 4 = 0) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n := by
  interval_cases n
  · exact exists_84 hE hm
  · exact exists_85 hE hm
  · exact exists_86 hE hm
  · exact exists_87 hE hm
  · exact exists_88 hE hm
  · exact exists_89 hE hm
  · exact exists_90 hE hm
  · exact exists_91 hE hm
  · exact exists_92 hE hm
  · exact exists_93 hE hm
  · exact exists_94 hE hm
  · exact exists_95 hE hm
  · exact exists_96 hE hm
  · exact exists_97 hE hm
  · exact exists_98 hE hm
  · exact exists_99 hE hm
  · exact exists_100 hE hm
  · exact exists_101 hE hm
  · exact exists_102 hE hm
  · exact exists_103 hE hm
private theorem exists_block_104_123 (n : ℕ) (hlo : 104 ≤ n) (hhi : n ≤ 123) (hE : Even n) (hm : n % 4 = 0) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n := by
  interval_cases n
  · exact exists_104 hE hm
  · exact exists_105 hE hm
  · exact exists_106 hE hm
  · exact exists_107 hE hm
  · exact exists_108 hE hm
  · exact exists_109 hE hm
  · exact exists_110 hE hm
  · exact exists_111 hE hm
  · exact exists_112 hE hm
  · exact exists_113 hE hm
  · exact exists_114 hE hm
  · exact exists_115 hE hm
  · exact exists_116 hE hm
  · exact exists_117 hE hm
  · exact exists_118 hE hm
  · exact exists_119 hE hm
  · exact exists_120 hE hm
  · exact exists_121 hE hm
  · exact exists_122 hE hm
  · exact exists_123 hE hm
private theorem exists_block_124_143 (n : ℕ) (hlo : 124 ≤ n) (hhi : n ≤ 143) (hE : Even n) (hm : n % 4 = 0) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n := by
  interval_cases n
  · exact exists_124 hE hm
  · exact exists_125 hE hm
  · exact exists_126 hE hm
  · exact exists_127 hE hm
  · exact exists_128 hE hm
  · exact exists_129 hE hm
  · exact exists_130 hE hm
  · exact exists_131 hE hm
  · exact exists_132 hE hm
  · exact exists_133 hE hm
  · exact exists_134 hE hm
  · exact exists_135 hE hm
  · exact exists_136 hE hm
  · exact exists_137 hE hm
  · exact exists_138 hE hm
  · exact exists_139 hE hm
  · exact exists_140 hE hm
  · exact exists_141 hE hm
  · exact exists_142 hE hm
  · exact exists_143 hE hm
private theorem exists_block_144_153 (n : ℕ) (hlo : 144 ≤ n) (hhi : n ≤ 153) (hE : Even n) (hm : n % 4 = 0) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n := by
  interval_cases n
  · exact exists_144 hE hm
  · exact exists_145 hE hm
  · exact exists_146 hE hm
  · exact exists_147 hE hm
  · exact exists_148 hE hm
  · exact exists_149 hE hm
  · exact exists_150 hE hm
  · exact exists_151 hE hm
  · exact exists_152 hE hm
  · exact exists_153 hE hm

private theorem exists_of_range (n : ℕ) (hn : 3 < n) (hN : n ≤ 153) (hE : Even n) (hm : n % 4 = 0) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n := by
  rcases Nat.lt_or_ge n 24 with h24 | h24
  · exact exists_block_4_23 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h24) hE hm
  rcases Nat.lt_or_ge n 44 with h44 | h44
  · exact exists_block_24_43 n h24 (Nat.lt_succ_iff.mp h44) hE hm
  rcases Nat.lt_or_ge n 64 with h64 | h64
  · exact exists_block_44_63 n h44 (Nat.lt_succ_iff.mp h64) hE hm
  rcases Nat.lt_or_ge n 84 with h84 | h84
  · exact exists_block_64_83 n h64 (Nat.lt_succ_iff.mp h84) hE hm
  rcases Nat.lt_or_ge n 104 with h104 | h104
  · exact exists_block_84_103 n h84 (Nat.lt_succ_iff.mp h104) hE hm
  rcases Nat.lt_or_ge n 124 with h124 | h124
  · exact exists_block_104_123 n h104 (Nat.lt_succ_iff.mp h124) hE hm
  rcases Nat.lt_or_ge n 144 with h144 | h144
  · exact exists_block_124_143 n h124 (Nat.lt_succ_iff.mp h144) hE hm
  exact exists_block_144_153 n h144 hN hE hm

def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → n ≤ 153 → Even n → n % 4 = 0 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n

def H2 : Prop :=
  ∀ n : ℕ, 153 < n → Even n → n % 4 = 0 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n

theorem H1_holds : H1 := by
  intro n hn hN hE hm
  exact exists_of_range n hn hN hE hm

theorem main : H1 → H2 → OMA.R_oeis_a083338_R1_H1_R1.H1 := by
  intro h1 h2 n hE hl hm
  rcases Nat.lt_or_ge 153 n with h | h
  · exact h2 n h hE hm
  · exact h1 n hl h hE hm

end OMA.R_oeis_a083338_R1_H1_R1_H1_R1
