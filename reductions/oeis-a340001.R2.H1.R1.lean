import OMAReductions.R_oeis_a340001_R2
import Mathlib

/-
  Explicit distinct-prime Goldbach witnesses for even r with 8 ≤ r ≤ 350 of H1 of oeis-a340001.R2.
  The leftover is the same statement for 350 < r ≤ 4 * 10^18.
-/

namespace OMA.R_oeis_a340001_R2_H1_R1

private theorem exists_8 (he : Even 8) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 8 :=
  ⟨3, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9 (he : Even 9) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 9 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_10 (he : Even 10) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 10 :=
  ⟨3, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_11 (he : Even 11) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 11 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_12 (he : Even 12) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 12 :=
  ⟨5, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_13 (he : Even 13) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 13 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_14 (he : Even 14) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 14 :=
  ⟨3, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_15 (he : Even 15) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 15 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_16 (he : Even 16) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 16 :=
  ⟨3, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17 (he : Even 17) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 17 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_18 (he : Even 18) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 18 :=
  ⟨5, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_19 (he : Even 19) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 19 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_20 (he : Even 20) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 20 :=
  ⟨3, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_21 (he : Even 21) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 21 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_22 (he : Even 22) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 22 :=
  ⟨3, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_23 (he : Even 23) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 23 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_24 (he : Even 24) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 24 :=
  ⟨5, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_25 (he : Even 25) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 25 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_26 (he : Even 26) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 26 :=
  ⟨3, 23, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_27 (he : Even 27) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 27 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_28 (he : Even 28) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 28 :=
  ⟨5, 23, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_29 (he : Even 29) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 29 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_30 (he : Even 30) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 30 :=
  ⟨7, 23, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_31 (he : Even 31) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 31 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_32 (he : Even 32) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 32 :=
  ⟨3, 29, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_33 (he : Even 33) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 33 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_34 (he : Even 34) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 34 :=
  ⟨3, 31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_35 (he : Even 35) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 35 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_36 (he : Even 36) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 36 :=
  ⟨5, 31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_37 (he : Even 37) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 37 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_38 (he : Even 38) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 38 :=
  ⟨7, 31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_39 (he : Even 39) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 39 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_40 (he : Even 40) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 40 :=
  ⟨3, 37, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_41 (he : Even 41) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 41 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_42 (he : Even 42) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 42 :=
  ⟨5, 37, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_43 (he : Even 43) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 43 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_44 (he : Even 44) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 44 :=
  ⟨3, 41, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_45 (he : Even 45) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 45 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_46 (he : Even 46) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 46 :=
  ⟨3, 43, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_47 (he : Even 47) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 47 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_48 (he : Even 48) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 48 :=
  ⟨5, 43, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_49 (he : Even 49) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 49 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_50 (he : Even 50) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 50 :=
  ⟨3, 47, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_51 (he : Even 51) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 51 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_52 (he : Even 52) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 52 :=
  ⟨5, 47, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_53 (he : Even 53) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 53 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_54 (he : Even 54) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 54 :=
  ⟨7, 47, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_55 (he : Even 55) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 55 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_56 (he : Even 56) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 56 :=
  ⟨3, 53, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_57 (he : Even 57) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 57 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_58 (he : Even 58) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 58 :=
  ⟨5, 53, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_59 (he : Even 59) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 59 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_60 (he : Even 60) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 60 :=
  ⟨7, 53, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_61 (he : Even 61) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 61 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_62 (he : Even 62) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 62 :=
  ⟨3, 59, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_63 (he : Even 63) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 63 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_64 (he : Even 64) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 64 :=
  ⟨3, 61, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65 (he : Even 65) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 65 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_66 (he : Even 66) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 66 :=
  ⟨5, 61, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_67 (he : Even 67) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 67 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_68 (he : Even 68) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 68 :=
  ⟨7, 61, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_69 (he : Even 69) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 69 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_70 (he : Even 70) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 70 :=
  ⟨3, 67, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_71 (he : Even 71) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 71 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_72 (he : Even 72) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 72 :=
  ⟨5, 67, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_73 (he : Even 73) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 73 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_74 (he : Even 74) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 74 :=
  ⟨3, 71, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_75 (he : Even 75) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 75 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_76 (he : Even 76) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 76 :=
  ⟨3, 73, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_77 (he : Even 77) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 77 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_78 (he : Even 78) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 78 :=
  ⟨5, 73, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_79 (he : Even 79) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 79 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_80 (he : Even 80) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 80 :=
  ⟨7, 73, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_81 (he : Even 81) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 81 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_82 (he : Even 82) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 82 :=
  ⟨3, 79, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_83 (he : Even 83) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 83 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_84 (he : Even 84) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 84 :=
  ⟨5, 79, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_85 (he : Even 85) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 85 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_86 (he : Even 86) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 86 :=
  ⟨3, 83, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_87 (he : Even 87) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 87 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_88 (he : Even 88) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 88 :=
  ⟨5, 83, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_89 (he : Even 89) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 89 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_90 (he : Even 90) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 90 :=
  ⟨7, 83, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_91 (he : Even 91) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 91 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_92 (he : Even 92) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 92 :=
  ⟨3, 89, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_93 (he : Even 93) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 93 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_94 (he : Even 94) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 94 :=
  ⟨5, 89, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_95 (he : Even 95) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 95 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_96 (he : Even 96) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 96 :=
  ⟨7, 89, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_97 (he : Even 97) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 97 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_98 (he : Even 98) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 98 :=
  ⟨19, 79, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_99 (he : Even 99) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 99 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_100 (he : Even 100) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 100 :=
  ⟨3, 97, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_101 (he : Even 101) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 101 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_102 (he : Even 102) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 102 :=
  ⟨5, 97, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_103 (he : Even 103) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 103 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_104 (he : Even 104) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 104 :=
  ⟨3, 101, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_105 (he : Even 105) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 105 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_106 (he : Even 106) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 106 :=
  ⟨3, 103, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_107 (he : Even 107) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 107 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_108 (he : Even 108) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 108 :=
  ⟨5, 103, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_109 (he : Even 109) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 109 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_110 (he : Even 110) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 110 :=
  ⟨3, 107, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_111 (he : Even 111) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 111 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_112 (he : Even 112) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 112 :=
  ⟨3, 109, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_113 (he : Even 113) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 113 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_114 (he : Even 114) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 114 :=
  ⟨5, 109, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_115 (he : Even 115) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 115 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_116 (he : Even 116) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 116 :=
  ⟨3, 113, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_117 (he : Even 117) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 117 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_118 (he : Even 118) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 118 :=
  ⟨5, 113, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_119 (he : Even 119) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 119 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_120 (he : Even 120) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 120 :=
  ⟨7, 113, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_121 (he : Even 121) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 121 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_122 (he : Even 122) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 122 :=
  ⟨13, 109, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_123 (he : Even 123) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 123 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_124 (he : Even 124) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 124 :=
  ⟨11, 113, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_125 (he : Even 125) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 125 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_126 (he : Even 126) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 126 :=
  ⟨13, 113, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_127 (he : Even 127) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 127 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_128 (he : Even 128) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 128 :=
  ⟨19, 109, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_129 (he : Even 129) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 129 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_130 (he : Even 130) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 130 :=
  ⟨3, 127, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_131 (he : Even 131) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 131 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_132 (he : Even 132) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 132 :=
  ⟨5, 127, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_133 (he : Even 133) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 133 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_134 (he : Even 134) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 134 :=
  ⟨3, 131, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_135 (he : Even 135) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 135 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_136 (he : Even 136) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 136 :=
  ⟨5, 131, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_137 (he : Even 137) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 137 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_138 (he : Even 138) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 138 :=
  ⟨7, 131, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_139 (he : Even 139) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 139 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_140 (he : Even 140) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 140 :=
  ⟨3, 137, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_141 (he : Even 141) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 141 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_142 (he : Even 142) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 142 :=
  ⟨3, 139, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_143 (he : Even 143) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 143 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_144 (he : Even 144) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 144 :=
  ⟨5, 139, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_145 (he : Even 145) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 145 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_146 (he : Even 146) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 146 :=
  ⟨7, 139, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_147 (he : Even 147) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 147 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_148 (he : Even 148) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 148 :=
  ⟨11, 137, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_149 (he : Even 149) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 149 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_150 (he : Even 150) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 150 :=
  ⟨11, 139, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_151 (he : Even 151) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 151 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_152 (he : Even 152) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 152 :=
  ⟨3, 149, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_153 (he : Even 153) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 153 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_154 (he : Even 154) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 154 :=
  ⟨3, 151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_155 (he : Even 155) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 155 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_156 (he : Even 156) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 156 :=
  ⟨5, 151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_157 (he : Even 157) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 157 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_158 (he : Even 158) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 158 :=
  ⟨7, 151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_159 (he : Even 159) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 159 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_160 (he : Even 160) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 160 :=
  ⟨3, 157, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_161 (he : Even 161) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 161 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_162 (he : Even 162) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 162 :=
  ⟨5, 157, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_163 (he : Even 163) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 163 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_164 (he : Even 164) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 164 :=
  ⟨7, 157, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_165 (he : Even 165) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 165 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_166 (he : Even 166) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 166 :=
  ⟨3, 163, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_167 (he : Even 167) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 167 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_168 (he : Even 168) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 168 :=
  ⟨5, 163, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_169 (he : Even 169) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 169 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_170 (he : Even 170) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 170 :=
  ⟨3, 167, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_171 (he : Even 171) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 171 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_172 (he : Even 172) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 172 :=
  ⟨5, 167, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_173 (he : Even 173) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 173 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_174 (he : Even 174) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 174 :=
  ⟨7, 167, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_175 (he : Even 175) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 175 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_176 (he : Even 176) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 176 :=
  ⟨3, 173, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_177 (he : Even 177) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 177 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_178 (he : Even 178) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 178 :=
  ⟨5, 173, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_179 (he : Even 179) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 179 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_180 (he : Even 180) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 180 :=
  ⟨7, 173, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_181 (he : Even 181) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 181 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_182 (he : Even 182) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 182 :=
  ⟨3, 179, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_183 (he : Even 183) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 183 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_184 (he : Even 184) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 184 :=
  ⟨3, 181, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_185 (he : Even 185) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 185 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_186 (he : Even 186) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 186 :=
  ⟨5, 181, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_187 (he : Even 187) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 187 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_188 (he : Even 188) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 188 :=
  ⟨7, 181, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_189 (he : Even 189) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 189 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_190 (he : Even 190) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 190 :=
  ⟨11, 179, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_191 (he : Even 191) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 191 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_192 (he : Even 192) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 192 :=
  ⟨11, 181, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_193 (he : Even 193) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 193 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_194 (he : Even 194) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 194 :=
  ⟨3, 191, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_195 (he : Even 195) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 195 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_196 (he : Even 196) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 196 :=
  ⟨3, 193, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_197 (he : Even 197) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 197 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_198 (he : Even 198) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 198 :=
  ⟨5, 193, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_199 (he : Even 199) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 199 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_200 (he : Even 200) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 200 :=
  ⟨3, 197, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_201 (he : Even 201) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 201 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_202 (he : Even 202) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 202 :=
  ⟨3, 199, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_203 (he : Even 203) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 203 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_204 (he : Even 204) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 204 :=
  ⟨5, 199, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_205 (he : Even 205) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 205 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_206 (he : Even 206) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 206 :=
  ⟨7, 199, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_207 (he : Even 207) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 207 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_208 (he : Even 208) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 208 :=
  ⟨11, 197, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_209 (he : Even 209) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 209 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_210 (he : Even 210) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 210 :=
  ⟨11, 199, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_211 (he : Even 211) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 211 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_212 (he : Even 212) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 212 :=
  ⟨13, 199, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_213 (he : Even 213) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 213 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_214 (he : Even 214) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 214 :=
  ⟨3, 211, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_215 (he : Even 215) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 215 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_216 (he : Even 216) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 216 :=
  ⟨5, 211, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_217 (he : Even 217) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 217 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_218 (he : Even 218) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 218 :=
  ⟨7, 211, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_219 (he : Even 219) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 219 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_220 (he : Even 220) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 220 :=
  ⟨23, 197, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_221 (he : Even 221) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 221 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_222 (he : Even 222) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 222 :=
  ⟨11, 211, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_223 (he : Even 223) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 223 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_224 (he : Even 224) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 224 :=
  ⟨13, 211, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_225 (he : Even 225) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 225 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_226 (he : Even 226) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 226 :=
  ⟨3, 223, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_227 (he : Even 227) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 227 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_228 (he : Even 228) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 228 :=
  ⟨5, 223, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_229 (he : Even 229) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 229 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_230 (he : Even 230) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 230 :=
  ⟨3, 227, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_231 (he : Even 231) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 231 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_232 (he : Even 232) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 232 :=
  ⟨3, 229, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_233 (he : Even 233) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 233 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_234 (he : Even 234) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 234 :=
  ⟨5, 229, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_235 (he : Even 235) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 235 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_236 (he : Even 236) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 236 :=
  ⟨3, 233, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_237 (he : Even 237) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 237 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_238 (he : Even 238) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 238 :=
  ⟨5, 233, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_239 (he : Even 239) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 239 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_240 (he : Even 240) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 240 :=
  ⟨7, 233, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_241 (he : Even 241) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 241 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_242 (he : Even 242) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 242 :=
  ⟨3, 239, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_243 (he : Even 243) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 243 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_244 (he : Even 244) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 244 :=
  ⟨3, 241, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_245 (he : Even 245) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 245 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_246 (he : Even 246) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 246 :=
  ⟨5, 241, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_247 (he : Even 247) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 247 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_248 (he : Even 248) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 248 :=
  ⟨7, 241, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_249 (he : Even 249) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 249 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_250 (he : Even 250) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 250 :=
  ⟨11, 239, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_251 (he : Even 251) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 251 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_252 (he : Even 252) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 252 :=
  ⟨11, 241, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_253 (he : Even 253) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 253 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_254 (he : Even 254) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 254 :=
  ⟨3, 251, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_255 (he : Even 255) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 255 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_256 (he : Even 256) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 256 :=
  ⟨5, 251, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_257 (he : Even 257) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 257 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_258 (he : Even 258) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 258 :=
  ⟨7, 251, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_259 (he : Even 259) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 259 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_260 (he : Even 260) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 260 :=
  ⟨3, 257, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_261 (he : Even 261) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 261 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_262 (he : Even 262) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 262 :=
  ⟨5, 257, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_263 (he : Even 263) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 263 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_264 (he : Even 264) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 264 :=
  ⟨7, 257, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_265 (he : Even 265) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 265 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_266 (he : Even 266) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 266 :=
  ⟨3, 263, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_267 (he : Even 267) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 267 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_268 (he : Even 268) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 268 :=
  ⟨5, 263, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_269 (he : Even 269) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 269 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_270 (he : Even 270) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 270 :=
  ⟨7, 263, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_271 (he : Even 271) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 271 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_272 (he : Even 272) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 272 :=
  ⟨3, 269, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_273 (he : Even 273) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 273 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_274 (he : Even 274) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 274 :=
  ⟨3, 271, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_275 (he : Even 275) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 275 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_276 (he : Even 276) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 276 :=
  ⟨5, 271, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_277 (he : Even 277) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 277 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_278 (he : Even 278) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 278 :=
  ⟨7, 271, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_279 (he : Even 279) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 279 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_280 (he : Even 280) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 280 :=
  ⟨3, 277, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_281 (he : Even 281) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 281 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_282 (he : Even 282) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 282 :=
  ⟨5, 277, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_283 (he : Even 283) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 283 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_284 (he : Even 284) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 284 :=
  ⟨3, 281, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_285 (he : Even 285) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 285 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_286 (he : Even 286) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 286 :=
  ⟨3, 283, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_287 (he : Even 287) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 287 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_288 (he : Even 288) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 288 :=
  ⟨5, 283, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_289 (he : Even 289) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 289 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_290 (he : Even 290) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 290 :=
  ⟨7, 283, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_291 (he : Even 291) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 291 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_292 (he : Even 292) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 292 :=
  ⟨11, 281, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_293 (he : Even 293) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 293 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_294 (he : Even 294) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 294 :=
  ⟨11, 283, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_295 (he : Even 295) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 295 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_296 (he : Even 296) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 296 :=
  ⟨3, 293, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_297 (he : Even 297) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 297 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_298 (he : Even 298) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 298 :=
  ⟨5, 293, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_299 (he : Even 299) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 299 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_300 (he : Even 300) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 300 :=
  ⟨7, 293, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_301 (he : Even 301) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 301 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_302 (he : Even 302) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 302 :=
  ⟨19, 283, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_303 (he : Even 303) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 303 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_304 (he : Even 304) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 304 :=
  ⟨11, 293, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_305 (he : Even 305) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 305 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_306 (he : Even 306) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 306 :=
  ⟨13, 293, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_307 (he : Even 307) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 307 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_308 (he : Even 308) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 308 :=
  ⟨31, 277, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_309 (he : Even 309) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 309 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_310 (he : Even 310) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 310 :=
  ⟨3, 307, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_311 (he : Even 311) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 311 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_312 (he : Even 312) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 312 :=
  ⟨5, 307, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_313 (he : Even 313) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 313 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_314 (he : Even 314) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 314 :=
  ⟨3, 311, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_315 (he : Even 315) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 315 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_316 (he : Even 316) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 316 :=
  ⟨3, 313, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_317 (he : Even 317) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 317 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_318 (he : Even 318) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 318 :=
  ⟨5, 313, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_319 (he : Even 319) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 319 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_320 (he : Even 320) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 320 :=
  ⟨3, 317, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_321 (he : Even 321) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 321 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_322 (he : Even 322) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 322 :=
  ⟨5, 317, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_323 (he : Even 323) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 323 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_324 (he : Even 324) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 324 :=
  ⟨7, 317, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_325 (he : Even 325) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 325 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_326 (he : Even 326) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 326 :=
  ⟨13, 313, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_327 (he : Even 327) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 327 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_328 (he : Even 328) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 328 :=
  ⟨11, 317, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_329 (he : Even 329) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 329 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_330 (he : Even 330) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 330 :=
  ⟨13, 317, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_331 (he : Even 331) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 331 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_332 (he : Even 332) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 332 :=
  ⟨19, 313, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_333 (he : Even 333) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 333 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_334 (he : Even 334) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 334 :=
  ⟨3, 331, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_335 (he : Even 335) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 335 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_336 (he : Even 336) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 336 :=
  ⟨5, 331, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_337 (he : Even 337) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 337 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_338 (he : Even 338) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 338 :=
  ⟨7, 331, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_339 (he : Even 339) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 339 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_340 (he : Even 340) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 340 :=
  ⟨3, 337, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_341 (he : Even 341) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 341 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_342 (he : Even 342) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 342 :=
  ⟨5, 337, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343 (he : Even 343) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 343 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_344 (he : Even 344) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 344 :=
  ⟨7, 337, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_345 (he : Even 345) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 345 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_346 (he : Even 346) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 346 :=
  ⟨29, 317, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_347 (he : Even 347) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 347 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_348 (he : Even 348) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 348 :=
  ⟨11, 337, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_349 (he : Even 349) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 349 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_350 (he : Even 350) : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = 350 :=
  ⟨3, 347, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_8_27 (r : ℕ) (hlo : 8 ≤ r) (hhi : r ≤ 27) (he : Even r) :
    ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = r := by
  interval_cases r
  · exact exists_8 he
  · exact exists_9 he
  · exact exists_10 he
  · exact exists_11 he
  · exact exists_12 he
  · exact exists_13 he
  · exact exists_14 he
  · exact exists_15 he
  · exact exists_16 he
  · exact exists_17 he
  · exact exists_18 he
  · exact exists_19 he
  · exact exists_20 he
  · exact exists_21 he
  · exact exists_22 he
  · exact exists_23 he
  · exact exists_24 he
  · exact exists_25 he
  · exact exists_26 he
  · exact exists_27 he
private theorem exists_block_28_47 (r : ℕ) (hlo : 28 ≤ r) (hhi : r ≤ 47) (he : Even r) :
    ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = r := by
  interval_cases r
  · exact exists_28 he
  · exact exists_29 he
  · exact exists_30 he
  · exact exists_31 he
  · exact exists_32 he
  · exact exists_33 he
  · exact exists_34 he
  · exact exists_35 he
  · exact exists_36 he
  · exact exists_37 he
  · exact exists_38 he
  · exact exists_39 he
  · exact exists_40 he
  · exact exists_41 he
  · exact exists_42 he
  · exact exists_43 he
  · exact exists_44 he
  · exact exists_45 he
  · exact exists_46 he
  · exact exists_47 he
private theorem exists_block_48_67 (r : ℕ) (hlo : 48 ≤ r) (hhi : r ≤ 67) (he : Even r) :
    ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = r := by
  interval_cases r
  · exact exists_48 he
  · exact exists_49 he
  · exact exists_50 he
  · exact exists_51 he
  · exact exists_52 he
  · exact exists_53 he
  · exact exists_54 he
  · exact exists_55 he
  · exact exists_56 he
  · exact exists_57 he
  · exact exists_58 he
  · exact exists_59 he
  · exact exists_60 he
  · exact exists_61 he
  · exact exists_62 he
  · exact exists_63 he
  · exact exists_64 he
  · exact exists_65 he
  · exact exists_66 he
  · exact exists_67 he
private theorem exists_block_68_87 (r : ℕ) (hlo : 68 ≤ r) (hhi : r ≤ 87) (he : Even r) :
    ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = r := by
  interval_cases r
  · exact exists_68 he
  · exact exists_69 he
  · exact exists_70 he
  · exact exists_71 he
  · exact exists_72 he
  · exact exists_73 he
  · exact exists_74 he
  · exact exists_75 he
  · exact exists_76 he
  · exact exists_77 he
  · exact exists_78 he
  · exact exists_79 he
  · exact exists_80 he
  · exact exists_81 he
  · exact exists_82 he
  · exact exists_83 he
  · exact exists_84 he
  · exact exists_85 he
  · exact exists_86 he
  · exact exists_87 he
private theorem exists_block_88_107 (r : ℕ) (hlo : 88 ≤ r) (hhi : r ≤ 107) (he : Even r) :
    ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = r := by
  interval_cases r
  · exact exists_88 he
  · exact exists_89 he
  · exact exists_90 he
  · exact exists_91 he
  · exact exists_92 he
  · exact exists_93 he
  · exact exists_94 he
  · exact exists_95 he
  · exact exists_96 he
  · exact exists_97 he
  · exact exists_98 he
  · exact exists_99 he
  · exact exists_100 he
  · exact exists_101 he
  · exact exists_102 he
  · exact exists_103 he
  · exact exists_104 he
  · exact exists_105 he
  · exact exists_106 he
  · exact exists_107 he
private theorem exists_block_108_127 (r : ℕ) (hlo : 108 ≤ r) (hhi : r ≤ 127) (he : Even r) :
    ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = r := by
  interval_cases r
  · exact exists_108 he
  · exact exists_109 he
  · exact exists_110 he
  · exact exists_111 he
  · exact exists_112 he
  · exact exists_113 he
  · exact exists_114 he
  · exact exists_115 he
  · exact exists_116 he
  · exact exists_117 he
  · exact exists_118 he
  · exact exists_119 he
  · exact exists_120 he
  · exact exists_121 he
  · exact exists_122 he
  · exact exists_123 he
  · exact exists_124 he
  · exact exists_125 he
  · exact exists_126 he
  · exact exists_127 he
private theorem exists_block_128_147 (r : ℕ) (hlo : 128 ≤ r) (hhi : r ≤ 147) (he : Even r) :
    ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = r := by
  interval_cases r
  · exact exists_128 he
  · exact exists_129 he
  · exact exists_130 he
  · exact exists_131 he
  · exact exists_132 he
  · exact exists_133 he
  · exact exists_134 he
  · exact exists_135 he
  · exact exists_136 he
  · exact exists_137 he
  · exact exists_138 he
  · exact exists_139 he
  · exact exists_140 he
  · exact exists_141 he
  · exact exists_142 he
  · exact exists_143 he
  · exact exists_144 he
  · exact exists_145 he
  · exact exists_146 he
  · exact exists_147 he
private theorem exists_block_148_167 (r : ℕ) (hlo : 148 ≤ r) (hhi : r ≤ 167) (he : Even r) :
    ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = r := by
  interval_cases r
  · exact exists_148 he
  · exact exists_149 he
  · exact exists_150 he
  · exact exists_151 he
  · exact exists_152 he
  · exact exists_153 he
  · exact exists_154 he
  · exact exists_155 he
  · exact exists_156 he
  · exact exists_157 he
  · exact exists_158 he
  · exact exists_159 he
  · exact exists_160 he
  · exact exists_161 he
  · exact exists_162 he
  · exact exists_163 he
  · exact exists_164 he
  · exact exists_165 he
  · exact exists_166 he
  · exact exists_167 he
private theorem exists_block_168_187 (r : ℕ) (hlo : 168 ≤ r) (hhi : r ≤ 187) (he : Even r) :
    ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = r := by
  interval_cases r
  · exact exists_168 he
  · exact exists_169 he
  · exact exists_170 he
  · exact exists_171 he
  · exact exists_172 he
  · exact exists_173 he
  · exact exists_174 he
  · exact exists_175 he
  · exact exists_176 he
  · exact exists_177 he
  · exact exists_178 he
  · exact exists_179 he
  · exact exists_180 he
  · exact exists_181 he
  · exact exists_182 he
  · exact exists_183 he
  · exact exists_184 he
  · exact exists_185 he
  · exact exists_186 he
  · exact exists_187 he
private theorem exists_block_188_207 (r : ℕ) (hlo : 188 ≤ r) (hhi : r ≤ 207) (he : Even r) :
    ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = r := by
  interval_cases r
  · exact exists_188 he
  · exact exists_189 he
  · exact exists_190 he
  · exact exists_191 he
  · exact exists_192 he
  · exact exists_193 he
  · exact exists_194 he
  · exact exists_195 he
  · exact exists_196 he
  · exact exists_197 he
  · exact exists_198 he
  · exact exists_199 he
  · exact exists_200 he
  · exact exists_201 he
  · exact exists_202 he
  · exact exists_203 he
  · exact exists_204 he
  · exact exists_205 he
  · exact exists_206 he
  · exact exists_207 he
private theorem exists_block_208_227 (r : ℕ) (hlo : 208 ≤ r) (hhi : r ≤ 227) (he : Even r) :
    ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = r := by
  interval_cases r
  · exact exists_208 he
  · exact exists_209 he
  · exact exists_210 he
  · exact exists_211 he
  · exact exists_212 he
  · exact exists_213 he
  · exact exists_214 he
  · exact exists_215 he
  · exact exists_216 he
  · exact exists_217 he
  · exact exists_218 he
  · exact exists_219 he
  · exact exists_220 he
  · exact exists_221 he
  · exact exists_222 he
  · exact exists_223 he
  · exact exists_224 he
  · exact exists_225 he
  · exact exists_226 he
  · exact exists_227 he
private theorem exists_block_228_247 (r : ℕ) (hlo : 228 ≤ r) (hhi : r ≤ 247) (he : Even r) :
    ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = r := by
  interval_cases r
  · exact exists_228 he
  · exact exists_229 he
  · exact exists_230 he
  · exact exists_231 he
  · exact exists_232 he
  · exact exists_233 he
  · exact exists_234 he
  · exact exists_235 he
  · exact exists_236 he
  · exact exists_237 he
  · exact exists_238 he
  · exact exists_239 he
  · exact exists_240 he
  · exact exists_241 he
  · exact exists_242 he
  · exact exists_243 he
  · exact exists_244 he
  · exact exists_245 he
  · exact exists_246 he
  · exact exists_247 he
private theorem exists_block_248_267 (r : ℕ) (hlo : 248 ≤ r) (hhi : r ≤ 267) (he : Even r) :
    ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = r := by
  interval_cases r
  · exact exists_248 he
  · exact exists_249 he
  · exact exists_250 he
  · exact exists_251 he
  · exact exists_252 he
  · exact exists_253 he
  · exact exists_254 he
  · exact exists_255 he
  · exact exists_256 he
  · exact exists_257 he
  · exact exists_258 he
  · exact exists_259 he
  · exact exists_260 he
  · exact exists_261 he
  · exact exists_262 he
  · exact exists_263 he
  · exact exists_264 he
  · exact exists_265 he
  · exact exists_266 he
  · exact exists_267 he
private theorem exists_block_268_287 (r : ℕ) (hlo : 268 ≤ r) (hhi : r ≤ 287) (he : Even r) :
    ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = r := by
  interval_cases r
  · exact exists_268 he
  · exact exists_269 he
  · exact exists_270 he
  · exact exists_271 he
  · exact exists_272 he
  · exact exists_273 he
  · exact exists_274 he
  · exact exists_275 he
  · exact exists_276 he
  · exact exists_277 he
  · exact exists_278 he
  · exact exists_279 he
  · exact exists_280 he
  · exact exists_281 he
  · exact exists_282 he
  · exact exists_283 he
  · exact exists_284 he
  · exact exists_285 he
  · exact exists_286 he
  · exact exists_287 he
private theorem exists_block_288_307 (r : ℕ) (hlo : 288 ≤ r) (hhi : r ≤ 307) (he : Even r) :
    ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = r := by
  interval_cases r
  · exact exists_288 he
  · exact exists_289 he
  · exact exists_290 he
  · exact exists_291 he
  · exact exists_292 he
  · exact exists_293 he
  · exact exists_294 he
  · exact exists_295 he
  · exact exists_296 he
  · exact exists_297 he
  · exact exists_298 he
  · exact exists_299 he
  · exact exists_300 he
  · exact exists_301 he
  · exact exists_302 he
  · exact exists_303 he
  · exact exists_304 he
  · exact exists_305 he
  · exact exists_306 he
  · exact exists_307 he
private theorem exists_block_308_327 (r : ℕ) (hlo : 308 ≤ r) (hhi : r ≤ 327) (he : Even r) :
    ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = r := by
  interval_cases r
  · exact exists_308 he
  · exact exists_309 he
  · exact exists_310 he
  · exact exists_311 he
  · exact exists_312 he
  · exact exists_313 he
  · exact exists_314 he
  · exact exists_315 he
  · exact exists_316 he
  · exact exists_317 he
  · exact exists_318 he
  · exact exists_319 he
  · exact exists_320 he
  · exact exists_321 he
  · exact exists_322 he
  · exact exists_323 he
  · exact exists_324 he
  · exact exists_325 he
  · exact exists_326 he
  · exact exists_327 he
private theorem exists_block_328_347 (r : ℕ) (hlo : 328 ≤ r) (hhi : r ≤ 347) (he : Even r) :
    ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = r := by
  interval_cases r
  · exact exists_328 he
  · exact exists_329 he
  · exact exists_330 he
  · exact exists_331 he
  · exact exists_332 he
  · exact exists_333 he
  · exact exists_334 he
  · exact exists_335 he
  · exact exists_336 he
  · exact exists_337 he
  · exact exists_338 he
  · exact exists_339 he
  · exact exists_340 he
  · exact exists_341 he
  · exact exists_342 he
  · exact exists_343 he
  · exact exists_344 he
  · exact exists_345 he
  · exact exists_346 he
  · exact exists_347 he
private theorem exists_block_348_350 (r : ℕ) (hlo : 348 ≤ r) (hhi : r ≤ 350) (he : Even r) :
    ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = r := by
  interval_cases r
  · exact exists_348 he
  · exact exists_349 he
  · exact exists_350 he

private theorem exists_of_range (r : ℕ) (hlo : 8 ≤ r) (hN : r ≤ 350) (he : Even r) :
    ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = r := by
  rcases Nat.lt_or_ge r 28 with h28 | h28
  · exact exists_block_8_27 r hlo (Nat.lt_succ_iff.mp h28) he
  rcases Nat.lt_or_ge r 48 with h48 | h48
  · exact exists_block_28_47 r h28 (Nat.lt_succ_iff.mp h48) he
  rcases Nat.lt_or_ge r 68 with h68 | h68
  · exact exists_block_48_67 r h48 (Nat.lt_succ_iff.mp h68) he
  rcases Nat.lt_or_ge r 88 with h88 | h88
  · exact exists_block_68_87 r h68 (Nat.lt_succ_iff.mp h88) he
  rcases Nat.lt_or_ge r 108 with h108 | h108
  · exact exists_block_88_107 r h88 (Nat.lt_succ_iff.mp h108) he
  rcases Nat.lt_or_ge r 128 with h128 | h128
  · exact exists_block_108_127 r h108 (Nat.lt_succ_iff.mp h128) he
  rcases Nat.lt_or_ge r 148 with h148 | h148
  · exact exists_block_128_147 r h128 (Nat.lt_succ_iff.mp h148) he
  rcases Nat.lt_or_ge r 168 with h168 | h168
  · exact exists_block_148_167 r h148 (Nat.lt_succ_iff.mp h168) he
  rcases Nat.lt_or_ge r 188 with h188 | h188
  · exact exists_block_168_187 r h168 (Nat.lt_succ_iff.mp h188) he
  rcases Nat.lt_or_ge r 208 with h208 | h208
  · exact exists_block_188_207 r h188 (Nat.lt_succ_iff.mp h208) he
  rcases Nat.lt_or_ge r 228 with h228 | h228
  · exact exists_block_208_227 r h208 (Nat.lt_succ_iff.mp h228) he
  rcases Nat.lt_or_ge r 248 with h248 | h248
  · exact exists_block_228_247 r h228 (Nat.lt_succ_iff.mp h248) he
  rcases Nat.lt_or_ge r 268 with h268 | h268
  · exact exists_block_248_267 r h248 (Nat.lt_succ_iff.mp h268) he
  rcases Nat.lt_or_ge r 288 with h288 | h288
  · exact exists_block_268_287 r h268 (Nat.lt_succ_iff.mp h288) he
  rcases Nat.lt_or_ge r 308 with h308 | h308
  · exact exists_block_288_307 r h288 (Nat.lt_succ_iff.mp h308) he
  rcases Nat.lt_or_ge r 328 with h328 | h328
  · exact exists_block_308_327 r h308 (Nat.lt_succ_iff.mp h328) he
  rcases Nat.lt_or_ge r 348 with h348 | h348
  · exact exists_block_328_347 r h328 (Nat.lt_succ_iff.mp h348) he
  exact exists_block_348_350 r h348 hN he

def H1 : Prop :=
  ∀ r : ℕ, Even r → 8 ≤ r → r ≤ 350 → ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = r

def H2 : Prop :=
  ∀ r : ℕ, Even r → 350 < r → r ≤ 4 * 10 ^ 18 → ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = r

theorem H1_holds : H1 := by
  intro r he hlo hhi
  exact exists_of_range r hlo hhi he

theorem main : H1 → H2 → OMA.R_oeis_a340001_R2.H1 := by
  intro h1 h2 r he hlo hhi
  rcases Nat.lt_or_ge 350 r with h | h
  · exact h2 r he h hhi
  · exact h1 r he hlo h

end OMA.R_oeis_a340001_R2_H1_R1
