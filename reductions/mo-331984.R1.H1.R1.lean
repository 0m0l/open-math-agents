import OMAReductions.R_mo_331984_R1
import Mathlib

/-
  Explicit Goldbach witnesses for even s with 4 ≤ s ≤ 350 of H1 of mo-331984.R1.
  The leftover is the same statement for even s > 350.
-/

namespace OMA.R_mo_331984_R1_H1_R1

private theorem exists_4 (he : Even 4) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 4 = p + q :=
  ⟨2, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5 (he : Even 5) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_6 (he : Even 6) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 = p + q :=
  ⟨3, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_7 (he : Even 7) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 7 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_8 (he : Even 8) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 8 = p + q :=
  ⟨3, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9 (he : Even 9) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 9 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_10 (he : Even 10) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10 = p + q :=
  ⟨3, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_11 (he : Even 11) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 11 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_12 (he : Even 12) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 12 = p + q :=
  ⟨5, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_13 (he : Even 13) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_14 (he : Even 14) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 14 = p + q :=
  ⟨3, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_15 (he : Even 15) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 15 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_16 (he : Even 16) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 16 = p + q :=
  ⟨3, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17 (he : Even 17) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 17 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_18 (he : Even 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 18 = p + q :=
  ⟨5, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_19 (he : Even 19) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 19 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_20 (he : Even 20) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 20 = p + q :=
  ⟨3, 17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_21 (he : Even 21) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 21 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_22 (he : Even 22) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 22 = p + q :=
  ⟨3, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_23 (he : Even 23) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 23 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_24 (he : Even 24) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 24 = p + q :=
  ⟨5, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_25 (he : Even 25) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 25 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_26 (he : Even 26) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 26 = p + q :=
  ⟨3, 23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_27 (he : Even 27) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 27 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_28 (he : Even 28) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 28 = p + q :=
  ⟨5, 23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_29 (he : Even 29) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 29 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_30 (he : Even 30) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 30 = p + q :=
  ⟨7, 23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_31 (he : Even 31) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 31 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_32 (he : Even 32) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 32 = p + q :=
  ⟨3, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_33 (he : Even 33) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 33 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_34 (he : Even 34) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 34 = p + q :=
  ⟨3, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_35 (he : Even 35) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 35 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_36 (he : Even 36) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 36 = p + q :=
  ⟨5, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_37 (he : Even 37) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 37 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_38 (he : Even 38) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 38 = p + q :=
  ⟨7, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_39 (he : Even 39) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 39 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_40 (he : Even 40) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40 = p + q :=
  ⟨3, 37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_41 (he : Even 41) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 41 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_42 (he : Even 42) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 42 = p + q :=
  ⟨5, 37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_43 (he : Even 43) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_44 (he : Even 44) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 44 = p + q :=
  ⟨3, 41, by norm_num, by norm_num, by norm_num⟩
private theorem exists_45 (he : Even 45) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 45 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_46 (he : Even 46) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 46 = p + q :=
  ⟨3, 43, by norm_num, by norm_num, by norm_num⟩
private theorem exists_47 (he : Even 47) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 47 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_48 (he : Even 48) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 48 = p + q :=
  ⟨5, 43, by norm_num, by norm_num, by norm_num⟩
private theorem exists_49 (he : Even 49) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 49 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_50 (he : Even 50) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 50 = p + q :=
  ⟨3, 47, by norm_num, by norm_num, by norm_num⟩
private theorem exists_51 (he : Even 51) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 51 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_52 (he : Even 52) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 52 = p + q :=
  ⟨5, 47, by norm_num, by norm_num, by norm_num⟩
private theorem exists_53 (he : Even 53) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 53 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_54 (he : Even 54) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 54 = p + q :=
  ⟨7, 47, by norm_num, by norm_num, by norm_num⟩
private theorem exists_55 (he : Even 55) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 55 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_56 (he : Even 56) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 56 = p + q :=
  ⟨3, 53, by norm_num, by norm_num, by norm_num⟩
private theorem exists_57 (he : Even 57) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 57 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_58 (he : Even 58) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 58 = p + q :=
  ⟨5, 53, by norm_num, by norm_num, by norm_num⟩
private theorem exists_59 (he : Even 59) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 59 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_60 (he : Even 60) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 60 = p + q :=
  ⟨7, 53, by norm_num, by norm_num, by norm_num⟩
private theorem exists_61 (he : Even 61) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 61 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_62 (he : Even 62) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 62 = p + q :=
  ⟨3, 59, by norm_num, by norm_num, by norm_num⟩
private theorem exists_63 (he : Even 63) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 63 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_64 (he : Even 64) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 64 = p + q :=
  ⟨3, 61, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65 (he : Even 65) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 65 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_66 (he : Even 66) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 66 = p + q :=
  ⟨5, 61, by norm_num, by norm_num, by norm_num⟩
private theorem exists_67 (he : Even 67) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 67 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_68 (he : Even 68) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 68 = p + q :=
  ⟨7, 61, by norm_num, by norm_num, by norm_num⟩
private theorem exists_69 (he : Even 69) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 69 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_70 (he : Even 70) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 70 = p + q :=
  ⟨3, 67, by norm_num, by norm_num, by norm_num⟩
private theorem exists_71 (he : Even 71) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 71 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_72 (he : Even 72) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 72 = p + q :=
  ⟨5, 67, by norm_num, by norm_num, by norm_num⟩
private theorem exists_73 (he : Even 73) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 73 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_74 (he : Even 74) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 74 = p + q :=
  ⟨3, 71, by norm_num, by norm_num, by norm_num⟩
private theorem exists_75 (he : Even 75) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 75 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_76 (he : Even 76) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 76 = p + q :=
  ⟨3, 73, by norm_num, by norm_num, by norm_num⟩
private theorem exists_77 (he : Even 77) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 77 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_78 (he : Even 78) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 78 = p + q :=
  ⟨5, 73, by norm_num, by norm_num, by norm_num⟩
private theorem exists_79 (he : Even 79) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 79 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_80 (he : Even 80) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 80 = p + q :=
  ⟨7, 73, by norm_num, by norm_num, by norm_num⟩
private theorem exists_81 (he : Even 81) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 81 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_82 (he : Even 82) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 82 = p + q :=
  ⟨3, 79, by norm_num, by norm_num, by norm_num⟩
private theorem exists_83 (he : Even 83) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 83 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_84 (he : Even 84) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 84 = p + q :=
  ⟨5, 79, by norm_num, by norm_num, by norm_num⟩
private theorem exists_85 (he : Even 85) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 85 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_86 (he : Even 86) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 86 = p + q :=
  ⟨3, 83, by norm_num, by norm_num, by norm_num⟩
private theorem exists_87 (he : Even 87) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 87 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_88 (he : Even 88) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 88 = p + q :=
  ⟨5, 83, by norm_num, by norm_num, by norm_num⟩
private theorem exists_89 (he : Even 89) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 89 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_90 (he : Even 90) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 90 = p + q :=
  ⟨7, 83, by norm_num, by norm_num, by norm_num⟩
private theorem exists_91 (he : Even 91) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 91 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_92 (he : Even 92) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 92 = p + q :=
  ⟨3, 89, by norm_num, by norm_num, by norm_num⟩
private theorem exists_93 (he : Even 93) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 93 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_94 (he : Even 94) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 94 = p + q :=
  ⟨5, 89, by norm_num, by norm_num, by norm_num⟩
private theorem exists_95 (he : Even 95) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 95 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_96 (he : Even 96) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 96 = p + q :=
  ⟨7, 89, by norm_num, by norm_num, by norm_num⟩
private theorem exists_97 (he : Even 97) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 97 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_98 (he : Even 98) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 98 = p + q :=
  ⟨19, 79, by norm_num, by norm_num, by norm_num⟩
private theorem exists_99 (he : Even 99) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 99 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_100 (he : Even 100) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 100 = p + q :=
  ⟨3, 97, by norm_num, by norm_num, by norm_num⟩
private theorem exists_101 (he : Even 101) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 101 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_102 (he : Even 102) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 102 = p + q :=
  ⟨5, 97, by norm_num, by norm_num, by norm_num⟩
private theorem exists_103 (he : Even 103) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 103 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_104 (he : Even 104) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 104 = p + q :=
  ⟨3, 101, by norm_num, by norm_num, by norm_num⟩
private theorem exists_105 (he : Even 105) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 105 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_106 (he : Even 106) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 106 = p + q :=
  ⟨3, 103, by norm_num, by norm_num, by norm_num⟩
private theorem exists_107 (he : Even 107) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 107 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_108 (he : Even 108) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 108 = p + q :=
  ⟨5, 103, by norm_num, by norm_num, by norm_num⟩
private theorem exists_109 (he : Even 109) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 109 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_110 (he : Even 110) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 110 = p + q :=
  ⟨3, 107, by norm_num, by norm_num, by norm_num⟩
private theorem exists_111 (he : Even 111) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 111 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_112 (he : Even 112) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 112 = p + q :=
  ⟨3, 109, by norm_num, by norm_num, by norm_num⟩
private theorem exists_113 (he : Even 113) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 113 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_114 (he : Even 114) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 114 = p + q :=
  ⟨5, 109, by norm_num, by norm_num, by norm_num⟩
private theorem exists_115 (he : Even 115) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 115 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_116 (he : Even 116) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 116 = p + q :=
  ⟨3, 113, by norm_num, by norm_num, by norm_num⟩
private theorem exists_117 (he : Even 117) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 117 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_118 (he : Even 118) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 118 = p + q :=
  ⟨5, 113, by norm_num, by norm_num, by norm_num⟩
private theorem exists_119 (he : Even 119) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 119 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_120 (he : Even 120) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 120 = p + q :=
  ⟨7, 113, by norm_num, by norm_num, by norm_num⟩
private theorem exists_121 (he : Even 121) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 121 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_122 (he : Even 122) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 122 = p + q :=
  ⟨13, 109, by norm_num, by norm_num, by norm_num⟩
private theorem exists_123 (he : Even 123) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 123 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_124 (he : Even 124) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 124 = p + q :=
  ⟨11, 113, by norm_num, by norm_num, by norm_num⟩
private theorem exists_125 (he : Even 125) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 125 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_126 (he : Even 126) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 126 = p + q :=
  ⟨13, 113, by norm_num, by norm_num, by norm_num⟩
private theorem exists_127 (he : Even 127) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 127 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_128 (he : Even 128) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 128 = p + q :=
  ⟨19, 109, by norm_num, by norm_num, by norm_num⟩
private theorem exists_129 (he : Even 129) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 129 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_130 (he : Even 130) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 130 = p + q :=
  ⟨3, 127, by norm_num, by norm_num, by norm_num⟩
private theorem exists_131 (he : Even 131) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 131 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_132 (he : Even 132) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 132 = p + q :=
  ⟨5, 127, by norm_num, by norm_num, by norm_num⟩
private theorem exists_133 (he : Even 133) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 133 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_134 (he : Even 134) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 134 = p + q :=
  ⟨3, 131, by norm_num, by norm_num, by norm_num⟩
private theorem exists_135 (he : Even 135) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 135 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_136 (he : Even 136) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 136 = p + q :=
  ⟨5, 131, by norm_num, by norm_num, by norm_num⟩
private theorem exists_137 (he : Even 137) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 137 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_138 (he : Even 138) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 138 = p + q :=
  ⟨7, 131, by norm_num, by norm_num, by norm_num⟩
private theorem exists_139 (he : Even 139) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 139 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_140 (he : Even 140) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 140 = p + q :=
  ⟨3, 137, by norm_num, by norm_num, by norm_num⟩
private theorem exists_141 (he : Even 141) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 141 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_142 (he : Even 142) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 142 = p + q :=
  ⟨3, 139, by norm_num, by norm_num, by norm_num⟩
private theorem exists_143 (he : Even 143) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 143 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_144 (he : Even 144) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 144 = p + q :=
  ⟨5, 139, by norm_num, by norm_num, by norm_num⟩
private theorem exists_145 (he : Even 145) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 145 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_146 (he : Even 146) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 146 = p + q :=
  ⟨7, 139, by norm_num, by norm_num, by norm_num⟩
private theorem exists_147 (he : Even 147) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 147 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_148 (he : Even 148) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 148 = p + q :=
  ⟨11, 137, by norm_num, by norm_num, by norm_num⟩
private theorem exists_149 (he : Even 149) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 149 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_150 (he : Even 150) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 150 = p + q :=
  ⟨11, 139, by norm_num, by norm_num, by norm_num⟩
private theorem exists_151 (he : Even 151) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 151 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_152 (he : Even 152) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 152 = p + q :=
  ⟨3, 149, by norm_num, by norm_num, by norm_num⟩
private theorem exists_153 (he : Even 153) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 153 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_154 (he : Even 154) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 154 = p + q :=
  ⟨3, 151, by norm_num, by norm_num, by norm_num⟩
private theorem exists_155 (he : Even 155) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 155 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_156 (he : Even 156) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 156 = p + q :=
  ⟨5, 151, by norm_num, by norm_num, by norm_num⟩
private theorem exists_157 (he : Even 157) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 157 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_158 (he : Even 158) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 158 = p + q :=
  ⟨7, 151, by norm_num, by norm_num, by norm_num⟩
private theorem exists_159 (he : Even 159) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 159 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_160 (he : Even 160) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 160 = p + q :=
  ⟨3, 157, by norm_num, by norm_num, by norm_num⟩
private theorem exists_161 (he : Even 161) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 161 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_162 (he : Even 162) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 162 = p + q :=
  ⟨5, 157, by norm_num, by norm_num, by norm_num⟩
private theorem exists_163 (he : Even 163) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 163 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_164 (he : Even 164) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 164 = p + q :=
  ⟨7, 157, by norm_num, by norm_num, by norm_num⟩
private theorem exists_165 (he : Even 165) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 165 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_166 (he : Even 166) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 166 = p + q :=
  ⟨3, 163, by norm_num, by norm_num, by norm_num⟩
private theorem exists_167 (he : Even 167) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 167 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_168 (he : Even 168) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 168 = p + q :=
  ⟨5, 163, by norm_num, by norm_num, by norm_num⟩
private theorem exists_169 (he : Even 169) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 169 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_170 (he : Even 170) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 170 = p + q :=
  ⟨3, 167, by norm_num, by norm_num, by norm_num⟩
private theorem exists_171 (he : Even 171) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 171 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_172 (he : Even 172) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 172 = p + q :=
  ⟨5, 167, by norm_num, by norm_num, by norm_num⟩
private theorem exists_173 (he : Even 173) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 173 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_174 (he : Even 174) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 174 = p + q :=
  ⟨7, 167, by norm_num, by norm_num, by norm_num⟩
private theorem exists_175 (he : Even 175) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 175 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_176 (he : Even 176) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 176 = p + q :=
  ⟨3, 173, by norm_num, by norm_num, by norm_num⟩
private theorem exists_177 (he : Even 177) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 177 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_178 (he : Even 178) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 178 = p + q :=
  ⟨5, 173, by norm_num, by norm_num, by norm_num⟩
private theorem exists_179 (he : Even 179) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 179 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_180 (he : Even 180) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 180 = p + q :=
  ⟨7, 173, by norm_num, by norm_num, by norm_num⟩
private theorem exists_181 (he : Even 181) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 181 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_182 (he : Even 182) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 182 = p + q :=
  ⟨3, 179, by norm_num, by norm_num, by norm_num⟩
private theorem exists_183 (he : Even 183) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 183 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_184 (he : Even 184) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 184 = p + q :=
  ⟨3, 181, by norm_num, by norm_num, by norm_num⟩
private theorem exists_185 (he : Even 185) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 185 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_186 (he : Even 186) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 186 = p + q :=
  ⟨5, 181, by norm_num, by norm_num, by norm_num⟩
private theorem exists_187 (he : Even 187) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 187 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_188 (he : Even 188) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 188 = p + q :=
  ⟨7, 181, by norm_num, by norm_num, by norm_num⟩
private theorem exists_189 (he : Even 189) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 189 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_190 (he : Even 190) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 190 = p + q :=
  ⟨11, 179, by norm_num, by norm_num, by norm_num⟩
private theorem exists_191 (he : Even 191) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 191 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_192 (he : Even 192) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 192 = p + q :=
  ⟨11, 181, by norm_num, by norm_num, by norm_num⟩
private theorem exists_193 (he : Even 193) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 193 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_194 (he : Even 194) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 194 = p + q :=
  ⟨3, 191, by norm_num, by norm_num, by norm_num⟩
private theorem exists_195 (he : Even 195) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 195 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_196 (he : Even 196) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 196 = p + q :=
  ⟨3, 193, by norm_num, by norm_num, by norm_num⟩
private theorem exists_197 (he : Even 197) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 197 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_198 (he : Even 198) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 198 = p + q :=
  ⟨5, 193, by norm_num, by norm_num, by norm_num⟩
private theorem exists_199 (he : Even 199) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 199 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_200 (he : Even 200) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 200 = p + q :=
  ⟨3, 197, by norm_num, by norm_num, by norm_num⟩
private theorem exists_201 (he : Even 201) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 201 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_202 (he : Even 202) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 202 = p + q :=
  ⟨3, 199, by norm_num, by norm_num, by norm_num⟩
private theorem exists_203 (he : Even 203) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 203 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_204 (he : Even 204) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 204 = p + q :=
  ⟨5, 199, by norm_num, by norm_num, by norm_num⟩
private theorem exists_205 (he : Even 205) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 205 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_206 (he : Even 206) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 206 = p + q :=
  ⟨7, 199, by norm_num, by norm_num, by norm_num⟩
private theorem exists_207 (he : Even 207) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 207 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_208 (he : Even 208) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 208 = p + q :=
  ⟨11, 197, by norm_num, by norm_num, by norm_num⟩
private theorem exists_209 (he : Even 209) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 209 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_210 (he : Even 210) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 210 = p + q :=
  ⟨11, 199, by norm_num, by norm_num, by norm_num⟩
private theorem exists_211 (he : Even 211) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 211 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_212 (he : Even 212) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 212 = p + q :=
  ⟨13, 199, by norm_num, by norm_num, by norm_num⟩
private theorem exists_213 (he : Even 213) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 213 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_214 (he : Even 214) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 214 = p + q :=
  ⟨3, 211, by norm_num, by norm_num, by norm_num⟩
private theorem exists_215 (he : Even 215) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 215 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_216 (he : Even 216) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 216 = p + q :=
  ⟨5, 211, by norm_num, by norm_num, by norm_num⟩
private theorem exists_217 (he : Even 217) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 217 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_218 (he : Even 218) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 218 = p + q :=
  ⟨7, 211, by norm_num, by norm_num, by norm_num⟩
private theorem exists_219 (he : Even 219) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 219 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_220 (he : Even 220) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 220 = p + q :=
  ⟨23, 197, by norm_num, by norm_num, by norm_num⟩
private theorem exists_221 (he : Even 221) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 221 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_222 (he : Even 222) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 222 = p + q :=
  ⟨11, 211, by norm_num, by norm_num, by norm_num⟩
private theorem exists_223 (he : Even 223) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 223 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_224 (he : Even 224) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 224 = p + q :=
  ⟨13, 211, by norm_num, by norm_num, by norm_num⟩
private theorem exists_225 (he : Even 225) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 225 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_226 (he : Even 226) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 226 = p + q :=
  ⟨3, 223, by norm_num, by norm_num, by norm_num⟩
private theorem exists_227 (he : Even 227) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 227 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_228 (he : Even 228) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 228 = p + q :=
  ⟨5, 223, by norm_num, by norm_num, by norm_num⟩
private theorem exists_229 (he : Even 229) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 229 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_230 (he : Even 230) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 230 = p + q :=
  ⟨3, 227, by norm_num, by norm_num, by norm_num⟩
private theorem exists_231 (he : Even 231) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 231 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_232 (he : Even 232) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 232 = p + q :=
  ⟨3, 229, by norm_num, by norm_num, by norm_num⟩
private theorem exists_233 (he : Even 233) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 233 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_234 (he : Even 234) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 234 = p + q :=
  ⟨5, 229, by norm_num, by norm_num, by norm_num⟩
private theorem exists_235 (he : Even 235) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 235 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_236 (he : Even 236) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 236 = p + q :=
  ⟨3, 233, by norm_num, by norm_num, by norm_num⟩
private theorem exists_237 (he : Even 237) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 237 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_238 (he : Even 238) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 238 = p + q :=
  ⟨5, 233, by norm_num, by norm_num, by norm_num⟩
private theorem exists_239 (he : Even 239) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 239 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_240 (he : Even 240) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 240 = p + q :=
  ⟨7, 233, by norm_num, by norm_num, by norm_num⟩
private theorem exists_241 (he : Even 241) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 241 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_242 (he : Even 242) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 242 = p + q :=
  ⟨3, 239, by norm_num, by norm_num, by norm_num⟩
private theorem exists_243 (he : Even 243) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 243 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_244 (he : Even 244) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 244 = p + q :=
  ⟨3, 241, by norm_num, by norm_num, by norm_num⟩
private theorem exists_245 (he : Even 245) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 245 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_246 (he : Even 246) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 246 = p + q :=
  ⟨5, 241, by norm_num, by norm_num, by norm_num⟩
private theorem exists_247 (he : Even 247) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 247 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_248 (he : Even 248) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 248 = p + q :=
  ⟨7, 241, by norm_num, by norm_num, by norm_num⟩
private theorem exists_249 (he : Even 249) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 249 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_250 (he : Even 250) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 250 = p + q :=
  ⟨11, 239, by norm_num, by norm_num, by norm_num⟩
private theorem exists_251 (he : Even 251) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 251 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_252 (he : Even 252) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 252 = p + q :=
  ⟨11, 241, by norm_num, by norm_num, by norm_num⟩
private theorem exists_253 (he : Even 253) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 253 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_254 (he : Even 254) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 254 = p + q :=
  ⟨3, 251, by norm_num, by norm_num, by norm_num⟩
private theorem exists_255 (he : Even 255) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 255 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_256 (he : Even 256) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 256 = p + q :=
  ⟨5, 251, by norm_num, by norm_num, by norm_num⟩
private theorem exists_257 (he : Even 257) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 257 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_258 (he : Even 258) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 258 = p + q :=
  ⟨7, 251, by norm_num, by norm_num, by norm_num⟩
private theorem exists_259 (he : Even 259) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 259 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_260 (he : Even 260) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 260 = p + q :=
  ⟨3, 257, by norm_num, by norm_num, by norm_num⟩
private theorem exists_261 (he : Even 261) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 261 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_262 (he : Even 262) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 262 = p + q :=
  ⟨5, 257, by norm_num, by norm_num, by norm_num⟩
private theorem exists_263 (he : Even 263) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 263 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_264 (he : Even 264) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 264 = p + q :=
  ⟨7, 257, by norm_num, by norm_num, by norm_num⟩
private theorem exists_265 (he : Even 265) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 265 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_266 (he : Even 266) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 266 = p + q :=
  ⟨3, 263, by norm_num, by norm_num, by norm_num⟩
private theorem exists_267 (he : Even 267) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 267 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_268 (he : Even 268) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 268 = p + q :=
  ⟨5, 263, by norm_num, by norm_num, by norm_num⟩
private theorem exists_269 (he : Even 269) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 269 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_270 (he : Even 270) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 270 = p + q :=
  ⟨7, 263, by norm_num, by norm_num, by norm_num⟩
private theorem exists_271 (he : Even 271) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 271 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_272 (he : Even 272) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 272 = p + q :=
  ⟨3, 269, by norm_num, by norm_num, by norm_num⟩
private theorem exists_273 (he : Even 273) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 273 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_274 (he : Even 274) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 274 = p + q :=
  ⟨3, 271, by norm_num, by norm_num, by norm_num⟩
private theorem exists_275 (he : Even 275) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 275 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_276 (he : Even 276) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 276 = p + q :=
  ⟨5, 271, by norm_num, by norm_num, by norm_num⟩
private theorem exists_277 (he : Even 277) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 277 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_278 (he : Even 278) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 278 = p + q :=
  ⟨7, 271, by norm_num, by norm_num, by norm_num⟩
private theorem exists_279 (he : Even 279) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 279 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_280 (he : Even 280) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 280 = p + q :=
  ⟨3, 277, by norm_num, by norm_num, by norm_num⟩
private theorem exists_281 (he : Even 281) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 281 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_282 (he : Even 282) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 282 = p + q :=
  ⟨5, 277, by norm_num, by norm_num, by norm_num⟩
private theorem exists_283 (he : Even 283) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 283 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_284 (he : Even 284) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 284 = p + q :=
  ⟨3, 281, by norm_num, by norm_num, by norm_num⟩
private theorem exists_285 (he : Even 285) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 285 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_286 (he : Even 286) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 286 = p + q :=
  ⟨3, 283, by norm_num, by norm_num, by norm_num⟩
private theorem exists_287 (he : Even 287) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 287 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_288 (he : Even 288) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 288 = p + q :=
  ⟨5, 283, by norm_num, by norm_num, by norm_num⟩
private theorem exists_289 (he : Even 289) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 289 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_290 (he : Even 290) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 290 = p + q :=
  ⟨7, 283, by norm_num, by norm_num, by norm_num⟩
private theorem exists_291 (he : Even 291) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 291 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_292 (he : Even 292) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 292 = p + q :=
  ⟨11, 281, by norm_num, by norm_num, by norm_num⟩
private theorem exists_293 (he : Even 293) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 293 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_294 (he : Even 294) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 294 = p + q :=
  ⟨11, 283, by norm_num, by norm_num, by norm_num⟩
private theorem exists_295 (he : Even 295) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 295 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_296 (he : Even 296) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 296 = p + q :=
  ⟨3, 293, by norm_num, by norm_num, by norm_num⟩
private theorem exists_297 (he : Even 297) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 297 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_298 (he : Even 298) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 298 = p + q :=
  ⟨5, 293, by norm_num, by norm_num, by norm_num⟩
private theorem exists_299 (he : Even 299) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 299 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_300 (he : Even 300) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 300 = p + q :=
  ⟨7, 293, by norm_num, by norm_num, by norm_num⟩
private theorem exists_301 (he : Even 301) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 301 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_302 (he : Even 302) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 302 = p + q :=
  ⟨19, 283, by norm_num, by norm_num, by norm_num⟩
private theorem exists_303 (he : Even 303) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 303 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_304 (he : Even 304) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 304 = p + q :=
  ⟨11, 293, by norm_num, by norm_num, by norm_num⟩
private theorem exists_305 (he : Even 305) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 305 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_306 (he : Even 306) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 306 = p + q :=
  ⟨13, 293, by norm_num, by norm_num, by norm_num⟩
private theorem exists_307 (he : Even 307) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 307 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_308 (he : Even 308) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 308 = p + q :=
  ⟨31, 277, by norm_num, by norm_num, by norm_num⟩
private theorem exists_309 (he : Even 309) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 309 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_310 (he : Even 310) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 310 = p + q :=
  ⟨3, 307, by norm_num, by norm_num, by norm_num⟩
private theorem exists_311 (he : Even 311) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 311 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_312 (he : Even 312) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 312 = p + q :=
  ⟨5, 307, by norm_num, by norm_num, by norm_num⟩
private theorem exists_313 (he : Even 313) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 313 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_314 (he : Even 314) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 314 = p + q :=
  ⟨3, 311, by norm_num, by norm_num, by norm_num⟩
private theorem exists_315 (he : Even 315) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 315 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_316 (he : Even 316) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 316 = p + q :=
  ⟨3, 313, by norm_num, by norm_num, by norm_num⟩
private theorem exists_317 (he : Even 317) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 317 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_318 (he : Even 318) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 318 = p + q :=
  ⟨5, 313, by norm_num, by norm_num, by norm_num⟩
private theorem exists_319 (he : Even 319) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 319 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_320 (he : Even 320) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 320 = p + q :=
  ⟨3, 317, by norm_num, by norm_num, by norm_num⟩
private theorem exists_321 (he : Even 321) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 321 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_322 (he : Even 322) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 322 = p + q :=
  ⟨5, 317, by norm_num, by norm_num, by norm_num⟩
private theorem exists_323 (he : Even 323) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 323 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_324 (he : Even 324) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 324 = p + q :=
  ⟨7, 317, by norm_num, by norm_num, by norm_num⟩
private theorem exists_325 (he : Even 325) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 325 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_326 (he : Even 326) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 326 = p + q :=
  ⟨13, 313, by norm_num, by norm_num, by norm_num⟩
private theorem exists_327 (he : Even 327) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 327 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_328 (he : Even 328) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 328 = p + q :=
  ⟨11, 317, by norm_num, by norm_num, by norm_num⟩
private theorem exists_329 (he : Even 329) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 329 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_330 (he : Even 330) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 330 = p + q :=
  ⟨13, 317, by norm_num, by norm_num, by norm_num⟩
private theorem exists_331 (he : Even 331) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 331 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_332 (he : Even 332) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 332 = p + q :=
  ⟨19, 313, by norm_num, by norm_num, by norm_num⟩
private theorem exists_333 (he : Even 333) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 333 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_334 (he : Even 334) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 334 = p + q :=
  ⟨3, 331, by norm_num, by norm_num, by norm_num⟩
private theorem exists_335 (he : Even 335) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 335 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_336 (he : Even 336) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 336 = p + q :=
  ⟨5, 331, by norm_num, by norm_num, by norm_num⟩
private theorem exists_337 (he : Even 337) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 337 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_338 (he : Even 338) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 338 = p + q :=
  ⟨7, 331, by norm_num, by norm_num, by norm_num⟩
private theorem exists_339 (he : Even 339) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 339 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_340 (he : Even 340) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 340 = p + q :=
  ⟨3, 337, by norm_num, by norm_num, by norm_num⟩
private theorem exists_341 (he : Even 341) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 341 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_342 (he : Even 342) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 342 = p + q :=
  ⟨5, 337, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343 (he : Even 343) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 343 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_344 (he : Even 344) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 344 = p + q :=
  ⟨7, 337, by norm_num, by norm_num, by norm_num⟩
private theorem exists_345 (he : Even 345) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 345 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_346 (he : Even 346) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 346 = p + q :=
  ⟨29, 317, by norm_num, by norm_num, by norm_num⟩
private theorem exists_347 (he : Even 347) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 347 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_348 (he : Even 348) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 348 = p + q :=
  ⟨11, 337, by norm_num, by norm_num, by norm_num⟩
private theorem exists_349 (he : Even 349) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 349 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_350 (he : Even 350) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 350 = p + q :=
  ⟨3, 347, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_4_23 (s : ℕ) (hlo : 4 ≤ s) (hhi : s ≤ 23) (he : Even s) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ s = p + q := by
  interval_cases s
  · exact exists_4 he
  · exact exists_5 he
  · exact exists_6 he
  · exact exists_7 he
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
private theorem exists_block_24_43 (s : ℕ) (hlo : 24 ≤ s) (hhi : s ≤ 43) (he : Even s) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ s = p + q := by
  interval_cases s
  · exact exists_24 he
  · exact exists_25 he
  · exact exists_26 he
  · exact exists_27 he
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
private theorem exists_block_44_63 (s : ℕ) (hlo : 44 ≤ s) (hhi : s ≤ 63) (he : Even s) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ s = p + q := by
  interval_cases s
  · exact exists_44 he
  · exact exists_45 he
  · exact exists_46 he
  · exact exists_47 he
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
private theorem exists_block_64_83 (s : ℕ) (hlo : 64 ≤ s) (hhi : s ≤ 83) (he : Even s) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ s = p + q := by
  interval_cases s
  · exact exists_64 he
  · exact exists_65 he
  · exact exists_66 he
  · exact exists_67 he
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
private theorem exists_block_84_103 (s : ℕ) (hlo : 84 ≤ s) (hhi : s ≤ 103) (he : Even s) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ s = p + q := by
  interval_cases s
  · exact exists_84 he
  · exact exists_85 he
  · exact exists_86 he
  · exact exists_87 he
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
private theorem exists_block_104_123 (s : ℕ) (hlo : 104 ≤ s) (hhi : s ≤ 123) (he : Even s) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ s = p + q := by
  interval_cases s
  · exact exists_104 he
  · exact exists_105 he
  · exact exists_106 he
  · exact exists_107 he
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
private theorem exists_block_124_143 (s : ℕ) (hlo : 124 ≤ s) (hhi : s ≤ 143) (he : Even s) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ s = p + q := by
  interval_cases s
  · exact exists_124 he
  · exact exists_125 he
  · exact exists_126 he
  · exact exists_127 he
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
private theorem exists_block_144_163 (s : ℕ) (hlo : 144 ≤ s) (hhi : s ≤ 163) (he : Even s) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ s = p + q := by
  interval_cases s
  · exact exists_144 he
  · exact exists_145 he
  · exact exists_146 he
  · exact exists_147 he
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
private theorem exists_block_164_183 (s : ℕ) (hlo : 164 ≤ s) (hhi : s ≤ 183) (he : Even s) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ s = p + q := by
  interval_cases s
  · exact exists_164 he
  · exact exists_165 he
  · exact exists_166 he
  · exact exists_167 he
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
private theorem exists_block_184_203 (s : ℕ) (hlo : 184 ≤ s) (hhi : s ≤ 203) (he : Even s) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ s = p + q := by
  interval_cases s
  · exact exists_184 he
  · exact exists_185 he
  · exact exists_186 he
  · exact exists_187 he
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
private theorem exists_block_204_223 (s : ℕ) (hlo : 204 ≤ s) (hhi : s ≤ 223) (he : Even s) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ s = p + q := by
  interval_cases s
  · exact exists_204 he
  · exact exists_205 he
  · exact exists_206 he
  · exact exists_207 he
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
private theorem exists_block_224_243 (s : ℕ) (hlo : 224 ≤ s) (hhi : s ≤ 243) (he : Even s) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ s = p + q := by
  interval_cases s
  · exact exists_224 he
  · exact exists_225 he
  · exact exists_226 he
  · exact exists_227 he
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
private theorem exists_block_244_263 (s : ℕ) (hlo : 244 ≤ s) (hhi : s ≤ 263) (he : Even s) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ s = p + q := by
  interval_cases s
  · exact exists_244 he
  · exact exists_245 he
  · exact exists_246 he
  · exact exists_247 he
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
private theorem exists_block_264_283 (s : ℕ) (hlo : 264 ≤ s) (hhi : s ≤ 283) (he : Even s) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ s = p + q := by
  interval_cases s
  · exact exists_264 he
  · exact exists_265 he
  · exact exists_266 he
  · exact exists_267 he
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
private theorem exists_block_284_303 (s : ℕ) (hlo : 284 ≤ s) (hhi : s ≤ 303) (he : Even s) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ s = p + q := by
  interval_cases s
  · exact exists_284 he
  · exact exists_285 he
  · exact exists_286 he
  · exact exists_287 he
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
private theorem exists_block_304_323 (s : ℕ) (hlo : 304 ≤ s) (hhi : s ≤ 323) (he : Even s) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ s = p + q := by
  interval_cases s
  · exact exists_304 he
  · exact exists_305 he
  · exact exists_306 he
  · exact exists_307 he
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
private theorem exists_block_324_343 (s : ℕ) (hlo : 324 ≤ s) (hhi : s ≤ 343) (he : Even s) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ s = p + q := by
  interval_cases s
  · exact exists_324 he
  · exact exists_325 he
  · exact exists_326 he
  · exact exists_327 he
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
private theorem exists_block_344_350 (s : ℕ) (hlo : 344 ≤ s) (hhi : s ≤ 350) (he : Even s) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ s = p + q := by
  interval_cases s
  · exact exists_344 he
  · exact exists_345 he
  · exact exists_346 he
  · exact exists_347 he
  · exact exists_348 he
  · exact exists_349 he
  · exact exists_350 he

private theorem exists_of_range (s : ℕ) (hlo : 4 ≤ s) (hN : s ≤ 350) (he : Even s) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ s = p + q := by
  rcases Nat.lt_or_ge s 24 with h24 | h24
  · exact exists_block_4_23 s hlo (Nat.lt_succ_iff.mp h24) he
  rcases Nat.lt_or_ge s 44 with h44 | h44
  · exact exists_block_24_43 s h24 (Nat.lt_succ_iff.mp h44) he
  rcases Nat.lt_or_ge s 64 with h64 | h64
  · exact exists_block_44_63 s h44 (Nat.lt_succ_iff.mp h64) he
  rcases Nat.lt_or_ge s 84 with h84 | h84
  · exact exists_block_64_83 s h64 (Nat.lt_succ_iff.mp h84) he
  rcases Nat.lt_or_ge s 104 with h104 | h104
  · exact exists_block_84_103 s h84 (Nat.lt_succ_iff.mp h104) he
  rcases Nat.lt_or_ge s 124 with h124 | h124
  · exact exists_block_104_123 s h104 (Nat.lt_succ_iff.mp h124) he
  rcases Nat.lt_or_ge s 144 with h144 | h144
  · exact exists_block_124_143 s h124 (Nat.lt_succ_iff.mp h144) he
  rcases Nat.lt_or_ge s 164 with h164 | h164
  · exact exists_block_144_163 s h144 (Nat.lt_succ_iff.mp h164) he
  rcases Nat.lt_or_ge s 184 with h184 | h184
  · exact exists_block_164_183 s h164 (Nat.lt_succ_iff.mp h184) he
  rcases Nat.lt_or_ge s 204 with h204 | h204
  · exact exists_block_184_203 s h184 (Nat.lt_succ_iff.mp h204) he
  rcases Nat.lt_or_ge s 224 with h224 | h224
  · exact exists_block_204_223 s h204 (Nat.lt_succ_iff.mp h224) he
  rcases Nat.lt_or_ge s 244 with h244 | h244
  · exact exists_block_224_243 s h224 (Nat.lt_succ_iff.mp h244) he
  rcases Nat.lt_or_ge s 264 with h264 | h264
  · exact exists_block_244_263 s h244 (Nat.lt_succ_iff.mp h264) he
  rcases Nat.lt_or_ge s 284 with h284 | h284
  · exact exists_block_264_283 s h264 (Nat.lt_succ_iff.mp h284) he
  rcases Nat.lt_or_ge s 304 with h304 | h304
  · exact exists_block_284_303 s h284 (Nat.lt_succ_iff.mp h304) he
  rcases Nat.lt_or_ge s 324 with h324 | h324
  · exact exists_block_304_323 s h304 (Nat.lt_succ_iff.mp h324) he
  rcases Nat.lt_or_ge s 344 with h344 | h344
  · exact exists_block_324_343 s h324 (Nat.lt_succ_iff.mp h344) he
  exact exists_block_344_350 s h344 hN he

def H1 : Prop :=
  ∀ s : ℕ, 4 ≤ s → s ≤ 350 → Even s → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ s = p + q

def H2 : Prop :=
  ∀ s : ℕ, 350 < s → Even s → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ s = p + q

theorem H1_holds : H1 := by
  intro s hlo hhi he
  exact exists_of_range s hlo hhi he

theorem main : H1 → H2 → OMA.R_mo_331984_R1.H1 := by
  intro h1 h2 s hlo he
  rcases Nat.lt_or_ge 350 s with h | h
  · exact h2 s h he
  · exact h1 s hlo h he

end OMA.R_mo_331984_R1_H1_R1
