import OMAReductions.R_oeis_a395056_R1_H1_R1
import Mathlib

/-
  Every m with 8 ≤ m ≤ 157: if m is even, m = p + q with p, q prime.
  The leftover is every m > 157.
-/

namespace OMA.R_oeis_a395056_R1_H1_R1_H1_R1

private theorem exists_8 (he : Even 8) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 8 :=
  ⟨3, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9 (he : Even 9) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 9 :=
  absurd he (by decide)
private theorem exists_10 (he : Even 10) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 10 :=
  ⟨3, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_11 (he : Even 11) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 11 :=
  absurd he (by decide)
private theorem exists_12 (he : Even 12) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 12 :=
  ⟨5, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_13 (he : Even 13) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 13 :=
  absurd he (by decide)
private theorem exists_14 (he : Even 14) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 14 :=
  ⟨3, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_15 (he : Even 15) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 15 :=
  absurd he (by decide)
private theorem exists_16 (he : Even 16) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 16 :=
  ⟨3, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17 (he : Even 17) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 17 :=
  absurd he (by decide)
private theorem exists_18 (he : Even 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 18 :=
  ⟨5, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_19 (he : Even 19) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 19 :=
  absurd he (by decide)
private theorem exists_20 (he : Even 20) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 20 :=
  ⟨3, 17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_21 (he : Even 21) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 21 :=
  absurd he (by decide)
private theorem exists_22 (he : Even 22) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 22 :=
  ⟨3, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_23 (he : Even 23) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 23 :=
  absurd he (by decide)
private theorem exists_24 (he : Even 24) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 24 :=
  ⟨5, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_25 (he : Even 25) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 25 :=
  absurd he (by decide)
private theorem exists_26 (he : Even 26) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 26 :=
  ⟨3, 23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_27 (he : Even 27) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 27 :=
  absurd he (by decide)
private theorem exists_28 (he : Even 28) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 28 :=
  ⟨5, 23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_29 (he : Even 29) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 29 :=
  absurd he (by decide)
private theorem exists_30 (he : Even 30) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 30 :=
  ⟨7, 23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_31 (he : Even 31) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 31 :=
  absurd he (by decide)
private theorem exists_32 (he : Even 32) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 32 :=
  ⟨3, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_33 (he : Even 33) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 33 :=
  absurd he (by decide)
private theorem exists_34 (he : Even 34) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 34 :=
  ⟨3, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_35 (he : Even 35) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 35 :=
  absurd he (by decide)
private theorem exists_36 (he : Even 36) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 36 :=
  ⟨5, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_37 (he : Even 37) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 37 :=
  absurd he (by decide)
private theorem exists_38 (he : Even 38) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 38 :=
  ⟨7, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_39 (he : Even 39) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 39 :=
  absurd he (by decide)
private theorem exists_40 (he : Even 40) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 40 :=
  ⟨3, 37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_41 (he : Even 41) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 41 :=
  absurd he (by decide)
private theorem exists_42 (he : Even 42) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 42 :=
  ⟨5, 37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_43 (he : Even 43) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 43 :=
  absurd he (by decide)
private theorem exists_44 (he : Even 44) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 44 :=
  ⟨3, 41, by norm_num, by norm_num, by norm_num⟩
private theorem exists_45 (he : Even 45) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 45 :=
  absurd he (by decide)
private theorem exists_46 (he : Even 46) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 46 :=
  ⟨3, 43, by norm_num, by norm_num, by norm_num⟩
private theorem exists_47 (he : Even 47) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 47 :=
  absurd he (by decide)
private theorem exists_48 (he : Even 48) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 48 :=
  ⟨5, 43, by norm_num, by norm_num, by norm_num⟩
private theorem exists_49 (he : Even 49) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 49 :=
  absurd he (by decide)
private theorem exists_50 (he : Even 50) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 50 :=
  ⟨3, 47, by norm_num, by norm_num, by norm_num⟩
private theorem exists_51 (he : Even 51) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 51 :=
  absurd he (by decide)
private theorem exists_52 (he : Even 52) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 52 :=
  ⟨5, 47, by norm_num, by norm_num, by norm_num⟩
private theorem exists_53 (he : Even 53) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 53 :=
  absurd he (by decide)
private theorem exists_54 (he : Even 54) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 54 :=
  ⟨7, 47, by norm_num, by norm_num, by norm_num⟩
private theorem exists_55 (he : Even 55) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 55 :=
  absurd he (by decide)
private theorem exists_56 (he : Even 56) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 56 :=
  ⟨3, 53, by norm_num, by norm_num, by norm_num⟩
private theorem exists_57 (he : Even 57) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 57 :=
  absurd he (by decide)
private theorem exists_58 (he : Even 58) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 58 :=
  ⟨5, 53, by norm_num, by norm_num, by norm_num⟩
private theorem exists_59 (he : Even 59) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 59 :=
  absurd he (by decide)
private theorem exists_60 (he : Even 60) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 60 :=
  ⟨7, 53, by norm_num, by norm_num, by norm_num⟩
private theorem exists_61 (he : Even 61) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 61 :=
  absurd he (by decide)
private theorem exists_62 (he : Even 62) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 62 :=
  ⟨3, 59, by norm_num, by norm_num, by norm_num⟩
private theorem exists_63 (he : Even 63) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 63 :=
  absurd he (by decide)
private theorem exists_64 (he : Even 64) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 64 :=
  ⟨3, 61, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65 (he : Even 65) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 65 :=
  absurd he (by decide)
private theorem exists_66 (he : Even 66) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 66 :=
  ⟨5, 61, by norm_num, by norm_num, by norm_num⟩
private theorem exists_67 (he : Even 67) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 67 :=
  absurd he (by decide)
private theorem exists_68 (he : Even 68) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 68 :=
  ⟨7, 61, by norm_num, by norm_num, by norm_num⟩
private theorem exists_69 (he : Even 69) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 69 :=
  absurd he (by decide)
private theorem exists_70 (he : Even 70) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 70 :=
  ⟨3, 67, by norm_num, by norm_num, by norm_num⟩
private theorem exists_71 (he : Even 71) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 71 :=
  absurd he (by decide)
private theorem exists_72 (he : Even 72) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 72 :=
  ⟨5, 67, by norm_num, by norm_num, by norm_num⟩
private theorem exists_73 (he : Even 73) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 73 :=
  absurd he (by decide)
private theorem exists_74 (he : Even 74) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 74 :=
  ⟨3, 71, by norm_num, by norm_num, by norm_num⟩
private theorem exists_75 (he : Even 75) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 75 :=
  absurd he (by decide)
private theorem exists_76 (he : Even 76) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 76 :=
  ⟨3, 73, by norm_num, by norm_num, by norm_num⟩
private theorem exists_77 (he : Even 77) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 77 :=
  absurd he (by decide)
private theorem exists_78 (he : Even 78) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 78 :=
  ⟨5, 73, by norm_num, by norm_num, by norm_num⟩
private theorem exists_79 (he : Even 79) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 79 :=
  absurd he (by decide)
private theorem exists_80 (he : Even 80) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 80 :=
  ⟨7, 73, by norm_num, by norm_num, by norm_num⟩
private theorem exists_81 (he : Even 81) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 81 :=
  absurd he (by decide)
private theorem exists_82 (he : Even 82) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 82 :=
  ⟨3, 79, by norm_num, by norm_num, by norm_num⟩
private theorem exists_83 (he : Even 83) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 83 :=
  absurd he (by decide)
private theorem exists_84 (he : Even 84) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 84 :=
  ⟨5, 79, by norm_num, by norm_num, by norm_num⟩
private theorem exists_85 (he : Even 85) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 85 :=
  absurd he (by decide)
private theorem exists_86 (he : Even 86) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 86 :=
  ⟨3, 83, by norm_num, by norm_num, by norm_num⟩
private theorem exists_87 (he : Even 87) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 87 :=
  absurd he (by decide)
private theorem exists_88 (he : Even 88) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 88 :=
  ⟨5, 83, by norm_num, by norm_num, by norm_num⟩
private theorem exists_89 (he : Even 89) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 89 :=
  absurd he (by decide)
private theorem exists_90 (he : Even 90) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 90 :=
  ⟨7, 83, by norm_num, by norm_num, by norm_num⟩
private theorem exists_91 (he : Even 91) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 91 :=
  absurd he (by decide)
private theorem exists_92 (he : Even 92) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 92 :=
  ⟨3, 89, by norm_num, by norm_num, by norm_num⟩
private theorem exists_93 (he : Even 93) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 93 :=
  absurd he (by decide)
private theorem exists_94 (he : Even 94) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 94 :=
  ⟨5, 89, by norm_num, by norm_num, by norm_num⟩
private theorem exists_95 (he : Even 95) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 95 :=
  absurd he (by decide)
private theorem exists_96 (he : Even 96) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 96 :=
  ⟨7, 89, by norm_num, by norm_num, by norm_num⟩
private theorem exists_97 (he : Even 97) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 97 :=
  absurd he (by decide)
private theorem exists_98 (he : Even 98) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 98 :=
  ⟨19, 79, by norm_num, by norm_num, by norm_num⟩
private theorem exists_99 (he : Even 99) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 99 :=
  absurd he (by decide)
private theorem exists_100 (he : Even 100) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 100 :=
  ⟨3, 97, by norm_num, by norm_num, by norm_num⟩
private theorem exists_101 (he : Even 101) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 101 :=
  absurd he (by decide)
private theorem exists_102 (he : Even 102) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 102 :=
  ⟨5, 97, by norm_num, by norm_num, by norm_num⟩
private theorem exists_103 (he : Even 103) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 103 :=
  absurd he (by decide)
private theorem exists_104 (he : Even 104) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 104 :=
  ⟨3, 101, by norm_num, by norm_num, by norm_num⟩
private theorem exists_105 (he : Even 105) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 105 :=
  absurd he (by decide)
private theorem exists_106 (he : Even 106) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 106 :=
  ⟨3, 103, by norm_num, by norm_num, by norm_num⟩
private theorem exists_107 (he : Even 107) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 107 :=
  absurd he (by decide)
private theorem exists_108 (he : Even 108) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 108 :=
  ⟨5, 103, by norm_num, by norm_num, by norm_num⟩
private theorem exists_109 (he : Even 109) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 109 :=
  absurd he (by decide)
private theorem exists_110 (he : Even 110) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 110 :=
  ⟨3, 107, by norm_num, by norm_num, by norm_num⟩
private theorem exists_111 (he : Even 111) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 111 :=
  absurd he (by decide)
private theorem exists_112 (he : Even 112) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 112 :=
  ⟨3, 109, by norm_num, by norm_num, by norm_num⟩
private theorem exists_113 (he : Even 113) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 113 :=
  absurd he (by decide)
private theorem exists_114 (he : Even 114) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 114 :=
  ⟨5, 109, by norm_num, by norm_num, by norm_num⟩
private theorem exists_115 (he : Even 115) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 115 :=
  absurd he (by decide)
private theorem exists_116 (he : Even 116) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 116 :=
  ⟨3, 113, by norm_num, by norm_num, by norm_num⟩
private theorem exists_117 (he : Even 117) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 117 :=
  absurd he (by decide)
private theorem exists_118 (he : Even 118) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 118 :=
  ⟨5, 113, by norm_num, by norm_num, by norm_num⟩
private theorem exists_119 (he : Even 119) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 119 :=
  absurd he (by decide)
private theorem exists_120 (he : Even 120) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 120 :=
  ⟨7, 113, by norm_num, by norm_num, by norm_num⟩
private theorem exists_121 (he : Even 121) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 121 :=
  absurd he (by decide)
private theorem exists_122 (he : Even 122) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 122 :=
  ⟨13, 109, by norm_num, by norm_num, by norm_num⟩
private theorem exists_123 (he : Even 123) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 123 :=
  absurd he (by decide)
private theorem exists_124 (he : Even 124) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 124 :=
  ⟨11, 113, by norm_num, by norm_num, by norm_num⟩
private theorem exists_125 (he : Even 125) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 125 :=
  absurd he (by decide)
private theorem exists_126 (he : Even 126) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 126 :=
  ⟨13, 113, by norm_num, by norm_num, by norm_num⟩
private theorem exists_127 (he : Even 127) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 127 :=
  absurd he (by decide)
private theorem exists_128 (he : Even 128) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 128 :=
  ⟨19, 109, by norm_num, by norm_num, by norm_num⟩
private theorem exists_129 (he : Even 129) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 129 :=
  absurd he (by decide)
private theorem exists_130 (he : Even 130) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 130 :=
  ⟨3, 127, by norm_num, by norm_num, by norm_num⟩
private theorem exists_131 (he : Even 131) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 131 :=
  absurd he (by decide)
private theorem exists_132 (he : Even 132) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 132 :=
  ⟨5, 127, by norm_num, by norm_num, by norm_num⟩
private theorem exists_133 (he : Even 133) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 133 :=
  absurd he (by decide)
private theorem exists_134 (he : Even 134) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 134 :=
  ⟨3, 131, by norm_num, by norm_num, by norm_num⟩
private theorem exists_135 (he : Even 135) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 135 :=
  absurd he (by decide)
private theorem exists_136 (he : Even 136) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 136 :=
  ⟨5, 131, by norm_num, by norm_num, by norm_num⟩
private theorem exists_137 (he : Even 137) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 137 :=
  absurd he (by decide)
private theorem exists_138 (he : Even 138) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 138 :=
  ⟨7, 131, by norm_num, by norm_num, by norm_num⟩
private theorem exists_139 (he : Even 139) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 139 :=
  absurd he (by decide)
private theorem exists_140 (he : Even 140) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 140 :=
  ⟨3, 137, by norm_num, by norm_num, by norm_num⟩
private theorem exists_141 (he : Even 141) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 141 :=
  absurd he (by decide)
private theorem exists_142 (he : Even 142) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 142 :=
  ⟨3, 139, by norm_num, by norm_num, by norm_num⟩
private theorem exists_143 (he : Even 143) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 143 :=
  absurd he (by decide)
private theorem exists_144 (he : Even 144) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 144 :=
  ⟨5, 139, by norm_num, by norm_num, by norm_num⟩
private theorem exists_145 (he : Even 145) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 145 :=
  absurd he (by decide)
private theorem exists_146 (he : Even 146) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 146 :=
  ⟨7, 139, by norm_num, by norm_num, by norm_num⟩
private theorem exists_147 (he : Even 147) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 147 :=
  absurd he (by decide)
private theorem exists_148 (he : Even 148) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 148 :=
  ⟨11, 137, by norm_num, by norm_num, by norm_num⟩
private theorem exists_149 (he : Even 149) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 149 :=
  absurd he (by decide)
private theorem exists_150 (he : Even 150) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 150 :=
  ⟨11, 139, by norm_num, by norm_num, by norm_num⟩
private theorem exists_151 (he : Even 151) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 151 :=
  absurd he (by decide)
private theorem exists_152 (he : Even 152) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 152 :=
  ⟨3, 149, by norm_num, by norm_num, by norm_num⟩
private theorem exists_153 (he : Even 153) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 153 :=
  absurd he (by decide)
private theorem exists_154 (he : Even 154) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 154 :=
  ⟨3, 151, by norm_num, by norm_num, by norm_num⟩
private theorem exists_155 (he : Even 155) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 155 :=
  absurd he (by decide)
private theorem exists_156 (he : Even 156) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 156 :=
  ⟨5, 151, by norm_num, by norm_num, by norm_num⟩
private theorem exists_157 (he : Even 157) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 157 :=
  absurd he (by decide)
private theorem exists_block_8_27 (m : ℕ) (hlo : 8 ≤ m) (hhi : m ≤ 27) (he : Even m) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = m := by
  interval_cases m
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
private theorem exists_block_28_47 (m : ℕ) (hlo : 28 ≤ m) (hhi : m ≤ 47) (he : Even m) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = m := by
  interval_cases m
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
private theorem exists_block_48_67 (m : ℕ) (hlo : 48 ≤ m) (hhi : m ≤ 67) (he : Even m) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = m := by
  interval_cases m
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
private theorem exists_block_68_87 (m : ℕ) (hlo : 68 ≤ m) (hhi : m ≤ 87) (he : Even m) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = m := by
  interval_cases m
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
private theorem exists_block_88_107 (m : ℕ) (hlo : 88 ≤ m) (hhi : m ≤ 107) (he : Even m) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = m := by
  interval_cases m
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
private theorem exists_block_108_127 (m : ℕ) (hlo : 108 ≤ m) (hhi : m ≤ 127) (he : Even m) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = m := by
  interval_cases m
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
private theorem exists_block_128_147 (m : ℕ) (hlo : 128 ≤ m) (hhi : m ≤ 147) (he : Even m) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = m := by
  interval_cases m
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
private theorem exists_block_148_157 (m : ℕ) (hlo : 148 ≤ m) (hhi : m ≤ 157) (he : Even m) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = m := by
  interval_cases m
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

private theorem exists_of_range (m : ℕ) (hn : 7 < m) (hN : m ≤ 157) (he : Even m) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = m := by
  rcases Nat.lt_or_ge m 28 with h28 | h28
  · exact exists_block_8_27 m (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h28) he
  rcases Nat.lt_or_ge m 48 with h48 | h48
  · exact exists_block_28_47 m h28 (Nat.lt_succ_iff.mp h48) he
  rcases Nat.lt_or_ge m 68 with h68 | h68
  · exact exists_block_48_67 m h48 (Nat.lt_succ_iff.mp h68) he
  rcases Nat.lt_or_ge m 88 with h88 | h88
  · exact exists_block_68_87 m h68 (Nat.lt_succ_iff.mp h88) he
  rcases Nat.lt_or_ge m 108 with h108 | h108
  · exact exists_block_88_107 m h88 (Nat.lt_succ_iff.mp h108) he
  rcases Nat.lt_or_ge m 128 with h128 | h128
  · exact exists_block_108_127 m h108 (Nat.lt_succ_iff.mp h128) he
  rcases Nat.lt_or_ge m 148 with h148 | h148
  · exact exists_block_128_147 m h128 (Nat.lt_succ_iff.mp h148) he
  exact exists_block_148_157 m h148 hN he

def H1 : Prop :=
  ∀ m : ℕ, 8 ≤ m → m ≤ 157 → Even m → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = m

def H2 : Prop :=
  ∀ m : ℕ, 157 < m → m ≤ 4000000000000000000 → Even m → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = m

theorem H1_holds : H1 := by
  intro m hn hN he
  exact exists_of_range m hn hN he

theorem main : H1 → H2 → OMA.R_oeis_a395056_R1_H1_R1.H1 := by
  intro h1 h2 m hl hu he
  rcases Nat.lt_or_ge 157 m with h | h
  · exact h2 m h hu he
  · exact h1 m hl h he

end OMA.R_oeis_a395056_R1_H1_R1_H1_R1
