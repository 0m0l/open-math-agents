import OMAReductions.R_oeis_a053728_R1
import Mathlib

/-
  Every m with 8 ≤ m ≤ 157: if m is even it is a sum of two primes.
  The leftover is every m > 157.
-/

namespace OMA.R_oeis_a053728_R1_H1_R1

private theorem exists_8 (hE : Even 8) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 8 :=
  ⟨3, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9 (hE : Even 9) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 9 :=
  absurd hE (by decide)
private theorem exists_10 (hE : Even 10) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 10 :=
  ⟨3, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_11 (hE : Even 11) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 11 :=
  absurd hE (by decide)
private theorem exists_12 (hE : Even 12) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 12 :=
  ⟨5, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_13 (hE : Even 13) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 13 :=
  absurd hE (by decide)
private theorem exists_14 (hE : Even 14) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 14 :=
  ⟨3, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_15 (hE : Even 15) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 15 :=
  absurd hE (by decide)
private theorem exists_16 (hE : Even 16) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 16 :=
  ⟨3, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17 (hE : Even 17) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 17 :=
  absurd hE (by decide)
private theorem exists_18 (hE : Even 18) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 18 :=
  ⟨5, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_19 (hE : Even 19) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 19 :=
  absurd hE (by decide)
private theorem exists_20 (hE : Even 20) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 20 :=
  ⟨3, 17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_21 (hE : Even 21) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 21 :=
  absurd hE (by decide)
private theorem exists_22 (hE : Even 22) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 22 :=
  ⟨3, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_23 (hE : Even 23) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 23 :=
  absurd hE (by decide)
private theorem exists_24 (hE : Even 24) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 24 :=
  ⟨5, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_25 (hE : Even 25) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 25 :=
  absurd hE (by decide)
private theorem exists_26 (hE : Even 26) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 26 :=
  ⟨3, 23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_27 (hE : Even 27) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 27 :=
  absurd hE (by decide)
private theorem exists_28 (hE : Even 28) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 28 :=
  ⟨5, 23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_29 (hE : Even 29) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 29 :=
  absurd hE (by decide)
private theorem exists_30 (hE : Even 30) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 30 :=
  ⟨7, 23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_31 (hE : Even 31) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 31 :=
  absurd hE (by decide)
private theorem exists_32 (hE : Even 32) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 32 :=
  ⟨3, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_33 (hE : Even 33) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 33 :=
  absurd hE (by decide)
private theorem exists_34 (hE : Even 34) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 34 :=
  ⟨3, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_35 (hE : Even 35) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 35 :=
  absurd hE (by decide)
private theorem exists_36 (hE : Even 36) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 36 :=
  ⟨5, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_37 (hE : Even 37) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 37 :=
  absurd hE (by decide)
private theorem exists_38 (hE : Even 38) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 38 :=
  ⟨7, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_39 (hE : Even 39) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 39 :=
  absurd hE (by decide)
private theorem exists_40 (hE : Even 40) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 40 :=
  ⟨3, 37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_41 (hE : Even 41) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 41 :=
  absurd hE (by decide)
private theorem exists_42 (hE : Even 42) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 42 :=
  ⟨5, 37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_43 (hE : Even 43) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 43 :=
  absurd hE (by decide)
private theorem exists_44 (hE : Even 44) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 44 :=
  ⟨3, 41, by norm_num, by norm_num, by norm_num⟩
private theorem exists_45 (hE : Even 45) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 45 :=
  absurd hE (by decide)
private theorem exists_46 (hE : Even 46) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 46 :=
  ⟨3, 43, by norm_num, by norm_num, by norm_num⟩
private theorem exists_47 (hE : Even 47) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 47 :=
  absurd hE (by decide)
private theorem exists_48 (hE : Even 48) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 48 :=
  ⟨5, 43, by norm_num, by norm_num, by norm_num⟩
private theorem exists_49 (hE : Even 49) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 49 :=
  absurd hE (by decide)
private theorem exists_50 (hE : Even 50) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 50 :=
  ⟨3, 47, by norm_num, by norm_num, by norm_num⟩
private theorem exists_51 (hE : Even 51) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 51 :=
  absurd hE (by decide)
private theorem exists_52 (hE : Even 52) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 52 :=
  ⟨5, 47, by norm_num, by norm_num, by norm_num⟩
private theorem exists_53 (hE : Even 53) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 53 :=
  absurd hE (by decide)
private theorem exists_54 (hE : Even 54) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 54 :=
  ⟨7, 47, by norm_num, by norm_num, by norm_num⟩
private theorem exists_55 (hE : Even 55) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 55 :=
  absurd hE (by decide)
private theorem exists_56 (hE : Even 56) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 56 :=
  ⟨3, 53, by norm_num, by norm_num, by norm_num⟩
private theorem exists_57 (hE : Even 57) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 57 :=
  absurd hE (by decide)
private theorem exists_58 (hE : Even 58) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 58 :=
  ⟨5, 53, by norm_num, by norm_num, by norm_num⟩
private theorem exists_59 (hE : Even 59) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 59 :=
  absurd hE (by decide)
private theorem exists_60 (hE : Even 60) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 60 :=
  ⟨7, 53, by norm_num, by norm_num, by norm_num⟩
private theorem exists_61 (hE : Even 61) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 61 :=
  absurd hE (by decide)
private theorem exists_62 (hE : Even 62) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 62 :=
  ⟨3, 59, by norm_num, by norm_num, by norm_num⟩
private theorem exists_63 (hE : Even 63) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 63 :=
  absurd hE (by decide)
private theorem exists_64 (hE : Even 64) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 64 :=
  ⟨3, 61, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65 (hE : Even 65) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 65 :=
  absurd hE (by decide)
private theorem exists_66 (hE : Even 66) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 66 :=
  ⟨5, 61, by norm_num, by norm_num, by norm_num⟩
private theorem exists_67 (hE : Even 67) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 67 :=
  absurd hE (by decide)
private theorem exists_68 (hE : Even 68) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 68 :=
  ⟨7, 61, by norm_num, by norm_num, by norm_num⟩
private theorem exists_69 (hE : Even 69) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 69 :=
  absurd hE (by decide)
private theorem exists_70 (hE : Even 70) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 70 :=
  ⟨3, 67, by norm_num, by norm_num, by norm_num⟩
private theorem exists_71 (hE : Even 71) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 71 :=
  absurd hE (by decide)
private theorem exists_72 (hE : Even 72) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 72 :=
  ⟨5, 67, by norm_num, by norm_num, by norm_num⟩
private theorem exists_73 (hE : Even 73) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 73 :=
  absurd hE (by decide)
private theorem exists_74 (hE : Even 74) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 74 :=
  ⟨3, 71, by norm_num, by norm_num, by norm_num⟩
private theorem exists_75 (hE : Even 75) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 75 :=
  absurd hE (by decide)
private theorem exists_76 (hE : Even 76) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 76 :=
  ⟨3, 73, by norm_num, by norm_num, by norm_num⟩
private theorem exists_77 (hE : Even 77) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 77 :=
  absurd hE (by decide)
private theorem exists_78 (hE : Even 78) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 78 :=
  ⟨5, 73, by norm_num, by norm_num, by norm_num⟩
private theorem exists_79 (hE : Even 79) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 79 :=
  absurd hE (by decide)
private theorem exists_80 (hE : Even 80) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 80 :=
  ⟨7, 73, by norm_num, by norm_num, by norm_num⟩
private theorem exists_81 (hE : Even 81) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 81 :=
  absurd hE (by decide)
private theorem exists_82 (hE : Even 82) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 82 :=
  ⟨3, 79, by norm_num, by norm_num, by norm_num⟩
private theorem exists_83 (hE : Even 83) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 83 :=
  absurd hE (by decide)
private theorem exists_84 (hE : Even 84) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 84 :=
  ⟨5, 79, by norm_num, by norm_num, by norm_num⟩
private theorem exists_85 (hE : Even 85) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 85 :=
  absurd hE (by decide)
private theorem exists_86 (hE : Even 86) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 86 :=
  ⟨3, 83, by norm_num, by norm_num, by norm_num⟩
private theorem exists_87 (hE : Even 87) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 87 :=
  absurd hE (by decide)
private theorem exists_88 (hE : Even 88) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 88 :=
  ⟨5, 83, by norm_num, by norm_num, by norm_num⟩
private theorem exists_89 (hE : Even 89) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 89 :=
  absurd hE (by decide)
private theorem exists_90 (hE : Even 90) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 90 :=
  ⟨7, 83, by norm_num, by norm_num, by norm_num⟩
private theorem exists_91 (hE : Even 91) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 91 :=
  absurd hE (by decide)
private theorem exists_92 (hE : Even 92) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 92 :=
  ⟨3, 89, by norm_num, by norm_num, by norm_num⟩
private theorem exists_93 (hE : Even 93) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 93 :=
  absurd hE (by decide)
private theorem exists_94 (hE : Even 94) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 94 :=
  ⟨5, 89, by norm_num, by norm_num, by norm_num⟩
private theorem exists_95 (hE : Even 95) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 95 :=
  absurd hE (by decide)
private theorem exists_96 (hE : Even 96) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 96 :=
  ⟨7, 89, by norm_num, by norm_num, by norm_num⟩
private theorem exists_97 (hE : Even 97) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 97 :=
  absurd hE (by decide)
private theorem exists_98 (hE : Even 98) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 98 :=
  ⟨19, 79, by norm_num, by norm_num, by norm_num⟩
private theorem exists_99 (hE : Even 99) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 99 :=
  absurd hE (by decide)
private theorem exists_100 (hE : Even 100) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 100 :=
  ⟨3, 97, by norm_num, by norm_num, by norm_num⟩
private theorem exists_101 (hE : Even 101) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 101 :=
  absurd hE (by decide)
private theorem exists_102 (hE : Even 102) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 102 :=
  ⟨5, 97, by norm_num, by norm_num, by norm_num⟩
private theorem exists_103 (hE : Even 103) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 103 :=
  absurd hE (by decide)
private theorem exists_104 (hE : Even 104) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 104 :=
  ⟨3, 101, by norm_num, by norm_num, by norm_num⟩
private theorem exists_105 (hE : Even 105) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 105 :=
  absurd hE (by decide)
private theorem exists_106 (hE : Even 106) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 106 :=
  ⟨3, 103, by norm_num, by norm_num, by norm_num⟩
private theorem exists_107 (hE : Even 107) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 107 :=
  absurd hE (by decide)
private theorem exists_108 (hE : Even 108) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 108 :=
  ⟨5, 103, by norm_num, by norm_num, by norm_num⟩
private theorem exists_109 (hE : Even 109) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 109 :=
  absurd hE (by decide)
private theorem exists_110 (hE : Even 110) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 110 :=
  ⟨3, 107, by norm_num, by norm_num, by norm_num⟩
private theorem exists_111 (hE : Even 111) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 111 :=
  absurd hE (by decide)
private theorem exists_112 (hE : Even 112) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 112 :=
  ⟨3, 109, by norm_num, by norm_num, by norm_num⟩
private theorem exists_113 (hE : Even 113) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 113 :=
  absurd hE (by decide)
private theorem exists_114 (hE : Even 114) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 114 :=
  ⟨5, 109, by norm_num, by norm_num, by norm_num⟩
private theorem exists_115 (hE : Even 115) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 115 :=
  absurd hE (by decide)
private theorem exists_116 (hE : Even 116) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 116 :=
  ⟨3, 113, by norm_num, by norm_num, by norm_num⟩
private theorem exists_117 (hE : Even 117) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 117 :=
  absurd hE (by decide)
private theorem exists_118 (hE : Even 118) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 118 :=
  ⟨5, 113, by norm_num, by norm_num, by norm_num⟩
private theorem exists_119 (hE : Even 119) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 119 :=
  absurd hE (by decide)
private theorem exists_120 (hE : Even 120) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 120 :=
  ⟨7, 113, by norm_num, by norm_num, by norm_num⟩
private theorem exists_121 (hE : Even 121) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 121 :=
  absurd hE (by decide)
private theorem exists_122 (hE : Even 122) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 122 :=
  ⟨13, 109, by norm_num, by norm_num, by norm_num⟩
private theorem exists_123 (hE : Even 123) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 123 :=
  absurd hE (by decide)
private theorem exists_124 (hE : Even 124) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 124 :=
  ⟨11, 113, by norm_num, by norm_num, by norm_num⟩
private theorem exists_125 (hE : Even 125) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 125 :=
  absurd hE (by decide)
private theorem exists_126 (hE : Even 126) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 126 :=
  ⟨13, 113, by norm_num, by norm_num, by norm_num⟩
private theorem exists_127 (hE : Even 127) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 127 :=
  absurd hE (by decide)
private theorem exists_128 (hE : Even 128) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 128 :=
  ⟨19, 109, by norm_num, by norm_num, by norm_num⟩
private theorem exists_129 (hE : Even 129) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 129 :=
  absurd hE (by decide)
private theorem exists_130 (hE : Even 130) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 130 :=
  ⟨3, 127, by norm_num, by norm_num, by norm_num⟩
private theorem exists_131 (hE : Even 131) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 131 :=
  absurd hE (by decide)
private theorem exists_132 (hE : Even 132) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 132 :=
  ⟨5, 127, by norm_num, by norm_num, by norm_num⟩
private theorem exists_133 (hE : Even 133) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 133 :=
  absurd hE (by decide)
private theorem exists_134 (hE : Even 134) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 134 :=
  ⟨3, 131, by norm_num, by norm_num, by norm_num⟩
private theorem exists_135 (hE : Even 135) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 135 :=
  absurd hE (by decide)
private theorem exists_136 (hE : Even 136) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 136 :=
  ⟨5, 131, by norm_num, by norm_num, by norm_num⟩
private theorem exists_137 (hE : Even 137) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 137 :=
  absurd hE (by decide)
private theorem exists_138 (hE : Even 138) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 138 :=
  ⟨7, 131, by norm_num, by norm_num, by norm_num⟩
private theorem exists_139 (hE : Even 139) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 139 :=
  absurd hE (by decide)
private theorem exists_140 (hE : Even 140) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 140 :=
  ⟨3, 137, by norm_num, by norm_num, by norm_num⟩
private theorem exists_141 (hE : Even 141) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 141 :=
  absurd hE (by decide)
private theorem exists_142 (hE : Even 142) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 142 :=
  ⟨3, 139, by norm_num, by norm_num, by norm_num⟩
private theorem exists_143 (hE : Even 143) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 143 :=
  absurd hE (by decide)
private theorem exists_144 (hE : Even 144) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 144 :=
  ⟨5, 139, by norm_num, by norm_num, by norm_num⟩
private theorem exists_145 (hE : Even 145) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 145 :=
  absurd hE (by decide)
private theorem exists_146 (hE : Even 146) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 146 :=
  ⟨7, 139, by norm_num, by norm_num, by norm_num⟩
private theorem exists_147 (hE : Even 147) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 147 :=
  absurd hE (by decide)
private theorem exists_148 (hE : Even 148) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 148 :=
  ⟨11, 137, by norm_num, by norm_num, by norm_num⟩
private theorem exists_149 (hE : Even 149) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 149 :=
  absurd hE (by decide)
private theorem exists_150 (hE : Even 150) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 150 :=
  ⟨11, 139, by norm_num, by norm_num, by norm_num⟩
private theorem exists_151 (hE : Even 151) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 151 :=
  absurd hE (by decide)
private theorem exists_152 (hE : Even 152) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 152 :=
  ⟨3, 149, by norm_num, by norm_num, by norm_num⟩
private theorem exists_153 (hE : Even 153) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 153 :=
  absurd hE (by decide)
private theorem exists_154 (hE : Even 154) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 154 :=
  ⟨3, 151, by norm_num, by norm_num, by norm_num⟩
private theorem exists_155 (hE : Even 155) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 155 :=
  absurd hE (by decide)
private theorem exists_156 (hE : Even 156) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 156 :=
  ⟨5, 151, by norm_num, by norm_num, by norm_num⟩
private theorem exists_157 (hE : Even 157) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 157 :=
  absurd hE (by decide)
private theorem exists_block_8_27 (m : ℕ) (hlo : 8 ≤ m) (hhi : m ≤ 27) (hE : Even m) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = m := by
  interval_cases m
  · exact exists_8 hE
  · exact exists_9 hE
  · exact exists_10 hE
  · exact exists_11 hE
  · exact exists_12 hE
  · exact exists_13 hE
  · exact exists_14 hE
  · exact exists_15 hE
  · exact exists_16 hE
  · exact exists_17 hE
  · exact exists_18 hE
  · exact exists_19 hE
  · exact exists_20 hE
  · exact exists_21 hE
  · exact exists_22 hE
  · exact exists_23 hE
  · exact exists_24 hE
  · exact exists_25 hE
  · exact exists_26 hE
  · exact exists_27 hE
private theorem exists_block_28_47 (m : ℕ) (hlo : 28 ≤ m) (hhi : m ≤ 47) (hE : Even m) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = m := by
  interval_cases m
  · exact exists_28 hE
  · exact exists_29 hE
  · exact exists_30 hE
  · exact exists_31 hE
  · exact exists_32 hE
  · exact exists_33 hE
  · exact exists_34 hE
  · exact exists_35 hE
  · exact exists_36 hE
  · exact exists_37 hE
  · exact exists_38 hE
  · exact exists_39 hE
  · exact exists_40 hE
  · exact exists_41 hE
  · exact exists_42 hE
  · exact exists_43 hE
  · exact exists_44 hE
  · exact exists_45 hE
  · exact exists_46 hE
  · exact exists_47 hE
private theorem exists_block_48_67 (m : ℕ) (hlo : 48 ≤ m) (hhi : m ≤ 67) (hE : Even m) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = m := by
  interval_cases m
  · exact exists_48 hE
  · exact exists_49 hE
  · exact exists_50 hE
  · exact exists_51 hE
  · exact exists_52 hE
  · exact exists_53 hE
  · exact exists_54 hE
  · exact exists_55 hE
  · exact exists_56 hE
  · exact exists_57 hE
  · exact exists_58 hE
  · exact exists_59 hE
  · exact exists_60 hE
  · exact exists_61 hE
  · exact exists_62 hE
  · exact exists_63 hE
  · exact exists_64 hE
  · exact exists_65 hE
  · exact exists_66 hE
  · exact exists_67 hE
private theorem exists_block_68_87 (m : ℕ) (hlo : 68 ≤ m) (hhi : m ≤ 87) (hE : Even m) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = m := by
  interval_cases m
  · exact exists_68 hE
  · exact exists_69 hE
  · exact exists_70 hE
  · exact exists_71 hE
  · exact exists_72 hE
  · exact exists_73 hE
  · exact exists_74 hE
  · exact exists_75 hE
  · exact exists_76 hE
  · exact exists_77 hE
  · exact exists_78 hE
  · exact exists_79 hE
  · exact exists_80 hE
  · exact exists_81 hE
  · exact exists_82 hE
  · exact exists_83 hE
  · exact exists_84 hE
  · exact exists_85 hE
  · exact exists_86 hE
  · exact exists_87 hE
private theorem exists_block_88_107 (m : ℕ) (hlo : 88 ≤ m) (hhi : m ≤ 107) (hE : Even m) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = m := by
  interval_cases m
  · exact exists_88 hE
  · exact exists_89 hE
  · exact exists_90 hE
  · exact exists_91 hE
  · exact exists_92 hE
  · exact exists_93 hE
  · exact exists_94 hE
  · exact exists_95 hE
  · exact exists_96 hE
  · exact exists_97 hE
  · exact exists_98 hE
  · exact exists_99 hE
  · exact exists_100 hE
  · exact exists_101 hE
  · exact exists_102 hE
  · exact exists_103 hE
  · exact exists_104 hE
  · exact exists_105 hE
  · exact exists_106 hE
  · exact exists_107 hE
private theorem exists_block_108_127 (m : ℕ) (hlo : 108 ≤ m) (hhi : m ≤ 127) (hE : Even m) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = m := by
  interval_cases m
  · exact exists_108 hE
  · exact exists_109 hE
  · exact exists_110 hE
  · exact exists_111 hE
  · exact exists_112 hE
  · exact exists_113 hE
  · exact exists_114 hE
  · exact exists_115 hE
  · exact exists_116 hE
  · exact exists_117 hE
  · exact exists_118 hE
  · exact exists_119 hE
  · exact exists_120 hE
  · exact exists_121 hE
  · exact exists_122 hE
  · exact exists_123 hE
  · exact exists_124 hE
  · exact exists_125 hE
  · exact exists_126 hE
  · exact exists_127 hE
private theorem exists_block_128_147 (m : ℕ) (hlo : 128 ≤ m) (hhi : m ≤ 147) (hE : Even m) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = m := by
  interval_cases m
  · exact exists_128 hE
  · exact exists_129 hE
  · exact exists_130 hE
  · exact exists_131 hE
  · exact exists_132 hE
  · exact exists_133 hE
  · exact exists_134 hE
  · exact exists_135 hE
  · exact exists_136 hE
  · exact exists_137 hE
  · exact exists_138 hE
  · exact exists_139 hE
  · exact exists_140 hE
  · exact exists_141 hE
  · exact exists_142 hE
  · exact exists_143 hE
  · exact exists_144 hE
  · exact exists_145 hE
  · exact exists_146 hE
  · exact exists_147 hE
private theorem exists_block_148_157 (m : ℕ) (hlo : 148 ≤ m) (hhi : m ≤ 157) (hE : Even m) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = m := by
  interval_cases m
  · exact exists_148 hE
  · exact exists_149 hE
  · exact exists_150 hE
  · exact exists_151 hE
  · exact exists_152 hE
  · exact exists_153 hE
  · exact exists_154 hE
  · exact exists_155 hE
  · exact exists_156 hE
  · exact exists_157 hE

private theorem exists_of_range (m : ℕ) (hn : 7 < m) (hN : m ≤ 157) (hE : Even m) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = m := by
  rcases Nat.lt_or_ge m 28 with h28 | h28
  · exact exists_block_8_27 m (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h28) hE
  rcases Nat.lt_or_ge m 48 with h48 | h48
  · exact exists_block_28_47 m h28 (Nat.lt_succ_iff.mp h48) hE
  rcases Nat.lt_or_ge m 68 with h68 | h68
  · exact exists_block_48_67 m h48 (Nat.lt_succ_iff.mp h68) hE
  rcases Nat.lt_or_ge m 88 with h88 | h88
  · exact exists_block_68_87 m h68 (Nat.lt_succ_iff.mp h88) hE
  rcases Nat.lt_or_ge m 108 with h108 | h108
  · exact exists_block_88_107 m h88 (Nat.lt_succ_iff.mp h108) hE
  rcases Nat.lt_or_ge m 128 with h128 | h128
  · exact exists_block_108_127 m h108 (Nat.lt_succ_iff.mp h128) hE
  rcases Nat.lt_or_ge m 148 with h148 | h148
  · exact exists_block_128_147 m h128 (Nat.lt_succ_iff.mp h148) hE
  exact exists_block_148_157 m h148 hN hE

def H1 : Prop :=
  ∀ m : ℕ, 8 ≤ m → m ≤ 157 → Even m → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = m

def H2 : Prop :=
  ∀ m : ℕ, 157 < m → Even m → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = m

theorem H1_holds : H1 := by
  intro m hn hN hE
  exact exists_of_range m hn hN hE

theorem main : H1 → H2 → OMA.R_oeis_a053728_R1.H1 := by
  intro h1 h2 m hE hl
  rcases Nat.lt_or_ge 157 m with h | h
  · exact h2 m h hE
  · exact h1 m hl h hE

end OMA.R_oeis_a053728_R1_H1_R1
