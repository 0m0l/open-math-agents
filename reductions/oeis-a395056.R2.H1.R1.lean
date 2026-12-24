import OMAReductions.R_oeis_a395056_R2
import Mathlib

/-
  Every m with 8 ≤ m ≤ 157: if 4 | m, m = p + q with p, q prime.
  The leftover is every m > 157.
-/

namespace OMA.R_oeis_a395056_R2_H1_R1

private theorem exists_8 (hd : 4 ∣ 8) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=8 :=
  ⟨3, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9 (hd : 4 ∣ 9) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=9 :=
  absurd hd (by decide)
private theorem exists_10 (hd : 4 ∣ 10) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=10 :=
  absurd hd (by decide)
private theorem exists_11 (hd : 4 ∣ 11) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=11 :=
  absurd hd (by decide)
private theorem exists_12 (hd : 4 ∣ 12) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=12 :=
  ⟨5, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_13 (hd : 4 ∣ 13) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=13 :=
  absurd hd (by decide)
private theorem exists_14 (hd : 4 ∣ 14) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=14 :=
  absurd hd (by decide)
private theorem exists_15 (hd : 4 ∣ 15) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=15 :=
  absurd hd (by decide)
private theorem exists_16 (hd : 4 ∣ 16) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=16 :=
  ⟨3, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17 (hd : 4 ∣ 17) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=17 :=
  absurd hd (by decide)
private theorem exists_18 (hd : 4 ∣ 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=18 :=
  absurd hd (by decide)
private theorem exists_19 (hd : 4 ∣ 19) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=19 :=
  absurd hd (by decide)
private theorem exists_20 (hd : 4 ∣ 20) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=20 :=
  ⟨3, 17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_21 (hd : 4 ∣ 21) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=21 :=
  absurd hd (by decide)
private theorem exists_22 (hd : 4 ∣ 22) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=22 :=
  absurd hd (by decide)
private theorem exists_23 (hd : 4 ∣ 23) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=23 :=
  absurd hd (by decide)
private theorem exists_24 (hd : 4 ∣ 24) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=24 :=
  ⟨5, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_25 (hd : 4 ∣ 25) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=25 :=
  absurd hd (by decide)
private theorem exists_26 (hd : 4 ∣ 26) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=26 :=
  absurd hd (by decide)
private theorem exists_27 (hd : 4 ∣ 27) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=27 :=
  absurd hd (by decide)
private theorem exists_28 (hd : 4 ∣ 28) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=28 :=
  ⟨5, 23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_29 (hd : 4 ∣ 29) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=29 :=
  absurd hd (by decide)
private theorem exists_30 (hd : 4 ∣ 30) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=30 :=
  absurd hd (by decide)
private theorem exists_31 (hd : 4 ∣ 31) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=31 :=
  absurd hd (by decide)
private theorem exists_32 (hd : 4 ∣ 32) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=32 :=
  ⟨3, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_33 (hd : 4 ∣ 33) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=33 :=
  absurd hd (by decide)
private theorem exists_34 (hd : 4 ∣ 34) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=34 :=
  absurd hd (by decide)
private theorem exists_35 (hd : 4 ∣ 35) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=35 :=
  absurd hd (by decide)
private theorem exists_36 (hd : 4 ∣ 36) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=36 :=
  ⟨5, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_37 (hd : 4 ∣ 37) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=37 :=
  absurd hd (by decide)
private theorem exists_38 (hd : 4 ∣ 38) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=38 :=
  absurd hd (by decide)
private theorem exists_39 (hd : 4 ∣ 39) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=39 :=
  absurd hd (by decide)
private theorem exists_40 (hd : 4 ∣ 40) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=40 :=
  ⟨3, 37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_41 (hd : 4 ∣ 41) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=41 :=
  absurd hd (by decide)
private theorem exists_42 (hd : 4 ∣ 42) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=42 :=
  absurd hd (by decide)
private theorem exists_43 (hd : 4 ∣ 43) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=43 :=
  absurd hd (by decide)
private theorem exists_44 (hd : 4 ∣ 44) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=44 :=
  ⟨3, 41, by norm_num, by norm_num, by norm_num⟩
private theorem exists_45 (hd : 4 ∣ 45) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=45 :=
  absurd hd (by decide)
private theorem exists_46 (hd : 4 ∣ 46) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=46 :=
  absurd hd (by decide)
private theorem exists_47 (hd : 4 ∣ 47) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=47 :=
  absurd hd (by decide)
private theorem exists_48 (hd : 4 ∣ 48) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=48 :=
  ⟨5, 43, by norm_num, by norm_num, by norm_num⟩
private theorem exists_49 (hd : 4 ∣ 49) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=49 :=
  absurd hd (by decide)
private theorem exists_50 (hd : 4 ∣ 50) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=50 :=
  absurd hd (by decide)
private theorem exists_51 (hd : 4 ∣ 51) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=51 :=
  absurd hd (by decide)
private theorem exists_52 (hd : 4 ∣ 52) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=52 :=
  ⟨5, 47, by norm_num, by norm_num, by norm_num⟩
private theorem exists_53 (hd : 4 ∣ 53) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=53 :=
  absurd hd (by decide)
private theorem exists_54 (hd : 4 ∣ 54) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=54 :=
  absurd hd (by decide)
private theorem exists_55 (hd : 4 ∣ 55) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=55 :=
  absurd hd (by decide)
private theorem exists_56 (hd : 4 ∣ 56) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=56 :=
  ⟨3, 53, by norm_num, by norm_num, by norm_num⟩
private theorem exists_57 (hd : 4 ∣ 57) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=57 :=
  absurd hd (by decide)
private theorem exists_58 (hd : 4 ∣ 58) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=58 :=
  absurd hd (by decide)
private theorem exists_59 (hd : 4 ∣ 59) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=59 :=
  absurd hd (by decide)
private theorem exists_60 (hd : 4 ∣ 60) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=60 :=
  ⟨7, 53, by norm_num, by norm_num, by norm_num⟩
private theorem exists_61 (hd : 4 ∣ 61) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=61 :=
  absurd hd (by decide)
private theorem exists_62 (hd : 4 ∣ 62) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=62 :=
  absurd hd (by decide)
private theorem exists_63 (hd : 4 ∣ 63) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=63 :=
  absurd hd (by decide)
private theorem exists_64 (hd : 4 ∣ 64) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=64 :=
  ⟨3, 61, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65 (hd : 4 ∣ 65) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=65 :=
  absurd hd (by decide)
private theorem exists_66 (hd : 4 ∣ 66) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=66 :=
  absurd hd (by decide)
private theorem exists_67 (hd : 4 ∣ 67) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=67 :=
  absurd hd (by decide)
private theorem exists_68 (hd : 4 ∣ 68) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=68 :=
  ⟨7, 61, by norm_num, by norm_num, by norm_num⟩
private theorem exists_69 (hd : 4 ∣ 69) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=69 :=
  absurd hd (by decide)
private theorem exists_70 (hd : 4 ∣ 70) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=70 :=
  absurd hd (by decide)
private theorem exists_71 (hd : 4 ∣ 71) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=71 :=
  absurd hd (by decide)
private theorem exists_72 (hd : 4 ∣ 72) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=72 :=
  ⟨5, 67, by norm_num, by norm_num, by norm_num⟩
private theorem exists_73 (hd : 4 ∣ 73) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=73 :=
  absurd hd (by decide)
private theorem exists_74 (hd : 4 ∣ 74) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=74 :=
  absurd hd (by decide)
private theorem exists_75 (hd : 4 ∣ 75) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=75 :=
  absurd hd (by decide)
private theorem exists_76 (hd : 4 ∣ 76) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=76 :=
  ⟨3, 73, by norm_num, by norm_num, by norm_num⟩
private theorem exists_77 (hd : 4 ∣ 77) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=77 :=
  absurd hd (by decide)
private theorem exists_78 (hd : 4 ∣ 78) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=78 :=
  absurd hd (by decide)
private theorem exists_79 (hd : 4 ∣ 79) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=79 :=
  absurd hd (by decide)
private theorem exists_80 (hd : 4 ∣ 80) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=80 :=
  ⟨7, 73, by norm_num, by norm_num, by norm_num⟩
private theorem exists_81 (hd : 4 ∣ 81) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=81 :=
  absurd hd (by decide)
private theorem exists_82 (hd : 4 ∣ 82) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=82 :=
  absurd hd (by decide)
private theorem exists_83 (hd : 4 ∣ 83) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=83 :=
  absurd hd (by decide)
private theorem exists_84 (hd : 4 ∣ 84) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=84 :=
  ⟨5, 79, by norm_num, by norm_num, by norm_num⟩
private theorem exists_85 (hd : 4 ∣ 85) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=85 :=
  absurd hd (by decide)
private theorem exists_86 (hd : 4 ∣ 86) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=86 :=
  absurd hd (by decide)
private theorem exists_87 (hd : 4 ∣ 87) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=87 :=
  absurd hd (by decide)
private theorem exists_88 (hd : 4 ∣ 88) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=88 :=
  ⟨5, 83, by norm_num, by norm_num, by norm_num⟩
private theorem exists_89 (hd : 4 ∣ 89) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=89 :=
  absurd hd (by decide)
private theorem exists_90 (hd : 4 ∣ 90) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=90 :=
  absurd hd (by decide)
private theorem exists_91 (hd : 4 ∣ 91) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=91 :=
  absurd hd (by decide)
private theorem exists_92 (hd : 4 ∣ 92) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=92 :=
  ⟨3, 89, by norm_num, by norm_num, by norm_num⟩
private theorem exists_93 (hd : 4 ∣ 93) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=93 :=
  absurd hd (by decide)
private theorem exists_94 (hd : 4 ∣ 94) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=94 :=
  absurd hd (by decide)
private theorem exists_95 (hd : 4 ∣ 95) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=95 :=
  absurd hd (by decide)
private theorem exists_96 (hd : 4 ∣ 96) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=96 :=
  ⟨7, 89, by norm_num, by norm_num, by norm_num⟩
private theorem exists_97 (hd : 4 ∣ 97) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=97 :=
  absurd hd (by decide)
private theorem exists_98 (hd : 4 ∣ 98) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=98 :=
  absurd hd (by decide)
private theorem exists_99 (hd : 4 ∣ 99) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=99 :=
  absurd hd (by decide)
private theorem exists_100 (hd : 4 ∣ 100) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=100 :=
  ⟨3, 97, by norm_num, by norm_num, by norm_num⟩
private theorem exists_101 (hd : 4 ∣ 101) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=101 :=
  absurd hd (by decide)
private theorem exists_102 (hd : 4 ∣ 102) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=102 :=
  absurd hd (by decide)
private theorem exists_103 (hd : 4 ∣ 103) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=103 :=
  absurd hd (by decide)
private theorem exists_104 (hd : 4 ∣ 104) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=104 :=
  ⟨3, 101, by norm_num, by norm_num, by norm_num⟩
private theorem exists_105 (hd : 4 ∣ 105) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=105 :=
  absurd hd (by decide)
private theorem exists_106 (hd : 4 ∣ 106) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=106 :=
  absurd hd (by decide)
private theorem exists_107 (hd : 4 ∣ 107) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=107 :=
  absurd hd (by decide)
private theorem exists_108 (hd : 4 ∣ 108) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=108 :=
  ⟨5, 103, by norm_num, by norm_num, by norm_num⟩
private theorem exists_109 (hd : 4 ∣ 109) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=109 :=
  absurd hd (by decide)
private theorem exists_110 (hd : 4 ∣ 110) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=110 :=
  absurd hd (by decide)
private theorem exists_111 (hd : 4 ∣ 111) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=111 :=
  absurd hd (by decide)
private theorem exists_112 (hd : 4 ∣ 112) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=112 :=
  ⟨3, 109, by norm_num, by norm_num, by norm_num⟩
private theorem exists_113 (hd : 4 ∣ 113) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=113 :=
  absurd hd (by decide)
private theorem exists_114 (hd : 4 ∣ 114) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=114 :=
  absurd hd (by decide)
private theorem exists_115 (hd : 4 ∣ 115) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=115 :=
  absurd hd (by decide)
private theorem exists_116 (hd : 4 ∣ 116) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=116 :=
  ⟨3, 113, by norm_num, by norm_num, by norm_num⟩
private theorem exists_117 (hd : 4 ∣ 117) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=117 :=
  absurd hd (by decide)
private theorem exists_118 (hd : 4 ∣ 118) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=118 :=
  absurd hd (by decide)
private theorem exists_119 (hd : 4 ∣ 119) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=119 :=
  absurd hd (by decide)
private theorem exists_120 (hd : 4 ∣ 120) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=120 :=
  ⟨7, 113, by norm_num, by norm_num, by norm_num⟩
private theorem exists_121 (hd : 4 ∣ 121) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=121 :=
  absurd hd (by decide)
private theorem exists_122 (hd : 4 ∣ 122) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=122 :=
  absurd hd (by decide)
private theorem exists_123 (hd : 4 ∣ 123) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=123 :=
  absurd hd (by decide)
private theorem exists_124 (hd : 4 ∣ 124) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=124 :=
  ⟨11, 113, by norm_num, by norm_num, by norm_num⟩
private theorem exists_125 (hd : 4 ∣ 125) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=125 :=
  absurd hd (by decide)
private theorem exists_126 (hd : 4 ∣ 126) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=126 :=
  absurd hd (by decide)
private theorem exists_127 (hd : 4 ∣ 127) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=127 :=
  absurd hd (by decide)
private theorem exists_128 (hd : 4 ∣ 128) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=128 :=
  ⟨19, 109, by norm_num, by norm_num, by norm_num⟩
private theorem exists_129 (hd : 4 ∣ 129) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=129 :=
  absurd hd (by decide)
private theorem exists_130 (hd : 4 ∣ 130) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=130 :=
  absurd hd (by decide)
private theorem exists_131 (hd : 4 ∣ 131) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=131 :=
  absurd hd (by decide)
private theorem exists_132 (hd : 4 ∣ 132) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=132 :=
  ⟨5, 127, by norm_num, by norm_num, by norm_num⟩
private theorem exists_133 (hd : 4 ∣ 133) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=133 :=
  absurd hd (by decide)
private theorem exists_134 (hd : 4 ∣ 134) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=134 :=
  absurd hd (by decide)
private theorem exists_135 (hd : 4 ∣ 135) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=135 :=
  absurd hd (by decide)
private theorem exists_136 (hd : 4 ∣ 136) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=136 :=
  ⟨5, 131, by norm_num, by norm_num, by norm_num⟩
private theorem exists_137 (hd : 4 ∣ 137) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=137 :=
  absurd hd (by decide)
private theorem exists_138 (hd : 4 ∣ 138) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=138 :=
  absurd hd (by decide)
private theorem exists_139 (hd : 4 ∣ 139) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=139 :=
  absurd hd (by decide)
private theorem exists_140 (hd : 4 ∣ 140) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=140 :=
  ⟨3, 137, by norm_num, by norm_num, by norm_num⟩
private theorem exists_141 (hd : 4 ∣ 141) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=141 :=
  absurd hd (by decide)
private theorem exists_142 (hd : 4 ∣ 142) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=142 :=
  absurd hd (by decide)
private theorem exists_143 (hd : 4 ∣ 143) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=143 :=
  absurd hd (by decide)
private theorem exists_144 (hd : 4 ∣ 144) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=144 :=
  ⟨5, 139, by norm_num, by norm_num, by norm_num⟩
private theorem exists_145 (hd : 4 ∣ 145) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=145 :=
  absurd hd (by decide)
private theorem exists_146 (hd : 4 ∣ 146) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=146 :=
  absurd hd (by decide)
private theorem exists_147 (hd : 4 ∣ 147) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=147 :=
  absurd hd (by decide)
private theorem exists_148 (hd : 4 ∣ 148) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=148 :=
  ⟨11, 137, by norm_num, by norm_num, by norm_num⟩
private theorem exists_149 (hd : 4 ∣ 149) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=149 :=
  absurd hd (by decide)
private theorem exists_150 (hd : 4 ∣ 150) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=150 :=
  absurd hd (by decide)
private theorem exists_151 (hd : 4 ∣ 151) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=151 :=
  absurd hd (by decide)
private theorem exists_152 (hd : 4 ∣ 152) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=152 :=
  ⟨3, 149, by norm_num, by norm_num, by norm_num⟩
private theorem exists_153 (hd : 4 ∣ 153) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=153 :=
  absurd hd (by decide)
private theorem exists_154 (hd : 4 ∣ 154) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=154 :=
  absurd hd (by decide)
private theorem exists_155 (hd : 4 ∣ 155) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=155 :=
  absurd hd (by decide)
private theorem exists_156 (hd : 4 ∣ 156) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=156 :=
  ⟨5, 151, by norm_num, by norm_num, by norm_num⟩
private theorem exists_157 (hd : 4 ∣ 157) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=157 :=
  absurd hd (by decide)
private theorem exists_block_8_27 (m : ℕ) (hlo : 8 ≤ m) (hhi : m ≤ 27) (hd : 4 ∣ m) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=m := by
  interval_cases m
  · exact exists_8 hd
  · exact exists_9 hd
  · exact exists_10 hd
  · exact exists_11 hd
  · exact exists_12 hd
  · exact exists_13 hd
  · exact exists_14 hd
  · exact exists_15 hd
  · exact exists_16 hd
  · exact exists_17 hd
  · exact exists_18 hd
  · exact exists_19 hd
  · exact exists_20 hd
  · exact exists_21 hd
  · exact exists_22 hd
  · exact exists_23 hd
  · exact exists_24 hd
  · exact exists_25 hd
  · exact exists_26 hd
  · exact exists_27 hd
private theorem exists_block_28_47 (m : ℕ) (hlo : 28 ≤ m) (hhi : m ≤ 47) (hd : 4 ∣ m) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=m := by
  interval_cases m
  · exact exists_28 hd
  · exact exists_29 hd
  · exact exists_30 hd
  · exact exists_31 hd
  · exact exists_32 hd
  · exact exists_33 hd
  · exact exists_34 hd
  · exact exists_35 hd
  · exact exists_36 hd
  · exact exists_37 hd
  · exact exists_38 hd
  · exact exists_39 hd
  · exact exists_40 hd
  · exact exists_41 hd
  · exact exists_42 hd
  · exact exists_43 hd
  · exact exists_44 hd
  · exact exists_45 hd
  · exact exists_46 hd
  · exact exists_47 hd
private theorem exists_block_48_67 (m : ℕ) (hlo : 48 ≤ m) (hhi : m ≤ 67) (hd : 4 ∣ m) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=m := by
  interval_cases m
  · exact exists_48 hd
  · exact exists_49 hd
  · exact exists_50 hd
  · exact exists_51 hd
  · exact exists_52 hd
  · exact exists_53 hd
  · exact exists_54 hd
  · exact exists_55 hd
  · exact exists_56 hd
  · exact exists_57 hd
  · exact exists_58 hd
  · exact exists_59 hd
  · exact exists_60 hd
  · exact exists_61 hd
  · exact exists_62 hd
  · exact exists_63 hd
  · exact exists_64 hd
  · exact exists_65 hd
  · exact exists_66 hd
  · exact exists_67 hd
private theorem exists_block_68_87 (m : ℕ) (hlo : 68 ≤ m) (hhi : m ≤ 87) (hd : 4 ∣ m) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=m := by
  interval_cases m
  · exact exists_68 hd
  · exact exists_69 hd
  · exact exists_70 hd
  · exact exists_71 hd
  · exact exists_72 hd
  · exact exists_73 hd
  · exact exists_74 hd
  · exact exists_75 hd
  · exact exists_76 hd
  · exact exists_77 hd
  · exact exists_78 hd
  · exact exists_79 hd
  · exact exists_80 hd
  · exact exists_81 hd
  · exact exists_82 hd
  · exact exists_83 hd
  · exact exists_84 hd
  · exact exists_85 hd
  · exact exists_86 hd
  · exact exists_87 hd
private theorem exists_block_88_107 (m : ℕ) (hlo : 88 ≤ m) (hhi : m ≤ 107) (hd : 4 ∣ m) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=m := by
  interval_cases m
  · exact exists_88 hd
  · exact exists_89 hd
  · exact exists_90 hd
  · exact exists_91 hd
  · exact exists_92 hd
  · exact exists_93 hd
  · exact exists_94 hd
  · exact exists_95 hd
  · exact exists_96 hd
  · exact exists_97 hd
  · exact exists_98 hd
  · exact exists_99 hd
  · exact exists_100 hd
  · exact exists_101 hd
  · exact exists_102 hd
  · exact exists_103 hd
  · exact exists_104 hd
  · exact exists_105 hd
  · exact exists_106 hd
  · exact exists_107 hd
private theorem exists_block_108_127 (m : ℕ) (hlo : 108 ≤ m) (hhi : m ≤ 127) (hd : 4 ∣ m) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=m := by
  interval_cases m
  · exact exists_108 hd
  · exact exists_109 hd
  · exact exists_110 hd
  · exact exists_111 hd
  · exact exists_112 hd
  · exact exists_113 hd
  · exact exists_114 hd
  · exact exists_115 hd
  · exact exists_116 hd
  · exact exists_117 hd
  · exact exists_118 hd
  · exact exists_119 hd
  · exact exists_120 hd
  · exact exists_121 hd
  · exact exists_122 hd
  · exact exists_123 hd
  · exact exists_124 hd
  · exact exists_125 hd
  · exact exists_126 hd
  · exact exists_127 hd
private theorem exists_block_128_147 (m : ℕ) (hlo : 128 ≤ m) (hhi : m ≤ 147) (hd : 4 ∣ m) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=m := by
  interval_cases m
  · exact exists_128 hd
  · exact exists_129 hd
  · exact exists_130 hd
  · exact exists_131 hd
  · exact exists_132 hd
  · exact exists_133 hd
  · exact exists_134 hd
  · exact exists_135 hd
  · exact exists_136 hd
  · exact exists_137 hd
  · exact exists_138 hd
  · exact exists_139 hd
  · exact exists_140 hd
  · exact exists_141 hd
  · exact exists_142 hd
  · exact exists_143 hd
  · exact exists_144 hd
  · exact exists_145 hd
  · exact exists_146 hd
  · exact exists_147 hd
private theorem exists_block_148_157 (m : ℕ) (hlo : 148 ≤ m) (hhi : m ≤ 157) (hd : 4 ∣ m) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=m := by
  interval_cases m
  · exact exists_148 hd
  · exact exists_149 hd
  · exact exists_150 hd
  · exact exists_151 hd
  · exact exists_152 hd
  · exact exists_153 hd
  · exact exists_154 hd
  · exact exists_155 hd
  · exact exists_156 hd
  · exact exists_157 hd

private theorem exists_of_range (m : ℕ) (hn : 7 < m) (hN : m ≤ 157) (hd : 4 ∣ m) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=m := by
  rcases Nat.lt_or_ge m 28 with h28 | h28
  · exact exists_block_8_27 m (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h28) hd
  rcases Nat.lt_or_ge m 48 with h48 | h48
  · exact exists_block_28_47 m h28 (Nat.lt_succ_iff.mp h48) hd
  rcases Nat.lt_or_ge m 68 with h68 | h68
  · exact exists_block_48_67 m h48 (Nat.lt_succ_iff.mp h68) hd
  rcases Nat.lt_or_ge m 88 with h88 | h88
  · exact exists_block_68_87 m h68 (Nat.lt_succ_iff.mp h88) hd
  rcases Nat.lt_or_ge m 108 with h108 | h108
  · exact exists_block_88_107 m h88 (Nat.lt_succ_iff.mp h108) hd
  rcases Nat.lt_or_ge m 128 with h128 | h128
  · exact exists_block_108_127 m h108 (Nat.lt_succ_iff.mp h128) hd
  rcases Nat.lt_or_ge m 148 with h148 | h148
  · exact exists_block_128_147 m h128 (Nat.lt_succ_iff.mp h148) hd
  exact exists_block_148_157 m h148 hN hd

def H1 : Prop :=
  ∀ m : ℕ, 8 ≤ m → m ≤ 157 → 4 ∣ m → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=m

def H2 : Prop :=
  ∀ m : ℕ, 157 < m → m ≤ 4000000000000000000 → 4 ∣ m → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=m

theorem H1_holds : H1 := by
  intro m hn hN hd
  exact exists_of_range m hn hN hd

theorem main : H1 → H2 → OMA.R_oeis_a395056_R2.H1 := by
  intro h1 h2 m hl hu hd
  rcases Nat.lt_or_ge 157 m with h | h
  · exact h2 m h hu hd
  · exact h1 m hl h hd

end OMA.R_oeis_a395056_R2_H1_R1
