import OMAReductions.R_oeis_a060035_R1
import Mathlib

/-
  For every n with 48 < n ≤ 148, the base-3 expansion of 2^n contains the digit 2.
  The leftover is every n > 148.
-/

namespace OMA.R_oeis_a060035_R1_H2_R1

private theorem exists_49 : 2 ∈ Nat.digits 3 (2 ^ 49) := by norm_num
private theorem exists_50 : 2 ∈ Nat.digits 3 (2 ^ 50) := by norm_num
private theorem exists_51 : 2 ∈ Nat.digits 3 (2 ^ 51) := by norm_num
private theorem exists_52 : 2 ∈ Nat.digits 3 (2 ^ 52) := by norm_num
private theorem exists_53 : 2 ∈ Nat.digits 3 (2 ^ 53) := by norm_num
private theorem exists_54 : 2 ∈ Nat.digits 3 (2 ^ 54) := by norm_num
private theorem exists_55 : 2 ∈ Nat.digits 3 (2 ^ 55) := by norm_num
private theorem exists_56 : 2 ∈ Nat.digits 3 (2 ^ 56) := by norm_num
private theorem exists_57 : 2 ∈ Nat.digits 3 (2 ^ 57) := by norm_num
private theorem exists_58 : 2 ∈ Nat.digits 3 (2 ^ 58) := by norm_num
private theorem exists_59 : 2 ∈ Nat.digits 3 (2 ^ 59) := by norm_num
private theorem exists_60 : 2 ∈ Nat.digits 3 (2 ^ 60) := by norm_num
private theorem exists_61 : 2 ∈ Nat.digits 3 (2 ^ 61) := by norm_num
private theorem exists_62 : 2 ∈ Nat.digits 3 (2 ^ 62) := by norm_num
private theorem exists_63 : 2 ∈ Nat.digits 3 (2 ^ 63) := by norm_num
private theorem exists_64 : 2 ∈ Nat.digits 3 (2 ^ 64) := by norm_num
private theorem exists_65 : 2 ∈ Nat.digits 3 (2 ^ 65) := by norm_num
private theorem exists_66 : 2 ∈ Nat.digits 3 (2 ^ 66) := by norm_num
private theorem exists_67 : 2 ∈ Nat.digits 3 (2 ^ 67) := by norm_num
private theorem exists_68 : 2 ∈ Nat.digits 3 (2 ^ 68) := by norm_num
private theorem exists_69 : 2 ∈ Nat.digits 3 (2 ^ 69) := by norm_num
private theorem exists_70 : 2 ∈ Nat.digits 3 (2 ^ 70) := by norm_num
private theorem exists_71 : 2 ∈ Nat.digits 3 (2 ^ 71) := by norm_num
private theorem exists_72 : 2 ∈ Nat.digits 3 (2 ^ 72) := by norm_num
private theorem exists_73 : 2 ∈ Nat.digits 3 (2 ^ 73) := by norm_num
private theorem exists_74 : 2 ∈ Nat.digits 3 (2 ^ 74) := by norm_num
private theorem exists_75 : 2 ∈ Nat.digits 3 (2 ^ 75) := by norm_num
private theorem exists_76 : 2 ∈ Nat.digits 3 (2 ^ 76) := by norm_num
private theorem exists_77 : 2 ∈ Nat.digits 3 (2 ^ 77) := by norm_num
private theorem exists_78 : 2 ∈ Nat.digits 3 (2 ^ 78) := by norm_num
private theorem exists_79 : 2 ∈ Nat.digits 3 (2 ^ 79) := by norm_num
private theorem exists_80 : 2 ∈ Nat.digits 3 (2 ^ 80) := by norm_num
private theorem exists_81 : 2 ∈ Nat.digits 3 (2 ^ 81) := by norm_num
private theorem exists_82 : 2 ∈ Nat.digits 3 (2 ^ 82) := by norm_num
private theorem exists_83 : 2 ∈ Nat.digits 3 (2 ^ 83) := by norm_num
private theorem exists_84 : 2 ∈ Nat.digits 3 (2 ^ 84) := by norm_num
private theorem exists_85 : 2 ∈ Nat.digits 3 (2 ^ 85) := by norm_num
private theorem exists_86 : 2 ∈ Nat.digits 3 (2 ^ 86) := by norm_num
private theorem exists_87 : 2 ∈ Nat.digits 3 (2 ^ 87) := by norm_num
private theorem exists_88 : 2 ∈ Nat.digits 3 (2 ^ 88) := by norm_num
private theorem exists_89 : 2 ∈ Nat.digits 3 (2 ^ 89) := by norm_num
private theorem exists_90 : 2 ∈ Nat.digits 3 (2 ^ 90) := by norm_num
private theorem exists_91 : 2 ∈ Nat.digits 3 (2 ^ 91) := by norm_num
private theorem exists_92 : 2 ∈ Nat.digits 3 (2 ^ 92) := by norm_num
private theorem exists_93 : 2 ∈ Nat.digits 3 (2 ^ 93) := by norm_num
private theorem exists_94 : 2 ∈ Nat.digits 3 (2 ^ 94) := by norm_num
private theorem exists_95 : 2 ∈ Nat.digits 3 (2 ^ 95) := by norm_num
private theorem exists_96 : 2 ∈ Nat.digits 3 (2 ^ 96) := by norm_num
private theorem exists_97 : 2 ∈ Nat.digits 3 (2 ^ 97) := by norm_num
private theorem exists_98 : 2 ∈ Nat.digits 3 (2 ^ 98) := by norm_num
private theorem exists_99 : 2 ∈ Nat.digits 3 (2 ^ 99) := by norm_num
private theorem exists_100 : 2 ∈ Nat.digits 3 (2 ^ 100) := by norm_num
private theorem exists_101 : 2 ∈ Nat.digits 3 (2 ^ 101) := by norm_num
private theorem exists_102 : 2 ∈ Nat.digits 3 (2 ^ 102) := by norm_num
private theorem exists_103 : 2 ∈ Nat.digits 3 (2 ^ 103) := by norm_num
private theorem exists_104 : 2 ∈ Nat.digits 3 (2 ^ 104) := by norm_num
private theorem exists_105 : 2 ∈ Nat.digits 3 (2 ^ 105) := by norm_num
private theorem exists_106 : 2 ∈ Nat.digits 3 (2 ^ 106) := by norm_num
private theorem exists_107 : 2 ∈ Nat.digits 3 (2 ^ 107) := by norm_num
private theorem exists_108 : 2 ∈ Nat.digits 3 (2 ^ 108) := by norm_num
private theorem exists_109 : 2 ∈ Nat.digits 3 (2 ^ 109) := by norm_num
private theorem exists_110 : 2 ∈ Nat.digits 3 (2 ^ 110) := by norm_num
private theorem exists_111 : 2 ∈ Nat.digits 3 (2 ^ 111) := by norm_num
private theorem exists_112 : 2 ∈ Nat.digits 3 (2 ^ 112) := by norm_num
private theorem exists_113 : 2 ∈ Nat.digits 3 (2 ^ 113) := by norm_num
private theorem exists_114 : 2 ∈ Nat.digits 3 (2 ^ 114) := by norm_num
private theorem exists_115 : 2 ∈ Nat.digits 3 (2 ^ 115) := by norm_num
private theorem exists_116 : 2 ∈ Nat.digits 3 (2 ^ 116) := by norm_num
private theorem exists_117 : 2 ∈ Nat.digits 3 (2 ^ 117) := by norm_num
private theorem exists_118 : 2 ∈ Nat.digits 3 (2 ^ 118) := by norm_num
private theorem exists_119 : 2 ∈ Nat.digits 3 (2 ^ 119) := by norm_num
private theorem exists_120 : 2 ∈ Nat.digits 3 (2 ^ 120) := by norm_num
private theorem exists_121 : 2 ∈ Nat.digits 3 (2 ^ 121) := by norm_num
private theorem exists_122 : 2 ∈ Nat.digits 3 (2 ^ 122) := by norm_num
private theorem exists_123 : 2 ∈ Nat.digits 3 (2 ^ 123) := by norm_num
private theorem exists_124 : 2 ∈ Nat.digits 3 (2 ^ 124) := by norm_num
private theorem exists_125 : 2 ∈ Nat.digits 3 (2 ^ 125) := by norm_num
private theorem exists_126 : 2 ∈ Nat.digits 3 (2 ^ 126) := by norm_num
private theorem exists_127 : 2 ∈ Nat.digits 3 (2 ^ 127) := by norm_num
private theorem exists_128 : 2 ∈ Nat.digits 3 (2 ^ 128) := by norm_num
private theorem exists_129 : 2 ∈ Nat.digits 3 (2 ^ 129) := by norm_num
private theorem exists_130 : 2 ∈ Nat.digits 3 (2 ^ 130) := by norm_num
private theorem exists_131 : 2 ∈ Nat.digits 3 (2 ^ 131) := by norm_num
private theorem exists_132 : 2 ∈ Nat.digits 3 (2 ^ 132) := by norm_num
private theorem exists_133 : 2 ∈ Nat.digits 3 (2 ^ 133) := by norm_num
private theorem exists_134 : 2 ∈ Nat.digits 3 (2 ^ 134) := by norm_num
private theorem exists_135 : 2 ∈ Nat.digits 3 (2 ^ 135) := by norm_num
private theorem exists_136 : 2 ∈ Nat.digits 3 (2 ^ 136) := by norm_num
private theorem exists_137 : 2 ∈ Nat.digits 3 (2 ^ 137) := by norm_num
private theorem exists_138 : 2 ∈ Nat.digits 3 (2 ^ 138) := by norm_num
private theorem exists_139 : 2 ∈ Nat.digits 3 (2 ^ 139) := by norm_num
private theorem exists_140 : 2 ∈ Nat.digits 3 (2 ^ 140) := by norm_num
private theorem exists_141 : 2 ∈ Nat.digits 3 (2 ^ 141) := by norm_num
private theorem exists_142 : 2 ∈ Nat.digits 3 (2 ^ 142) := by norm_num
private theorem exists_143 : 2 ∈ Nat.digits 3 (2 ^ 143) := by norm_num
private theorem exists_144 : 2 ∈ Nat.digits 3 (2 ^ 144) := by norm_num
private theorem exists_145 : 2 ∈ Nat.digits 3 (2 ^ 145) := by norm_num
private theorem exists_146 : 2 ∈ Nat.digits 3 (2 ^ 146) := by norm_num
private theorem exists_147 : 2 ∈ Nat.digits 3 (2 ^ 147) := by norm_num
private theorem exists_148 : 2 ∈ Nat.digits 3 (2 ^ 148) := by norm_num
private theorem exists_block_49_68 (n : ℕ) (hlo : 49 ≤ n) (hhi : n ≤ 68) :
    2 ∈ Nat.digits 3 (2 ^ n) := by
  interval_cases n
  · exact exists_49
  · exact exists_50
  · exact exists_51
  · exact exists_52
  · exact exists_53
  · exact exists_54
  · exact exists_55
  · exact exists_56
  · exact exists_57
  · exact exists_58
  · exact exists_59
  · exact exists_60
  · exact exists_61
  · exact exists_62
  · exact exists_63
  · exact exists_64
  · exact exists_65
  · exact exists_66
  · exact exists_67
  · exact exists_68
private theorem exists_block_69_88 (n : ℕ) (hlo : 69 ≤ n) (hhi : n ≤ 88) :
    2 ∈ Nat.digits 3 (2 ^ n) := by
  interval_cases n
  · exact exists_69
  · exact exists_70
  · exact exists_71
  · exact exists_72
  · exact exists_73
  · exact exists_74
  · exact exists_75
  · exact exists_76
  · exact exists_77
  · exact exists_78
  · exact exists_79
  · exact exists_80
  · exact exists_81
  · exact exists_82
  · exact exists_83
  · exact exists_84
  · exact exists_85
  · exact exists_86
  · exact exists_87
  · exact exists_88
private theorem exists_block_89_108 (n : ℕ) (hlo : 89 ≤ n) (hhi : n ≤ 108) :
    2 ∈ Nat.digits 3 (2 ^ n) := by
  interval_cases n
  · exact exists_89
  · exact exists_90
  · exact exists_91
  · exact exists_92
  · exact exists_93
  · exact exists_94
  · exact exists_95
  · exact exists_96
  · exact exists_97
  · exact exists_98
  · exact exists_99
  · exact exists_100
  · exact exists_101
  · exact exists_102
  · exact exists_103
  · exact exists_104
  · exact exists_105
  · exact exists_106
  · exact exists_107
  · exact exists_108
private theorem exists_block_109_128 (n : ℕ) (hlo : 109 ≤ n) (hhi : n ≤ 128) :
    2 ∈ Nat.digits 3 (2 ^ n) := by
  interval_cases n
  · exact exists_109
  · exact exists_110
  · exact exists_111
  · exact exists_112
  · exact exists_113
  · exact exists_114
  · exact exists_115
  · exact exists_116
  · exact exists_117
  · exact exists_118
  · exact exists_119
  · exact exists_120
  · exact exists_121
  · exact exists_122
  · exact exists_123
  · exact exists_124
  · exact exists_125
  · exact exists_126
  · exact exists_127
  · exact exists_128
private theorem exists_block_129_148 (n : ℕ) (hlo : 129 ≤ n) (hhi : n ≤ 148) :
    2 ∈ Nat.digits 3 (2 ^ n) := by
  interval_cases n
  · exact exists_129
  · exact exists_130
  · exact exists_131
  · exact exists_132
  · exact exists_133
  · exact exists_134
  · exact exists_135
  · exact exists_136
  · exact exists_137
  · exact exists_138
  · exact exists_139
  · exact exists_140
  · exact exists_141
  · exact exists_142
  · exact exists_143
  · exact exists_144
  · exact exists_145
  · exact exists_146
  · exact exists_147
  · exact exists_148

private theorem exists_of_range (n : ℕ) (hn : 48 < n) (hN : n ≤ 148) :
    2 ∈ Nat.digits 3 (2 ^ n) := by
  rcases Nat.lt_or_ge n 69 with h69 | h69
  · exact exists_block_49_68 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h69)
  rcases Nat.lt_or_ge n 89 with h89 | h89
  · exact exists_block_69_88 n h69 (Nat.lt_succ_iff.mp h89)
  rcases Nat.lt_or_ge n 109 with h109 | h109
  · exact exists_block_89_108 n h89 (Nat.lt_succ_iff.mp h109)
  rcases Nat.lt_or_ge n 129 with h129 | h129
  · exact exists_block_109_128 n h109 (Nat.lt_succ_iff.mp h129)
  exact exists_block_129_148 n h129 hN

def H1 : Prop :=
  ∀ n : ℕ, 48 < n → n ≤ 148 → 2 ∈ Nat.digits 3 (2 ^ n)

def H2 : Prop :=
  ∀ n : ℕ, 148 < n → 2 ∈ Nat.digits 3 (2 ^ n)

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a060035_R1.H2 := by
  intro h1 h2 n hn _
  rcases Nat.lt_or_ge 148 n with h | h
  · exact h2 n h
  · exact h1 n hn h

end OMA.R_oeis_a060035_R1_H2_R1
