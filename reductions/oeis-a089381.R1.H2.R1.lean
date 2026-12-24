import OMAReductions.R_oeis_a089381_R1
import Mathlib

/-
  Every k with 30 < k ≤ 180 reaches a cycle of the map P. The leftover is every k > 180.
-/

namespace OMA.R_oeis_a089381_R1_H2_R1

open OMA.S_oeis_a089381

private theorem p_1 : P 1 = 2 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_2 : P 2 = 1 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_3 : P 3 = 6 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_4 : P 4 = 2 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_5 : P 5 = 10 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_6 : P 6 = 3 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_7 : P 7 = 14 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_8 : P 8 = 4 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_9 : P 9 = 18 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_10 : P 10 = 5 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_11 : P 11 = 22 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_12 : P 12 = 6 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_13 : P 13 = 44 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_14 : P 14 = 7 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_15 : P 15 = 66 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_16 : P 16 = 8 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_17 : P 17 = 88 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_18 : P 18 = 9 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_19 : P 19 = 110 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_20 : P 20 = 10 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_21 : P 21 = 33 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_22 : P 22 = 11 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_23 : P 23 = 55 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_24 : P 24 = 12 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_25 : P 25 = 77 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_26 : P 26 = 13 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_27 : P 27 = 99 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_28 : P 28 = 14 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_29 : P 29 = 121 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_30 : P 30 = 15 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_31 : P 31 = 44 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_32 : P 32 = 16 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_33 : P 33 = 66 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_34 : P 34 = 17 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_35 : P 35 = 88 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_36 : P 36 = 18 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_37 : P 37 = 110 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_38 : P 38 = 19 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_39 : P 39 = 132 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_40 : P 40 = 20 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_41 : P 41 = 55 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_42 : P 42 = 21 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_43 : P 43 = 77 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_44 : P 44 = 22 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_45 : P 45 = 99 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_46 : P 46 = 23 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_47 : P 47 = 121 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_48 : P 48 = 24 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_49 : P 49 = 143 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_50 : P 50 = 25 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_51 : P 51 = 66 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_52 : P 52 = 26 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_53 : P 53 = 88 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_54 : P 54 = 27 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_55 : P 55 = 110 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_56 : P 56 = 28 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_57 : P 57 = 132 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_58 : P 58 = 29 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_59 : P 59 = 154 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_60 : P 60 = 30 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_61 : P 61 = 77 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_62 : P 62 = 31 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_63 : P 63 = 99 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_64 : P 64 = 32 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_65 : P 65 = 121 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_66 : P 66 = 33 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_67 : P 67 = 143 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_68 : P 68 = 34 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_69 : P 69 = 165 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_70 : P 70 = 35 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_71 : P 71 = 88 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_72 : P 72 = 36 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_73 : P 73 = 110 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_74 : P 74 = 37 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_75 : P 75 = 132 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_76 : P 76 = 38 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_77 : P 77 = 154 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_78 : P 78 = 39 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_79 : P 79 = 176 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_80 : P 80 = 40 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_81 : P 81 = 99 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_82 : P 82 = 41 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_83 : P 83 = 121 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_84 : P 84 = 42 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_85 : P 85 = 143 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_86 : P 86 = 43 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_87 : P 87 = 165 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_88 : P 88 = 44 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_89 : P 89 = 187 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_90 : P 90 = 45 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_91 : P 91 = 110 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_92 : P 92 = 46 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_93 : P 93 = 132 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_94 : P 94 = 47 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_95 : P 95 = 154 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_96 : P 96 = 48 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_97 : P 97 = 176 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_98 : P 98 = 49 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_99 : P 99 = 198 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_100 : P 100 = 50 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_101 : P 101 = 202 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_102 : P 102 = 51 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_103 : P 103 = 404 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_104 : P 104 = 52 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_105 : P 105 = 606 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_106 : P 106 = 53 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_107 : P 107 = 808 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_108 : P 108 = 54 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_109 : P 109 = 1010 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_110 : P 110 = 55 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_111 : P 111 = 222 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_112 : P 112 = 56 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_113 : P 113 = 424 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_114 : P 114 = 57 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_115 : P 115 = 626 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_116 : P 116 = 58 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_117 : P 117 = 828 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_118 : P 118 = 59 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_119 : P 119 = 1030 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_120 : P 120 = 60 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_121 : P 121 = 242 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_122 : P 122 = 61 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_123 : P 123 = 444 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_124 : P 124 = 62 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_125 : P 125 = 646 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_126 : P 126 = 63 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_127 : P 127 = 848 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_128 : P 128 = 64 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_129 : P 129 = 1050 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_130 : P 130 = 65 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_131 : P 131 = 262 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_132 : P 132 = 66 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_133 : P 133 = 464 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_134 : P 134 = 67 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_135 : P 135 = 666 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_136 : P 136 = 68 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_137 : P 137 = 868 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_138 : P 138 = 69 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_139 : P 139 = 1070 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_140 : P 140 = 70 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_141 : P 141 = 282 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_142 : P 142 = 71 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_143 : P 143 = 484 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_144 : P 144 = 72 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_145 : P 145 = 686 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_146 : P 146 = 73 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_147 : P 147 = 888 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_148 : P 148 = 74 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_149 : P 149 = 1090 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_150 : P 150 = 75 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_151 : P 151 = 302 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_152 : P 152 = 76 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_153 : P 153 = 504 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_154 : P 154 = 77 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_155 : P 155 = 706 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_156 : P 156 = 78 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_157 : P 157 = 908 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_158 : P 158 = 79 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_159 : P 159 = 1110 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_160 : P 160 = 80 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_161 : P 161 = 322 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_162 : P 162 = 81 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_163 : P 163 = 524 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_164 : P 164 = 82 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_165 : P 165 = 726 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_166 : P 166 = 83 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_167 : P 167 = 928 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_168 : P 168 = 84 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_169 : P 169 = 1130 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_170 : P 170 = 85 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_171 : P 171 = 342 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_172 : P 172 = 86 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_173 : P 173 = 544 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_174 : P 174 = 87 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_175 : P 175 = 746 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_176 : P 176 = 88 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_177 : P 177 = 948 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_178 : P 178 = 89 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_179 : P 179 = 1150 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_180 : P 180 = 90 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_187 : P 187 = 968 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_198 : P 198 = 99 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_202 : P 202 = 101 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_207 : P 207 = 909 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_212 : P 212 = 106 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_217 : P 217 = 929 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_222 : P 222 = 111 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_227 : P 227 = 949 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_232 : P 232 = 116 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_237 : P 237 = 969 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_242 : P 242 = 121 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_252 : P 252 = 126 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_262 : P 262 = 131 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_272 : P 272 = 136 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_282 : P 282 = 141 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_302 : P 302 = 151 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_303 : P 303 = 606 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_313 : P 313 = 626 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_322 : P 322 = 161 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_323 : P 323 = 646 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_333 : P 333 = 666 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_342 : P 342 = 171 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_343 : P 343 = 686 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_353 : P 353 = 706 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_363 : P 363 = 726 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_373 : P 373 = 746 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_404 : P 404 = 202 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_414 : P 414 = 207 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_424 : P 424 = 212 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_434 : P 434 = 217 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_444 : P 444 = 222 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_454 : P 454 = 227 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_464 : P 464 = 232 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_474 : P 474 = 237 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_484 : P 484 = 242 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_504 : P 504 = 252 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_505 : P 505 = 1010 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_515 : P 515 = 1030 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_524 : P 524 = 262 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_525 : P 525 = 1050 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_535 : P 535 = 1070 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_544 : P 544 = 272 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_545 : P 545 = 1090 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_555 : P 555 = 1110 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_565 : P 565 = 1130 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_575 : P 575 = 1150 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_606 : P 606 = 303 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_626 : P 626 = 313 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_646 : P 646 = 323 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_666 : P 666 = 333 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_686 : P 686 = 343 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_706 : P 706 = 353 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_726 : P 726 = 363 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_746 : P 746 = 373 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_808 : P 808 = 404 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_828 : P 828 = 414 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_848 : P 848 = 424 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_868 : P 868 = 434 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_888 : P 888 = 444 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_908 : P 908 = 454 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_909 : P 909 = 1818 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_928 : P 928 = 464 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_929 : P 929 = 1858 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_948 : P 948 = 474 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_949 : P 949 = 1898 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_968 : P 968 = 484 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_969 : P 969 = 1938 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_1010 : P 1010 = 505 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_1030 : P 1030 = 515 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_1050 : P 1050 = 525 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_1070 : P 1070 = 535 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_1090 : P 1090 = 545 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_1110 : P 1110 = 555 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_1130 : P 1130 = 565 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_1150 : P 1150 = 575 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_1818 : P 1818 = 909 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_1858 : P 1858 = 929 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_1898 : P 1898 = 949 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]
private theorem p_1938 : P 1938 = 969 := by
  norm_num [P, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]

private theorem exists_31 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 31 = P^[i] 31 :=
  ⟨2, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_11, p_22, p_31, p_44]⟩
private theorem exists_32 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 32 = P^[i] 32 :=
  ⟨4, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_1, p_2, p_4, p_8, p_16, p_32]⟩
private theorem exists_33 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 33 = P^[i] 33 :=
  ⟨0, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_33, p_66]⟩
private theorem exists_34 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 34 = P^[i] 34 :=
  ⟨4, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_11, p_17, p_22, p_34, p_44, p_88]⟩
private theorem exists_35 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 35 = P^[i] 35 :=
  ⟨3, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_11, p_22, p_35, p_44, p_88]⟩
private theorem exists_36 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 36 = P^[i] 36 :=
  ⟨1, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_9, p_18, p_36]⟩
private theorem exists_37 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 37 = P^[i] 37 :=
  ⟨1, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_37, p_55, p_110]⟩
private theorem exists_38 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 38 = P^[i] 38 :=
  ⟨2, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_19, p_38, p_55, p_110]⟩
private theorem exists_39 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 39 = P^[i] 39 :=
  ⟨2, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_33, p_39, p_66, p_132]⟩
private theorem exists_40 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 40 = P^[i] 40 :=
  ⟨2, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_5, p_10, p_20, p_40]⟩
private theorem exists_41 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 41 = P^[i] 41 :=
  ⟨1, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_41, p_55, p_110]⟩
private theorem exists_42 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 42 = P^[i] 42 :=
  ⟨2, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_21, p_33, p_42, p_66]⟩
private theorem exists_43 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 43 = P^[i] 43 :=
  ⟨1, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_43, p_77, p_154]⟩
private theorem exists_44 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 44 = P^[i] 44 :=
  ⟨1, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_11, p_22, p_44]⟩
private theorem exists_45 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 45 = P^[i] 45 :=
  ⟨1, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_45, p_99, p_198]⟩
private theorem exists_46 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 46 = P^[i] 46 :=
  ⟨2, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_23, p_46, p_55, p_110]⟩
private theorem exists_47 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 47 = P^[i] 47 :=
  ⟨1, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_47, p_121, p_242]⟩
private theorem exists_48 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 48 = P^[i] 48 :=
  ⟨3, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_3, p_6, p_12, p_24, p_48]⟩
private theorem exists_49 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 49 = P^[i] 49 :=
  ⟨3, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_49, p_121, p_143, p_242, p_484]⟩
private theorem exists_50 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 50 = P^[i] 50 :=
  ⟨2, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_25, p_50, p_77, p_154]⟩
private theorem exists_51 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 51 = P^[i] 51 :=
  ⟨1, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_33, p_51, p_66]⟩
private theorem exists_52 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 52 = P^[i] 52 :=
  ⟨4, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_11, p_13, p_22, p_26, p_44, p_52]⟩
private theorem exists_53 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 53 = P^[i] 53 :=
  ⟨3, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_11, p_22, p_44, p_53, p_88]⟩
private theorem exists_54 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 54 = P^[i] 54 :=
  ⟨2, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_27, p_54, p_99, p_198]⟩
private theorem exists_55 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 55 = P^[i] 55 :=
  ⟨0, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_55, p_110]⟩
private theorem exists_56 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 56 = P^[i] 56 :=
  ⟨2, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_7, p_14, p_28, p_56]⟩
private theorem exists_57 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 57 = P^[i] 57 :=
  ⟨2, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_33, p_57, p_66, p_132]⟩
private theorem exists_58 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 58 = P^[i] 58 :=
  ⟨2, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_29, p_58, p_121, p_242]⟩
private theorem exists_59 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 59 = P^[i] 59 :=
  ⟨1, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_59, p_77, p_154]⟩
private theorem exists_60 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 60 = P^[i] 60 :=
  ⟨3, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_15, p_30, p_33, p_60, p_66]⟩
private theorem exists_61 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 61 = P^[i] 61 :=
  ⟨1, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_61, p_77, p_154]⟩
private theorem exists_62 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 62 = P^[i] 62 :=
  ⟨3, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_11, p_22, p_31, p_44, p_62]⟩
private theorem exists_63 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 63 = P^[i] 63 :=
  ⟨1, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_63, p_99, p_198]⟩
private theorem exists_64 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 64 = P^[i] 64 :=
  ⟨5, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_1, p_2, p_4, p_8, p_16, p_32, p_64]⟩
private theorem exists_65 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 65 = P^[i] 65 :=
  ⟨1, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_65, p_121, p_242]⟩
private theorem exists_66 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 66 = P^[i] 66 :=
  ⟨0, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_33, p_66]⟩
private theorem exists_67 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 67 = P^[i] 67 :=
  ⟨3, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_67, p_121, p_143, p_242, p_484]⟩
private theorem exists_68 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 68 = P^[i] 68 :=
  ⟨5, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_11, p_17, p_22, p_34, p_44, p_68, p_88]⟩
private theorem exists_69 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 69 = P^[i] 69 :=
  ⟨2, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_69, p_165, p_363, p_726]⟩
private theorem exists_70 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 70 = P^[i] 70 :=
  ⟨4, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_11, p_22, p_35, p_44, p_70, p_88]⟩
private theorem exists_71 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 71 = P^[i] 71 :=
  ⟨3, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_11, p_22, p_44, p_71, p_88]⟩
private theorem exists_72 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 72 = P^[i] 72 :=
  ⟨2, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_9, p_18, p_36, p_72]⟩
private theorem exists_73 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 73 = P^[i] 73 :=
  ⟨1, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_55, p_73, p_110]⟩
private theorem exists_74 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 74 = P^[i] 74 :=
  ⟨2, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_37, p_55, p_74, p_110]⟩
private theorem exists_75 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 75 = P^[i] 75 :=
  ⟨2, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_33, p_66, p_75, p_132]⟩
private theorem exists_76 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 76 = P^[i] 76 :=
  ⟨3, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_19, p_38, p_55, p_76, p_110]⟩
private theorem exists_77 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 77 = P^[i] 77 :=
  ⟨0, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_77, p_154]⟩
private theorem exists_78 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 78 = P^[i] 78 :=
  ⟨3, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_33, p_39, p_66, p_78, p_132]⟩
private theorem exists_79 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 79 = P^[i] 79 :=
  ⟨4, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_11, p_22, p_44, p_79, p_88, p_176]⟩
private theorem exists_80 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 80 = P^[i] 80 :=
  ⟨3, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_5, p_10, p_20, p_40, p_80]⟩
private theorem exists_81 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 81 = P^[i] 81 :=
  ⟨1, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_81, p_99, p_198]⟩
private theorem exists_82 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 82 = P^[i] 82 :=
  ⟨2, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_41, p_55, p_82, p_110]⟩
private theorem exists_83 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 83 = P^[i] 83 :=
  ⟨1, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_83, p_121, p_242]⟩
private theorem exists_84 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 84 = P^[i] 84 :=
  ⟨3, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_21, p_33, p_42, p_66, p_84]⟩
private theorem exists_85 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 85 = P^[i] 85 :=
  ⟨3, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_85, p_121, p_143, p_242, p_484]⟩
private theorem exists_86 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 86 = P^[i] 86 :=
  ⟨2, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_43, p_77, p_86, p_154]⟩
private theorem exists_87 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 87 = P^[i] 87 :=
  ⟨2, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_87, p_165, p_363, p_726]⟩
private theorem exists_88 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 88 = P^[i] 88 :=
  ⟨2, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_11, p_22, p_44, p_88]⟩
private theorem exists_89 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 89 = P^[i] 89 :=
  ⟨4, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_89, p_121, p_187, p_242, p_484, p_968]⟩
private theorem exists_90 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 90 = P^[i] 90 :=
  ⟨2, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_45, p_90, p_99, p_198]⟩
private theorem exists_91 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 91 = P^[i] 91 :=
  ⟨1, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_55, p_91, p_110]⟩
private theorem exists_92 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 92 = P^[i] 92 :=
  ⟨3, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_23, p_46, p_55, p_92, p_110]⟩
private theorem exists_93 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 93 = P^[i] 93 :=
  ⟨2, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_33, p_66, p_93, p_132]⟩
private theorem exists_94 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 94 = P^[i] 94 :=
  ⟨2, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_47, p_94, p_121, p_242]⟩
private theorem exists_95 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 95 = P^[i] 95 :=
  ⟨1, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_77, p_95, p_154]⟩
private theorem exists_96 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 96 = P^[i] 96 :=
  ⟨4, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_3, p_6, p_12, p_24, p_48, p_96]⟩
private theorem exists_97 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 97 = P^[i] 97 :=
  ⟨4, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_11, p_22, p_44, p_88, p_97, p_176]⟩
private theorem exists_98 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 98 = P^[i] 98 :=
  ⟨4, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_49, p_98, p_121, p_143, p_242, p_484]⟩
private theorem exists_99 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 99 = P^[i] 99 :=
  ⟨0, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_99, p_198]⟩
private theorem exists_100 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 100 = P^[i] 100 :=
  ⟨3, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_25, p_50, p_77, p_100, p_154]⟩
private theorem exists_101 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 101 = P^[i] 101 :=
  ⟨0, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_101, p_202]⟩
private theorem exists_102 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 102 = P^[i] 102 :=
  ⟨2, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_33, p_51, p_66, p_102]⟩
private theorem exists_103 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 103 = P^[i] 103 :=
  ⟨2, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_101, p_103, p_202, p_404]⟩
private theorem exists_104 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 104 = P^[i] 104 :=
  ⟨5, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_11, p_13, p_22, p_26, p_44, p_52, p_104]⟩
private theorem exists_105 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 105 = P^[i] 105 :=
  ⟨1, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_105, p_303, p_606]⟩
private theorem exists_106 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 106 = P^[i] 106 :=
  ⟨4, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_11, p_22, p_44, p_53, p_88, p_106]⟩
private theorem exists_107 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 107 = P^[i] 107 :=
  ⟨3, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_101, p_107, p_202, p_404, p_808]⟩
private theorem exists_108 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 108 = P^[i] 108 :=
  ⟨3, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_27, p_54, p_99, p_108, p_198]⟩
private theorem exists_109 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 109 = P^[i] 109 :=
  ⟨1, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_109, p_505, p_1010]⟩
private theorem exists_110 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 110 = P^[i] 110 :=
  ⟨0, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_55, p_110]⟩
private theorem exists_111 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 111 = P^[i] 111 :=
  ⟨0, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_111, p_222]⟩
private theorem exists_112 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 112 = P^[i] 112 :=
  ⟨3, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_7, p_14, p_28, p_56, p_112]⟩
private theorem exists_113 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 113 = P^[i] 113 :=
  ⟨7, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_11, p_22, p_44, p_53, p_88, p_106, p_113, p_212, p_424]⟩
private theorem exists_114 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 114 = P^[i] 114 :=
  ⟨3, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_33, p_57, p_66, p_114, p_132]⟩
private theorem exists_115 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 115 = P^[i] 115 :=
  ⟨1, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_115, p_313, p_626]⟩
private theorem exists_116 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 116 = P^[i] 116 :=
  ⟨3, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_29, p_58, p_116, p_121, p_242]⟩
private theorem exists_117 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 117 = P^[i] 117 :=
  ⟨4, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_117, p_207, p_414, p_828, p_909, p_1818]⟩
private theorem exists_118 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 118 = P^[i] 118 :=
  ⟨2, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_59, p_77, p_118, p_154]⟩
private theorem exists_119 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 119 = P^[i] 119 :=
  ⟨1, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_119, p_515, p_1030]⟩
private theorem exists_120 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 120 = P^[i] 120 :=
  ⟨4, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_15, p_30, p_33, p_60, p_66, p_120]⟩
private theorem exists_121 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 121 = P^[i] 121 :=
  ⟨0, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_121, p_242]⟩
private theorem exists_122 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 122 = P^[i] 122 :=
  ⟨2, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_61, p_77, p_122, p_154]⟩
private theorem exists_123 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 123 = P^[i] 123 :=
  ⟨2, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_111, p_123, p_222, p_444]⟩
private theorem exists_124 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 124 = P^[i] 124 :=
  ⟨4, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_11, p_22, p_31, p_44, p_62, p_124]⟩
private theorem exists_125 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 125 = P^[i] 125 :=
  ⟨1, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_125, p_323, p_646]⟩
private theorem exists_126 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 126 = P^[i] 126 :=
  ⟨2, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_63, p_99, p_126, p_198]⟩
private theorem exists_127 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 127 = P^[i] 127 :=
  ⟨8, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_11, p_22, p_44, p_53, p_88, p_106, p_127, p_212, p_424, p_848]⟩
private theorem exists_128 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 128 = P^[i] 128 :=
  ⟨6, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_1, p_2, p_4, p_8, p_16, p_32, p_64, p_128]⟩
private theorem exists_129 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 129 = P^[i] 129 :=
  ⟨1, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_129, p_525, p_1050]⟩
private theorem exists_130 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 130 = P^[i] 130 :=
  ⟨2, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_65, p_121, p_130, p_242]⟩
private theorem exists_131 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 131 = P^[i] 131 :=
  ⟨0, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_131, p_262]⟩
private theorem exists_132 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 132 = P^[i] 132 :=
  ⟨1, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_33, p_66, p_132]⟩
private theorem exists_133 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 133 = P^[i] 133 :=
  ⟨6, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_29, p_58, p_116, p_121, p_133, p_232, p_242, p_464]⟩
private theorem exists_134 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 134 = P^[i] 134 :=
  ⟨4, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_67, p_121, p_134, p_143, p_242, p_484]⟩
private theorem exists_135 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 135 = P^[i] 135 :=
  ⟨1, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_135, p_333, p_666]⟩
private theorem exists_136 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 136 = P^[i] 136 :=
  ⟨6, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_11, p_17, p_22, p_34, p_44, p_68, p_88, p_136]⟩
private theorem exists_137 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 137 = P^[i] 137 :=
  ⟨4, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_137, p_217, p_434, p_868, p_929, p_1858]⟩
private theorem exists_138 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 138 = P^[i] 138 :=
  ⟨3, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_69, p_138, p_165, p_363, p_726]⟩
private theorem exists_139 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 139 = P^[i] 139 :=
  ⟨1, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_139, p_535, p_1070]⟩
private theorem exists_140 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 140 = P^[i] 140 :=
  ⟨5, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_11, p_22, p_35, p_44, p_70, p_88, p_140]⟩
private theorem exists_141 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 141 = P^[i] 141 :=
  ⟨0, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_141, p_282]⟩
private theorem exists_142 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 142 = P^[i] 142 :=
  ⟨4, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_11, p_22, p_44, p_71, p_88, p_142]⟩
private theorem exists_143 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 143 = P^[i] 143 :=
  ⟨2, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_121, p_143, p_242, p_484]⟩
private theorem exists_144 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 144 = P^[i] 144 :=
  ⟨3, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_9, p_18, p_36, p_72, p_144]⟩
private theorem exists_145 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 145 = P^[i] 145 :=
  ⟨1, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_145, p_343, p_686]⟩
private theorem exists_146 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 146 = P^[i] 146 :=
  ⟨2, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_55, p_73, p_110, p_146]⟩
private theorem exists_147 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 147 = P^[i] 147 :=
  ⟨3, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_111, p_147, p_222, p_444, p_888]⟩
private theorem exists_148 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 148 = P^[i] 148 :=
  ⟨3, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_37, p_55, p_74, p_110, p_148]⟩
private theorem exists_149 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 149 = P^[i] 149 :=
  ⟨1, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_149, p_545, p_1090]⟩
private theorem exists_150 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 150 = P^[i] 150 :=
  ⟨3, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_33, p_66, p_75, p_132, p_150]⟩
private theorem exists_151 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 151 = P^[i] 151 :=
  ⟨0, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_151, p_302]⟩
private theorem exists_152 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 152 = P^[i] 152 :=
  ⟨4, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_19, p_38, p_55, p_76, p_110, p_152]⟩
private theorem exists_153 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 153 = P^[i] 153 :=
  ⟨5, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_63, p_99, p_126, p_153, p_198, p_252, p_504]⟩
private theorem exists_154 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 154 = P^[i] 154 :=
  ⟨0, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_77, p_154]⟩
private theorem exists_155 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 155 = P^[i] 155 :=
  ⟨1, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_155, p_353, p_706]⟩
private theorem exists_156 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 156 = P^[i] 156 :=
  ⟨4, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_33, p_39, p_66, p_78, p_132, p_156]⟩
private theorem exists_157 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 157 = P^[i] 157 :=
  ⟨4, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_157, p_227, p_454, p_908, p_949, p_1898]⟩
private theorem exists_158 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 158 = P^[i] 158 :=
  ⟨5, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_11, p_22, p_44, p_79, p_88, p_158, p_176]⟩
private theorem exists_159 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 159 = P^[i] 159 :=
  ⟨1, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_159, p_555, p_1110]⟩
private theorem exists_160 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 160 = P^[i] 160 :=
  ⟨4, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_5, p_10, p_20, p_40, p_80, p_160]⟩
private theorem exists_161 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 161 = P^[i] 161 :=
  ⟨0, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_161, p_322]⟩
private theorem exists_162 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 162 = P^[i] 162 :=
  ⟨2, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_81, p_99, p_162, p_198]⟩
private theorem exists_163 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 163 = P^[i] 163 :=
  ⟨2, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_131, p_163, p_262, p_524]⟩
private theorem exists_164 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 164 = P^[i] 164 :=
  ⟨3, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_41, p_55, p_82, p_110, p_164]⟩
private theorem exists_165 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 165 = P^[i] 165 :=
  ⟨1, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_165, p_363, p_726]⟩
private theorem exists_166 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 166 = P^[i] 166 :=
  ⟨2, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_83, p_121, p_166, p_242]⟩
private theorem exists_167 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 167 = P^[i] 167 :=
  ⟨7, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_29, p_58, p_116, p_121, p_167, p_232, p_242, p_464, p_928]⟩
private theorem exists_168 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 168 = P^[i] 168 :=
  ⟨4, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_21, p_33, p_42, p_66, p_84, p_168]⟩
private theorem exists_169 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 169 = P^[i] 169 :=
  ⟨1, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_169, p_565, p_1130]⟩
private theorem exists_170 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 170 = P^[i] 170 :=
  ⟨4, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_85, p_121, p_143, p_170, p_242, p_484]⟩
private theorem exists_171 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 171 = P^[i] 171 :=
  ⟨0, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_171, p_342]⟩
private theorem exists_172 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 172 = P^[i] 172 :=
  ⟨3, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_43, p_77, p_86, p_154, p_172]⟩
private theorem exists_173 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 173 = P^[i] 173 :=
  ⟨9, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_11, p_17, p_22, p_34, p_44, p_68, p_88, p_136, p_173, p_272, p_544]⟩
private theorem exists_174 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 174 = P^[i] 174 :=
  ⟨3, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_87, p_165, p_174, p_363, p_726]⟩
private theorem exists_175 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 175 = P^[i] 175 :=
  ⟨1, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_175, p_373, p_746]⟩
private theorem exists_176 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 176 = P^[i] 176 :=
  ⟨3, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_11, p_22, p_44, p_88, p_176]⟩
private theorem exists_177 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 177 = P^[i] 177 :=
  ⟨4, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_177, p_237, p_474, p_948, p_969, p_1938]⟩
private theorem exists_178 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 178 = P^[i] 178 :=
  ⟨5, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_89, p_121, p_178, p_187, p_242, p_484, p_968]⟩
private theorem exists_179 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 179 = P^[i] 179 :=
  ⟨1, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_179, p_575, p_1150]⟩
private theorem exists_180 : ∃ i p : ℕ, 0 < p ∧ P^[i + p] 180 = P^[i] 180 :=
  ⟨3, 2, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p_45, p_90, p_99, p_180, p_198]⟩
private theorem exists_block_31_50 (k : ℕ) (hlo : 31 ≤ k) (hhi : k ≤ 50) :
    ∃ i p : ℕ, 0 < p ∧ P^[i + p] k = P^[i] k := by
  interval_cases k
  · exact exists_31
  · exact exists_32
  · exact exists_33
  · exact exists_34
  · exact exists_35
  · exact exists_36
  · exact exists_37
  · exact exists_38
  · exact exists_39
  · exact exists_40
  · exact exists_41
  · exact exists_42
  · exact exists_43
  · exact exists_44
  · exact exists_45
  · exact exists_46
  · exact exists_47
  · exact exists_48
  · exact exists_49
  · exact exists_50
private theorem exists_block_51_70 (k : ℕ) (hlo : 51 ≤ k) (hhi : k ≤ 70) :
    ∃ i p : ℕ, 0 < p ∧ P^[i + p] k = P^[i] k := by
  interval_cases k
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
  · exact exists_69
  · exact exists_70
private theorem exists_block_71_90 (k : ℕ) (hlo : 71 ≤ k) (hhi : k ≤ 90) :
    ∃ i p : ℕ, 0 < p ∧ P^[i + p] k = P^[i] k := by
  interval_cases k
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
  · exact exists_89
  · exact exists_90
private theorem exists_block_91_110 (k : ℕ) (hlo : 91 ≤ k) (hhi : k ≤ 110) :
    ∃ i p : ℕ, 0 < p ∧ P^[i + p] k = P^[i] k := by
  interval_cases k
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
  · exact exists_109
  · exact exists_110
private theorem exists_block_111_130 (k : ℕ) (hlo : 111 ≤ k) (hhi : k ≤ 130) :
    ∃ i p : ℕ, 0 < p ∧ P^[i + p] k = P^[i] k := by
  interval_cases k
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
  · exact exists_129
  · exact exists_130
private theorem exists_block_131_150 (k : ℕ) (hlo : 131 ≤ k) (hhi : k ≤ 150) :
    ∃ i p : ℕ, 0 < p ∧ P^[i + p] k = P^[i] k := by
  interval_cases k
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
  · exact exists_149
  · exact exists_150
private theorem exists_block_151_170 (k : ℕ) (hlo : 151 ≤ k) (hhi : k ≤ 170) :
    ∃ i p : ℕ, 0 < p ∧ P^[i + p] k = P^[i] k := by
  interval_cases k
  · exact exists_151
  · exact exists_152
  · exact exists_153
  · exact exists_154
  · exact exists_155
  · exact exists_156
  · exact exists_157
  · exact exists_158
  · exact exists_159
  · exact exists_160
  · exact exists_161
  · exact exists_162
  · exact exists_163
  · exact exists_164
  · exact exists_165
  · exact exists_166
  · exact exists_167
  · exact exists_168
  · exact exists_169
  · exact exists_170
private theorem exists_block_171_180 (k : ℕ) (hlo : 171 ≤ k) (hhi : k ≤ 180) :
    ∃ i p : ℕ, 0 < p ∧ P^[i + p] k = P^[i] k := by
  interval_cases k
  · exact exists_171
  · exact exists_172
  · exact exists_173
  · exact exists_174
  · exact exists_175
  · exact exists_176
  · exact exists_177
  · exact exists_178
  · exact exists_179
  · exact exists_180

private theorem exists_of_range (k : ℕ) (hk : 30 < k) (hK : k ≤ 180) :
    ∃ i p : ℕ, 0 < p ∧ P^[i + p] k = P^[i] k := by
  rcases Nat.lt_or_ge k 51 with h51 | h51
  · exact exists_block_31_50 k (Nat.succ_le_of_lt hk) (Nat.lt_succ_iff.mp h51)
  rcases Nat.lt_or_ge k 71 with h71 | h71
  · exact exists_block_51_70 k h51 (Nat.lt_succ_iff.mp h71)
  rcases Nat.lt_or_ge k 91 with h91 | h91
  · exact exists_block_71_90 k h71 (Nat.lt_succ_iff.mp h91)
  rcases Nat.lt_or_ge k 111 with h111 | h111
  · exact exists_block_91_110 k h91 (Nat.lt_succ_iff.mp h111)
  rcases Nat.lt_or_ge k 131 with h131 | h131
  · exact exists_block_111_130 k h111 (Nat.lt_succ_iff.mp h131)
  rcases Nat.lt_or_ge k 151 with h151 | h151
  · exact exists_block_131_150 k h131 (Nat.lt_succ_iff.mp h151)
  rcases Nat.lt_or_ge k 171 with h171 | h171
  · exact exists_block_151_170 k h151 (Nat.lt_succ_iff.mp h171)
  exact exists_block_171_180 k h171 hK

def H1 : Prop := ∀ k : ℕ, 30 < k → k ≤ 180 → ∃ i p : ℕ, 0 < p ∧ P^[i + p] k = P^[i] k

def H2 : Prop := ∀ k : ℕ, 180 < k → ∃ i p : ℕ, 0 < p ∧ P^[i + p] k = P^[i] k

theorem H1_holds : H1 := fun k hk hK => exists_of_range k hk hK

theorem main : H1 → H2 → OMA.R_oeis_a089381_R1.H2 := by
  intro h1 h2 k hk
  rcases Nat.lt_or_ge 180 k with h | h
  · exact h2 k h
  · exact h1 k hk h

end OMA.R_oeis_a089381_R1_H2_R1
