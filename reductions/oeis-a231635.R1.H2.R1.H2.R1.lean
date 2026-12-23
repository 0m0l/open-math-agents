import OMAReductions.R_oeis_a231635_R1_H2_R1
import Mathlib

/-
  Every p with 101 ≤ p ≤ 250: if p is prime and p - 2 is not, some 2 ≤ k with 2k ≤ p has k(p - k) - 1 prime.
  The leftover is every p > 250.
-/

namespace OMA.R_oeis_a231635_R1_H2_R1_H2_R1

private theorem exists_101 (hp : Nat.Prime 101) (hq : ¬ Nat.Prime (101 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 101 ∧ Nat.Prime (k * (101 - k) - 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_102 (hp : Nat.Prime 102) (hq : ¬ Nat.Prime (102 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 102 ∧ Nat.Prime (k * (102 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_103 (hp : Nat.Prime 103) (hq : ¬ Nat.Prime (103 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 103 ∧ Nat.Prime (k * (103 - k) - 1) :=
  absurd hq (by norm_num)
private theorem exists_104 (hp : Nat.Prime 104) (hq : ¬ Nat.Prime (104 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 104 ∧ Nat.Prime (k * (104 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_105 (hp : Nat.Prime 105) (hq : ¬ Nat.Prime (105 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 105 ∧ Nat.Prime (k * (105 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_106 (hp : Nat.Prime 106) (hq : ¬ Nat.Prime (106 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 106 ∧ Nat.Prime (k * (106 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_107 (hp : Nat.Prime 107) (hq : ¬ Nat.Prime (107 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 107 ∧ Nat.Prime (k * (107 - k) - 1) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_108 (hp : Nat.Prime 108) (hq : ¬ Nat.Prime (108 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 108 ∧ Nat.Prime (k * (108 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_109 (hp : Nat.Prime 109) (hq : ¬ Nat.Prime (109 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 109 ∧ Nat.Prime (k * (109 - k) - 1) :=
  absurd hq (by norm_num)
private theorem exists_110 (hp : Nat.Prime 110) (hq : ¬ Nat.Prime (110 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 110 ∧ Nat.Prime (k * (110 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_111 (hp : Nat.Prime 111) (hq : ¬ Nat.Prime (111 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 111 ∧ Nat.Prime (k * (111 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_112 (hp : Nat.Prime 112) (hq : ¬ Nat.Prime (112 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 112 ∧ Nat.Prime (k * (112 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_113 (hp : Nat.Prime 113) (hq : ¬ Nat.Prime (113 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 113 ∧ Nat.Prime (k * (113 - k) - 1) :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_114 (hp : Nat.Prime 114) (hq : ¬ Nat.Prime (114 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 114 ∧ Nat.Prime (k * (114 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_115 (hp : Nat.Prime 115) (hq : ¬ Nat.Prime (115 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 115 ∧ Nat.Prime (k * (115 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_116 (hp : Nat.Prime 116) (hq : ¬ Nat.Prime (116 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 116 ∧ Nat.Prime (k * (116 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_117 (hp : Nat.Prime 117) (hq : ¬ Nat.Prime (117 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 117 ∧ Nat.Prime (k * (117 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_118 (hp : Nat.Prime 118) (hq : ¬ Nat.Prime (118 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 118 ∧ Nat.Prime (k * (118 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_119 (hp : Nat.Prime 119) (hq : ¬ Nat.Prime (119 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 119 ∧ Nat.Prime (k * (119 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_120 (hp : Nat.Prime 120) (hq : ¬ Nat.Prime (120 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 120 ∧ Nat.Prime (k * (120 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_121 (hp : Nat.Prime 121) (hq : ¬ Nat.Prime (121 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 121 ∧ Nat.Prime (k * (121 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_122 (hp : Nat.Prime 122) (hq : ¬ Nat.Prime (122 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 122 ∧ Nat.Prime (k * (122 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_123 (hp : Nat.Prime 123) (hq : ¬ Nat.Prime (123 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 123 ∧ Nat.Prime (k * (123 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_124 (hp : Nat.Prime 124) (hq : ¬ Nat.Prime (124 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 124 ∧ Nat.Prime (k * (124 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_125 (hp : Nat.Prime 125) (hq : ¬ Nat.Prime (125 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 125 ∧ Nat.Prime (k * (125 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_126 (hp : Nat.Prime 126) (hq : ¬ Nat.Prime (126 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 126 ∧ Nat.Prime (k * (126 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_127 (hp : Nat.Prime 127) (hq : ¬ Nat.Prime (127 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 127 ∧ Nat.Prime (k * (127 - k) - 1) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_128 (hp : Nat.Prime 128) (hq : ¬ Nat.Prime (128 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 128 ∧ Nat.Prime (k * (128 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_129 (hp : Nat.Prime 129) (hq : ¬ Nat.Prime (129 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 129 ∧ Nat.Prime (k * (129 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_130 (hp : Nat.Prime 130) (hq : ¬ Nat.Prime (130 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 130 ∧ Nat.Prime (k * (130 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_131 (hp : Nat.Prime 131) (hq : ¬ Nat.Prime (131 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 131 ∧ Nat.Prime (k * (131 - k) - 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_132 (hp : Nat.Prime 132) (hq : ¬ Nat.Prime (132 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 132 ∧ Nat.Prime (k * (132 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_133 (hp : Nat.Prime 133) (hq : ¬ Nat.Prime (133 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 133 ∧ Nat.Prime (k * (133 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_134 (hp : Nat.Prime 134) (hq : ¬ Nat.Prime (134 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 134 ∧ Nat.Prime (k * (134 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_135 (hp : Nat.Prime 135) (hq : ¬ Nat.Prime (135 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 135 ∧ Nat.Prime (k * (135 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_136 (hp : Nat.Prime 136) (hq : ¬ Nat.Prime (136 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 136 ∧ Nat.Prime (k * (136 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_137 (hp : Nat.Prime 137) (hq : ¬ Nat.Prime (137 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 137 ∧ Nat.Prime (k * (137 - k) - 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_138 (hp : Nat.Prime 138) (hq : ¬ Nat.Prime (138 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 138 ∧ Nat.Prime (k * (138 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_139 (hp : Nat.Prime 139) (hq : ¬ Nat.Prime (139 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 139 ∧ Nat.Prime (k * (139 - k) - 1) :=
  absurd hq (by norm_num)
private theorem exists_140 (hp : Nat.Prime 140) (hq : ¬ Nat.Prime (140 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 140 ∧ Nat.Prime (k * (140 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_141 (hp : Nat.Prime 141) (hq : ¬ Nat.Prime (141 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 141 ∧ Nat.Prime (k * (141 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_142 (hp : Nat.Prime 142) (hq : ¬ Nat.Prime (142 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 142 ∧ Nat.Prime (k * (142 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_143 (hp : Nat.Prime 143) (hq : ¬ Nat.Prime (143 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 143 ∧ Nat.Prime (k * (143 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_144 (hp : Nat.Prime 144) (hq : ¬ Nat.Prime (144 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 144 ∧ Nat.Prime (k * (144 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_145 (hp : Nat.Prime 145) (hq : ¬ Nat.Prime (145 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 145 ∧ Nat.Prime (k * (145 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_146 (hp : Nat.Prime 146) (hq : ¬ Nat.Prime (146 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 146 ∧ Nat.Prime (k * (146 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_147 (hp : Nat.Prime 147) (hq : ¬ Nat.Prime (147 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 147 ∧ Nat.Prime (k * (147 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_148 (hp : Nat.Prime 148) (hq : ¬ Nat.Prime (148 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 148 ∧ Nat.Prime (k * (148 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_149 (hp : Nat.Prime 149) (hq : ¬ Nat.Prime (149 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 149 ∧ Nat.Prime (k * (149 - k) - 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_150 (hp : Nat.Prime 150) (hq : ¬ Nat.Prime (150 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 150 ∧ Nat.Prime (k * (150 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_151 (hp : Nat.Prime 151) (hq : ¬ Nat.Prime (151 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 151 ∧ Nat.Prime (k * (151 - k) - 1) :=
  absurd hq (by norm_num)
private theorem exists_152 (hp : Nat.Prime 152) (hq : ¬ Nat.Prime (152 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 152 ∧ Nat.Prime (k * (152 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_153 (hp : Nat.Prime 153) (hq : ¬ Nat.Prime (153 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 153 ∧ Nat.Prime (k * (153 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_154 (hp : Nat.Prime 154) (hq : ¬ Nat.Prime (154 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 154 ∧ Nat.Prime (k * (154 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_155 (hp : Nat.Prime 155) (hq : ¬ Nat.Prime (155 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 155 ∧ Nat.Prime (k * (155 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_156 (hp : Nat.Prime 156) (hq : ¬ Nat.Prime (156 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 156 ∧ Nat.Prime (k * (156 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_157 (hp : Nat.Prime 157) (hq : ¬ Nat.Prime (157 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 157 ∧ Nat.Prime (k * (157 - k) - 1) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_158 (hp : Nat.Prime 158) (hq : ¬ Nat.Prime (158 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 158 ∧ Nat.Prime (k * (158 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_159 (hp : Nat.Prime 159) (hq : ¬ Nat.Prime (159 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 159 ∧ Nat.Prime (k * (159 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_160 (hp : Nat.Prime 160) (hq : ¬ Nat.Prime (160 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 160 ∧ Nat.Prime (k * (160 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_161 (hp : Nat.Prime 161) (hq : ¬ Nat.Prime (161 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 161 ∧ Nat.Prime (k * (161 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_162 (hp : Nat.Prime 162) (hq : ¬ Nat.Prime (162 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 162 ∧ Nat.Prime (k * (162 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_163 (hp : Nat.Prime 163) (hq : ¬ Nat.Prime (163 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 163 ∧ Nat.Prime (k * (163 - k) - 1) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_164 (hp : Nat.Prime 164) (hq : ¬ Nat.Prime (164 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 164 ∧ Nat.Prime (k * (164 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_165 (hp : Nat.Prime 165) (hq : ¬ Nat.Prime (165 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 165 ∧ Nat.Prime (k * (165 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_166 (hp : Nat.Prime 166) (hq : ¬ Nat.Prime (166 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 166 ∧ Nat.Prime (k * (166 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_167 (hp : Nat.Prime 167) (hq : ¬ Nat.Prime (167 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 167 ∧ Nat.Prime (k * (167 - k) - 1) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_168 (hp : Nat.Prime 168) (hq : ¬ Nat.Prime (168 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 168 ∧ Nat.Prime (k * (168 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_169 (hp : Nat.Prime 169) (hq : ¬ Nat.Prime (169 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 169 ∧ Nat.Prime (k * (169 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_170 (hp : Nat.Prime 170) (hq : ¬ Nat.Prime (170 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 170 ∧ Nat.Prime (k * (170 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_171 (hp : Nat.Prime 171) (hq : ¬ Nat.Prime (171 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 171 ∧ Nat.Prime (k * (171 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_172 (hp : Nat.Prime 172) (hq : ¬ Nat.Prime (172 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 172 ∧ Nat.Prime (k * (172 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_173 (hp : Nat.Prime 173) (hq : ¬ Nat.Prime (173 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 173 ∧ Nat.Prime (k * (173 - k) - 1) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_174 (hp : Nat.Prime 174) (hq : ¬ Nat.Prime (174 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 174 ∧ Nat.Prime (k * (174 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_175 (hp : Nat.Prime 175) (hq : ¬ Nat.Prime (175 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 175 ∧ Nat.Prime (k * (175 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_176 (hp : Nat.Prime 176) (hq : ¬ Nat.Prime (176 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 176 ∧ Nat.Prime (k * (176 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_177 (hp : Nat.Prime 177) (hq : ¬ Nat.Prime (177 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 177 ∧ Nat.Prime (k * (177 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_178 (hp : Nat.Prime 178) (hq : ¬ Nat.Prime (178 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 178 ∧ Nat.Prime (k * (178 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_179 (hp : Nat.Prime 179) (hq : ¬ Nat.Prime (179 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 179 ∧ Nat.Prime (k * (179 - k) - 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_180 (hp : Nat.Prime 180) (hq : ¬ Nat.Prime (180 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 180 ∧ Nat.Prime (k * (180 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_181 (hp : Nat.Prime 181) (hq : ¬ Nat.Prime (181 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 181 ∧ Nat.Prime (k * (181 - k) - 1) :=
  absurd hq (by norm_num)
private theorem exists_182 (hp : Nat.Prime 182) (hq : ¬ Nat.Prime (182 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 182 ∧ Nat.Prime (k * (182 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_183 (hp : Nat.Prime 183) (hq : ¬ Nat.Prime (183 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 183 ∧ Nat.Prime (k * (183 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_184 (hp : Nat.Prime 184) (hq : ¬ Nat.Prime (184 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 184 ∧ Nat.Prime (k * (184 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_185 (hp : Nat.Prime 185) (hq : ¬ Nat.Prime (185 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 185 ∧ Nat.Prime (k * (185 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_186 (hp : Nat.Prime 186) (hq : ¬ Nat.Prime (186 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 186 ∧ Nat.Prime (k * (186 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_187 (hp : Nat.Prime 187) (hq : ¬ Nat.Prime (187 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 187 ∧ Nat.Prime (k * (187 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_188 (hp : Nat.Prime 188) (hq : ¬ Nat.Prime (188 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 188 ∧ Nat.Prime (k * (188 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_189 (hp : Nat.Prime 189) (hq : ¬ Nat.Prime (189 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 189 ∧ Nat.Prime (k * (189 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_190 (hp : Nat.Prime 190) (hq : ¬ Nat.Prime (190 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 190 ∧ Nat.Prime (k * (190 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_191 (hp : Nat.Prime 191) (hq : ¬ Nat.Prime (191 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 191 ∧ Nat.Prime (k * (191 - k) - 1) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_192 (hp : Nat.Prime 192) (hq : ¬ Nat.Prime (192 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 192 ∧ Nat.Prime (k * (192 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_193 (hp : Nat.Prime 193) (hq : ¬ Nat.Prime (193 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 193 ∧ Nat.Prime (k * (193 - k) - 1) :=
  absurd hq (by norm_num)
private theorem exists_194 (hp : Nat.Prime 194) (hq : ¬ Nat.Prime (194 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 194 ∧ Nat.Prime (k * (194 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_195 (hp : Nat.Prime 195) (hq : ¬ Nat.Prime (195 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 195 ∧ Nat.Prime (k * (195 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_196 (hp : Nat.Prime 196) (hq : ¬ Nat.Prime (196 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 196 ∧ Nat.Prime (k * (196 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_197 (hp : Nat.Prime 197) (hq : ¬ Nat.Prime (197 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 197 ∧ Nat.Prime (k * (197 - k) - 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_198 (hp : Nat.Prime 198) (hq : ¬ Nat.Prime (198 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 198 ∧ Nat.Prime (k * (198 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_199 (hp : Nat.Prime 199) (hq : ¬ Nat.Prime (199 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 199 ∧ Nat.Prime (k * (199 - k) - 1) :=
  absurd hq (by norm_num)
private theorem exists_200 (hp : Nat.Prime 200) (hq : ¬ Nat.Prime (200 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 200 ∧ Nat.Prime (k * (200 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_201 (hp : Nat.Prime 201) (hq : ¬ Nat.Prime (201 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 201 ∧ Nat.Prime (k * (201 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_202 (hp : Nat.Prime 202) (hq : ¬ Nat.Prime (202 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 202 ∧ Nat.Prime (k * (202 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_203 (hp : Nat.Prime 203) (hq : ¬ Nat.Prime (203 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 203 ∧ Nat.Prime (k * (203 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_204 (hp : Nat.Prime 204) (hq : ¬ Nat.Prime (204 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 204 ∧ Nat.Prime (k * (204 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_205 (hp : Nat.Prime 205) (hq : ¬ Nat.Prime (205 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 205 ∧ Nat.Prime (k * (205 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_206 (hp : Nat.Prime 206) (hq : ¬ Nat.Prime (206 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 206 ∧ Nat.Prime (k * (206 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_207 (hp : Nat.Prime 207) (hq : ¬ Nat.Prime (207 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 207 ∧ Nat.Prime (k * (207 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_208 (hp : Nat.Prime 208) (hq : ¬ Nat.Prime (208 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 208 ∧ Nat.Prime (k * (208 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_209 (hp : Nat.Prime 209) (hq : ¬ Nat.Prime (209 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 209 ∧ Nat.Prime (k * (209 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_210 (hp : Nat.Prime 210) (hq : ¬ Nat.Prime (210 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 210 ∧ Nat.Prime (k * (210 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_211 (hp : Nat.Prime 211) (hq : ¬ Nat.Prime (211 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 211 ∧ Nat.Prime (k * (211 - k) - 1) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_212 (hp : Nat.Prime 212) (hq : ¬ Nat.Prime (212 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 212 ∧ Nat.Prime (k * (212 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_213 (hp : Nat.Prime 213) (hq : ¬ Nat.Prime (213 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 213 ∧ Nat.Prime (k * (213 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_214 (hp : Nat.Prime 214) (hq : ¬ Nat.Prime (214 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 214 ∧ Nat.Prime (k * (214 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_215 (hp : Nat.Prime 215) (hq : ¬ Nat.Prime (215 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 215 ∧ Nat.Prime (k * (215 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_216 (hp : Nat.Prime 216) (hq : ¬ Nat.Prime (216 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 216 ∧ Nat.Prime (k * (216 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_217 (hp : Nat.Prime 217) (hq : ¬ Nat.Prime (217 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 217 ∧ Nat.Prime (k * (217 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_218 (hp : Nat.Prime 218) (hq : ¬ Nat.Prime (218 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 218 ∧ Nat.Prime (k * (218 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_219 (hp : Nat.Prime 219) (hq : ¬ Nat.Prime (219 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 219 ∧ Nat.Prime (k * (219 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_220 (hp : Nat.Prime 220) (hq : ¬ Nat.Prime (220 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 220 ∧ Nat.Prime (k * (220 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_221 (hp : Nat.Prime 221) (hq : ¬ Nat.Prime (221 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 221 ∧ Nat.Prime (k * (221 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_222 (hp : Nat.Prime 222) (hq : ¬ Nat.Prime (222 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 222 ∧ Nat.Prime (k * (222 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_223 (hp : Nat.Prime 223) (hq : ¬ Nat.Prime (223 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 223 ∧ Nat.Prime (k * (223 - k) - 1) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_224 (hp : Nat.Prime 224) (hq : ¬ Nat.Prime (224 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 224 ∧ Nat.Prime (k * (224 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_225 (hp : Nat.Prime 225) (hq : ¬ Nat.Prime (225 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 225 ∧ Nat.Prime (k * (225 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_226 (hp : Nat.Prime 226) (hq : ¬ Nat.Prime (226 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 226 ∧ Nat.Prime (k * (226 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_227 (hp : Nat.Prime 227) (hq : ¬ Nat.Prime (227 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 227 ∧ Nat.Prime (k * (227 - k) - 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_228 (hp : Nat.Prime 228) (hq : ¬ Nat.Prime (228 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 228 ∧ Nat.Prime (k * (228 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_229 (hp : Nat.Prime 229) (hq : ¬ Nat.Prime (229 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 229 ∧ Nat.Prime (k * (229 - k) - 1) :=
  absurd hq (by norm_num)
private theorem exists_230 (hp : Nat.Prime 230) (hq : ¬ Nat.Prime (230 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 230 ∧ Nat.Prime (k * (230 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_231 (hp : Nat.Prime 231) (hq : ¬ Nat.Prime (231 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 231 ∧ Nat.Prime (k * (231 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_232 (hp : Nat.Prime 232) (hq : ¬ Nat.Prime (232 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 232 ∧ Nat.Prime (k * (232 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_233 (hp : Nat.Prime 233) (hq : ¬ Nat.Prime (233 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 233 ∧ Nat.Prime (k * (233 - k) - 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_234 (hp : Nat.Prime 234) (hq : ¬ Nat.Prime (234 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 234 ∧ Nat.Prime (k * (234 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_235 (hp : Nat.Prime 235) (hq : ¬ Nat.Prime (235 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 235 ∧ Nat.Prime (k * (235 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_236 (hp : Nat.Prime 236) (hq : ¬ Nat.Prime (236 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 236 ∧ Nat.Prime (k * (236 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_237 (hp : Nat.Prime 237) (hq : ¬ Nat.Prime (237 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 237 ∧ Nat.Prime (k * (237 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_238 (hp : Nat.Prime 238) (hq : ¬ Nat.Prime (238 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 238 ∧ Nat.Prime (k * (238 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_239 (hp : Nat.Prime 239) (hq : ¬ Nat.Prime (239 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 239 ∧ Nat.Prime (k * (239 - k) - 1) :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_240 (hp : Nat.Prime 240) (hq : ¬ Nat.Prime (240 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 240 ∧ Nat.Prime (k * (240 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_241 (hp : Nat.Prime 241) (hq : ¬ Nat.Prime (241 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 241 ∧ Nat.Prime (k * (241 - k) - 1) :=
  absurd hq (by norm_num)
private theorem exists_242 (hp : Nat.Prime 242) (hq : ¬ Nat.Prime (242 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 242 ∧ Nat.Prime (k * (242 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_243 (hp : Nat.Prime 243) (hq : ¬ Nat.Prime (243 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 243 ∧ Nat.Prime (k * (243 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_244 (hp : Nat.Prime 244) (hq : ¬ Nat.Prime (244 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 244 ∧ Nat.Prime (k * (244 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_245 (hp : Nat.Prime 245) (hq : ¬ Nat.Prime (245 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 245 ∧ Nat.Prime (k * (245 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_246 (hp : Nat.Prime 246) (hq : ¬ Nat.Prime (246 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 246 ∧ Nat.Prime (k * (246 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_247 (hp : Nat.Prime 247) (hq : ¬ Nat.Prime (247 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 247 ∧ Nat.Prime (k * (247 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_248 (hp : Nat.Prime 248) (hq : ¬ Nat.Prime (248 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 248 ∧ Nat.Prime (k * (248 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_249 (hp : Nat.Prime 249) (hq : ¬ Nat.Prime (249 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 249 ∧ Nat.Prime (k * (249 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_250 (hp : Nat.Prime 250) (hq : ¬ Nat.Prime (250 - 2)) : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ 250 ∧ Nat.Prime (k * (250 - k) - 1) :=
  absurd hp (by norm_num)
private theorem exists_block_101_120 (p : ℕ) (hlo : 101 ≤ p) (hhi : p ≤ 120) (hp : p.Prime) (hq : ¬ Nat.Prime (p - 2)) :
    ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ p ∧ Nat.Prime (k * (p - k) - 1) := by
  interval_cases p
  · exact exists_101 hp hq
  · exact exists_102 hp hq
  · exact exists_103 hp hq
  · exact exists_104 hp hq
  · exact exists_105 hp hq
  · exact exists_106 hp hq
  · exact exists_107 hp hq
  · exact exists_108 hp hq
  · exact exists_109 hp hq
  · exact exists_110 hp hq
  · exact exists_111 hp hq
  · exact exists_112 hp hq
  · exact exists_113 hp hq
  · exact exists_114 hp hq
  · exact exists_115 hp hq
  · exact exists_116 hp hq
  · exact exists_117 hp hq
  · exact exists_118 hp hq
  · exact exists_119 hp hq
  · exact exists_120 hp hq
private theorem exists_block_121_140 (p : ℕ) (hlo : 121 ≤ p) (hhi : p ≤ 140) (hp : p.Prime) (hq : ¬ Nat.Prime (p - 2)) :
    ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ p ∧ Nat.Prime (k * (p - k) - 1) := by
  interval_cases p
  · exact exists_121 hp hq
  · exact exists_122 hp hq
  · exact exists_123 hp hq
  · exact exists_124 hp hq
  · exact exists_125 hp hq
  · exact exists_126 hp hq
  · exact exists_127 hp hq
  · exact exists_128 hp hq
  · exact exists_129 hp hq
  · exact exists_130 hp hq
  · exact exists_131 hp hq
  · exact exists_132 hp hq
  · exact exists_133 hp hq
  · exact exists_134 hp hq
  · exact exists_135 hp hq
  · exact exists_136 hp hq
  · exact exists_137 hp hq
  · exact exists_138 hp hq
  · exact exists_139 hp hq
  · exact exists_140 hp hq
private theorem exists_block_141_160 (p : ℕ) (hlo : 141 ≤ p) (hhi : p ≤ 160) (hp : p.Prime) (hq : ¬ Nat.Prime (p - 2)) :
    ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ p ∧ Nat.Prime (k * (p - k) - 1) := by
  interval_cases p
  · exact exists_141 hp hq
  · exact exists_142 hp hq
  · exact exists_143 hp hq
  · exact exists_144 hp hq
  · exact exists_145 hp hq
  · exact exists_146 hp hq
  · exact exists_147 hp hq
  · exact exists_148 hp hq
  · exact exists_149 hp hq
  · exact exists_150 hp hq
  · exact exists_151 hp hq
  · exact exists_152 hp hq
  · exact exists_153 hp hq
  · exact exists_154 hp hq
  · exact exists_155 hp hq
  · exact exists_156 hp hq
  · exact exists_157 hp hq
  · exact exists_158 hp hq
  · exact exists_159 hp hq
  · exact exists_160 hp hq
private theorem exists_block_161_180 (p : ℕ) (hlo : 161 ≤ p) (hhi : p ≤ 180) (hp : p.Prime) (hq : ¬ Nat.Prime (p - 2)) :
    ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ p ∧ Nat.Prime (k * (p - k) - 1) := by
  interval_cases p
  · exact exists_161 hp hq
  · exact exists_162 hp hq
  · exact exists_163 hp hq
  · exact exists_164 hp hq
  · exact exists_165 hp hq
  · exact exists_166 hp hq
  · exact exists_167 hp hq
  · exact exists_168 hp hq
  · exact exists_169 hp hq
  · exact exists_170 hp hq
  · exact exists_171 hp hq
  · exact exists_172 hp hq
  · exact exists_173 hp hq
  · exact exists_174 hp hq
  · exact exists_175 hp hq
  · exact exists_176 hp hq
  · exact exists_177 hp hq
  · exact exists_178 hp hq
  · exact exists_179 hp hq
  · exact exists_180 hp hq
private theorem exists_block_181_200 (p : ℕ) (hlo : 181 ≤ p) (hhi : p ≤ 200) (hp : p.Prime) (hq : ¬ Nat.Prime (p - 2)) :
    ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ p ∧ Nat.Prime (k * (p - k) - 1) := by
  interval_cases p
  · exact exists_181 hp hq
  · exact exists_182 hp hq
  · exact exists_183 hp hq
  · exact exists_184 hp hq
  · exact exists_185 hp hq
  · exact exists_186 hp hq
  · exact exists_187 hp hq
  · exact exists_188 hp hq
  · exact exists_189 hp hq
  · exact exists_190 hp hq
  · exact exists_191 hp hq
  · exact exists_192 hp hq
  · exact exists_193 hp hq
  · exact exists_194 hp hq
  · exact exists_195 hp hq
  · exact exists_196 hp hq
  · exact exists_197 hp hq
  · exact exists_198 hp hq
  · exact exists_199 hp hq
  · exact exists_200 hp hq
private theorem exists_block_201_220 (p : ℕ) (hlo : 201 ≤ p) (hhi : p ≤ 220) (hp : p.Prime) (hq : ¬ Nat.Prime (p - 2)) :
    ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ p ∧ Nat.Prime (k * (p - k) - 1) := by
  interval_cases p
  · exact exists_201 hp hq
  · exact exists_202 hp hq
  · exact exists_203 hp hq
  · exact exists_204 hp hq
  · exact exists_205 hp hq
  · exact exists_206 hp hq
  · exact exists_207 hp hq
  · exact exists_208 hp hq
  · exact exists_209 hp hq
  · exact exists_210 hp hq
  · exact exists_211 hp hq
  · exact exists_212 hp hq
  · exact exists_213 hp hq
  · exact exists_214 hp hq
  · exact exists_215 hp hq
  · exact exists_216 hp hq
  · exact exists_217 hp hq
  · exact exists_218 hp hq
  · exact exists_219 hp hq
  · exact exists_220 hp hq
private theorem exists_block_221_240 (p : ℕ) (hlo : 221 ≤ p) (hhi : p ≤ 240) (hp : p.Prime) (hq : ¬ Nat.Prime (p - 2)) :
    ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ p ∧ Nat.Prime (k * (p - k) - 1) := by
  interval_cases p
  · exact exists_221 hp hq
  · exact exists_222 hp hq
  · exact exists_223 hp hq
  · exact exists_224 hp hq
  · exact exists_225 hp hq
  · exact exists_226 hp hq
  · exact exists_227 hp hq
  · exact exists_228 hp hq
  · exact exists_229 hp hq
  · exact exists_230 hp hq
  · exact exists_231 hp hq
  · exact exists_232 hp hq
  · exact exists_233 hp hq
  · exact exists_234 hp hq
  · exact exists_235 hp hq
  · exact exists_236 hp hq
  · exact exists_237 hp hq
  · exact exists_238 hp hq
  · exact exists_239 hp hq
  · exact exists_240 hp hq
private theorem exists_block_241_250 (p : ℕ) (hlo : 241 ≤ p) (hhi : p ≤ 250) (hp : p.Prime) (hq : ¬ Nat.Prime (p - 2)) :
    ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ p ∧ Nat.Prime (k * (p - k) - 1) := by
  interval_cases p
  · exact exists_241 hp hq
  · exact exists_242 hp hq
  · exact exists_243 hp hq
  · exact exists_244 hp hq
  · exact exists_245 hp hq
  · exact exists_246 hp hq
  · exact exists_247 hp hq
  · exact exists_248 hp hq
  · exact exists_249 hp hq
  · exact exists_250 hp hq

private theorem exists_of_range (p : ℕ) (hn : 100 < p) (hN : p ≤ 250) (hp : p.Prime) (hq : ¬ Nat.Prime (p - 2)) :
    ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ p ∧ Nat.Prime (k * (p - k) - 1) := by
  rcases Nat.lt_or_ge p 121 with h121 | h121
  · exact exists_block_101_120 p (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h121) hp hq
  rcases Nat.lt_or_ge p 141 with h141 | h141
  · exact exists_block_121_140 p h121 (Nat.lt_succ_iff.mp h141) hp hq
  rcases Nat.lt_or_ge p 161 with h161 | h161
  · exact exists_block_141_160 p h141 (Nat.lt_succ_iff.mp h161) hp hq
  rcases Nat.lt_or_ge p 181 with h181 | h181
  · exact exists_block_161_180 p h161 (Nat.lt_succ_iff.mp h181) hp hq
  rcases Nat.lt_or_ge p 201 with h201 | h201
  · exact exists_block_181_200 p h181 (Nat.lt_succ_iff.mp h201) hp hq
  rcases Nat.lt_or_ge p 221 with h221 | h221
  · exact exists_block_201_220 p h201 (Nat.lt_succ_iff.mp h221) hp hq
  rcases Nat.lt_or_ge p 241 with h241 | h241
  · exact exists_block_221_240 p h221 (Nat.lt_succ_iff.mp h241) hp hq
  exact exists_block_241_250 p h241 hN hp hq

def H1 : Prop :=
  ∀ p : ℕ, 100 < p → p ≤ 250 → p.Prime → ¬ Nat.Prime (p - 2) → ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ p ∧ Nat.Prime (k * (p - k) - 1)

def H2 : Prop :=
  ∀ p : ℕ, 250 < p → p.Prime → ¬ Nat.Prime (p - 2) → ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ p ∧ Nat.Prime (k * (p - k) - 1)

theorem H1_holds : H1 := by
  intro p hn hN hp hq
  exact exists_of_range p hn hN hp hq

theorem main : H1 → H2 → OMA.R_oeis_a231635_R1_H2_R1.H2 := by
  intro h1 h2 p hl hp hq
  rcases Nat.lt_or_ge 250 p with h | h
  · exact h2 p h hp hq
  · exact h1 p hl h hp hq

end OMA.R_oeis_a231635_R1_H2_R1_H2_R1
