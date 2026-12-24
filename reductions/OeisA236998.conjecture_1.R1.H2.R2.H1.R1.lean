import OMAReductions.R_OeisA236998_conjecture_1_R1_H2_R2
import Mathlib


/-
  Every m with 100 < m ≤ 250 satisfies the leftover claim H1 of OeisA236998.conjecture_1.R1.H2.R2, by explicit witnesses.
  The leftover is every m > 250.
-/

namespace OMA.R_OeisA236998_conjecture_1_R1_H2_R2_H1_R1

private theorem exists_101 (ho : ¬ 2 ∣ 101) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 101 ∧ IsSquare (x.totient * y.totient) :=
  ⟨6, 95, by norm_num, by norm_num, by norm_num, ⟨12, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_102 (ho : ¬ 2 ∣ 102) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 102 ∧ IsSquare (x.totient * y.totient) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_103 (ho : ¬ 2 ∣ 103) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 103 ∧ IsSquare (x.totient * y.totient) :=
  ⟨2, 101, by norm_num, by norm_num, by norm_num, ⟨10, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_104 (ho : ¬ 2 ∣ 104) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 104 ∧ IsSquare (x.totient * y.totient) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_105 (ho : ¬ 2 ∣ 105) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 105 ∧ IsSquare (x.totient * y.totient) :=
  ⟨3, 102, by norm_num, by norm_num, by norm_num, ⟨8, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_106 (ho : ¬ 2 ∣ 106) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 106 ∧ IsSquare (x.totient * y.totient) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_107 (ho : ¬ 2 ∣ 107) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 107 ∧ IsSquare (x.totient * y.totient) :=
  ⟨16, 91, by norm_num, by norm_num, by norm_num, ⟨24, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_108 (ho : ¬ 2 ∣ 108) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 108 ∧ IsSquare (x.totient * y.totient) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_109 (ho : ¬ 2 ∣ 109) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 109 ∧ IsSquare (x.totient * y.totient) :=
  ⟨1, 108, by norm_num, by norm_num, by norm_num, ⟨6, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_110 (ho : ¬ 2 ∣ 110) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 110 ∧ IsSquare (x.totient * y.totient) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_111 (ho : ¬ 2 ∣ 111) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 111 ∧ IsSquare (x.totient * y.totient) :=
  ⟨10, 101, by norm_num, by norm_num, by norm_num, ⟨20, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_112 (ho : ¬ 2 ∣ 112) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 112 ∧ IsSquare (x.totient * y.totient) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_113 (ho : ¬ 2 ∣ 113) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 113 ∧ IsSquare (x.totient * y.totient) :=
  ⟨5, 108, by norm_num, by norm_num, by norm_num, ⟨12, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_114 (ho : ¬ 2 ∣ 114) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 114 ∧ IsSquare (x.totient * y.totient) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_115 (ho : ¬ 2 ∣ 115) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 115 ∧ IsSquare (x.totient * y.totient) :=
  ⟨1, 114, by norm_num, by norm_num, by norm_num, ⟨6, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_116 (ho : ¬ 2 ∣ 116) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 116 ∧ IsSquare (x.totient * y.totient) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_117 (ho : ¬ 2 ∣ 117) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 117 ∧ IsSquare (x.totient * y.totient) :=
  ⟨6, 111, by norm_num, by norm_num, by norm_num, ⟨12, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_118 (ho : ¬ 2 ∣ 118) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 118 ∧ IsSquare (x.totient * y.totient) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_119 (ho : ¬ 2 ∣ 119) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 119 ∧ IsSquare (x.totient * y.totient) :=
  ⟨5, 114, by norm_num, by norm_num, by norm_num, ⟨12, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_120 (ho : ¬ 2 ∣ 120) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 120 ∧ IsSquare (x.totient * y.totient) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_121 (ho : ¬ 2 ∣ 121) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 121 ∧ IsSquare (x.totient * y.totient) :=
  ⟨4, 117, by norm_num, by norm_num, by norm_num, ⟨12, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_122 (ho : ¬ 2 ∣ 122) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 122 ∧ IsSquare (x.totient * y.totient) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_123 (ho : ¬ 2 ∣ 123) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 123 ∧ IsSquare (x.totient * y.totient) :=
  ⟨3, 120, by norm_num, by norm_num, by norm_num, ⟨8, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_124 (ho : ¬ 2 ∣ 124) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 124 ∧ IsSquare (x.totient * y.totient) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_125 (ho : ¬ 2 ∣ 125) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 125 ∧ IsSquare (x.totient * y.totient) :=
  ⟨13, 112, by norm_num, by norm_num, by norm_num, ⟨24, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_126 (ho : ¬ 2 ∣ 126) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 126 ∧ IsSquare (x.totient * y.totient) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_127 (ho : ¬ 2 ∣ 127) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 127 ∧ IsSquare (x.totient * y.totient) :=
  ⟨1, 126, by norm_num, by norm_num, by norm_num, ⟨6, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_128 (ho : ¬ 2 ∣ 128) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 128 ∧ IsSquare (x.totient * y.totient) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_129 (ho : ¬ 2 ∣ 129) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 129 ∧ IsSquare (x.totient * y.totient) :=
  ⟨1, 128, by norm_num, by norm_num, by norm_num, ⟨8, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_130 (ho : ¬ 2 ∣ 130) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 130 ∧ IsSquare (x.totient * y.totient) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_131 (ho : ¬ 2 ∣ 131) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 131 ∧ IsSquare (x.totient * y.totient) :=
  ⟨5, 126, by norm_num, by norm_num, by norm_num, ⟨12, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_132 (ho : ¬ 2 ∣ 132) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 132 ∧ IsSquare (x.totient * y.totient) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_133 (ho : ¬ 2 ∣ 133) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 133 ∧ IsSquare (x.totient * y.totient) :=
  ⟨5, 128, by norm_num, by norm_num, by norm_num, ⟨16, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_134 (ho : ¬ 2 ∣ 134) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 134 ∧ IsSquare (x.totient * y.totient) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_135 (ho : ¬ 2 ∣ 135) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 135 ∧ IsSquare (x.totient * y.totient) :=
  ⟨10, 125, by norm_num, by norm_num, by norm_num, ⟨20, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_136 (ho : ¬ 2 ∣ 136) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 136 ∧ IsSquare (x.totient * y.totient) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_137 (ho : ¬ 2 ∣ 137) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 137 ∧ IsSquare (x.totient * y.totient) :=
  ⟨1, 136, by norm_num, by norm_num, by norm_num, ⟨8, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_138 (ho : ¬ 2 ∣ 138) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 138 ∧ IsSquare (x.totient * y.totient) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_139 (ho : ¬ 2 ∣ 139) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 139 ∧ IsSquare (x.totient * y.totient) :=
  ⟨4, 135, by norm_num, by norm_num, by norm_num, ⟨12, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_140 (ho : ¬ 2 ∣ 140) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 140 ∧ IsSquare (x.totient * y.totient) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_141 (ho : ¬ 2 ∣ 141) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 141 ∧ IsSquare (x.totient * y.totient) :=
  ⟨5, 136, by norm_num, by norm_num, by norm_num, ⟨16, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_142 (ho : ¬ 2 ∣ 142) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 142 ∧ IsSquare (x.totient * y.totient) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_143 (ho : ¬ 2 ∣ 143) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 143 ∧ IsSquare (x.totient * y.totient) :=
  ⟨11, 132, by norm_num, by norm_num, by norm_num, ⟨20, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_144 (ho : ¬ 2 ∣ 144) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 144 ∧ IsSquare (x.totient * y.totient) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_145 (ho : ¬ 2 ∣ 145) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 145 ∧ IsSquare (x.totient * y.totient) :=
  ⟨17, 128, by norm_num, by norm_num, by norm_num, ⟨32, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_146 (ho : ¬ 2 ∣ 146) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 146 ∧ IsSquare (x.totient * y.totient) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_147 (ho : ¬ 2 ∣ 147) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 147 ∧ IsSquare (x.totient * y.totient) :=
  ⟨27, 120, by norm_num, by norm_num, by norm_num, ⟨24, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_148 (ho : ¬ 2 ∣ 148) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 148 ∧ IsSquare (x.totient * y.totient) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_149 (ho : ¬ 2 ∣ 149) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 149 ∧ IsSquare (x.totient * y.totient) :=
  ⟨3, 146, by norm_num, by norm_num, by norm_num, ⟨12, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_150 (ho : ¬ 2 ∣ 150) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 150 ∧ IsSquare (x.totient * y.totient) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_151 (ho : ¬ 2 ∣ 151) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 151 ∧ IsSquare (x.totient * y.totient) :=
  ⟨3, 148, by norm_num, by norm_num, by norm_num, ⟨12, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_152 (ho : ¬ 2 ∣ 152) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 152 ∧ IsSquare (x.totient * y.totient) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_153 (ho : ¬ 2 ∣ 153) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 153 ∧ IsSquare (x.totient * y.totient) :=
  ⟨13, 140, by norm_num, by norm_num, by norm_num, ⟨24, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_154 (ho : ¬ 2 ∣ 154) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 154 ∧ IsSquare (x.totient * y.totient) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_155 (ho : ¬ 2 ∣ 155) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 155 ∧ IsSquare (x.totient * y.totient) :=
  ⟨3, 152, by norm_num, by norm_num, by norm_num, ⟨12, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_156 (ho : ¬ 2 ∣ 156) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 156 ∧ IsSquare (x.totient * y.totient) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_157 (ho : ¬ 2 ∣ 157) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 157 ∧ IsSquare (x.totient * y.totient) :=
  ⟨13, 144, by norm_num, by norm_num, by norm_num, ⟨24, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_158 (ho : ¬ 2 ∣ 158) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 158 ∧ IsSquare (x.totient * y.totient) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_159 (ho : ¬ 2 ∣ 159) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 159 ∧ IsSquare (x.totient * y.totient) :=
  ⟨24, 135, by norm_num, by norm_num, by norm_num, ⟨24, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_160 (ho : ¬ 2 ∣ 160) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 160 ∧ IsSquare (x.totient * y.totient) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_161 (ho : ¬ 2 ∣ 161) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 161 ∧ IsSquare (x.totient * y.totient) :=
  ⟨1, 160, by norm_num, by norm_num, by norm_num, ⟨8, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_162 (ho : ¬ 2 ∣ 162) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 162 ∧ IsSquare (x.totient * y.totient) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_163 (ho : ¬ 2 ∣ 163) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 163 ∧ IsSquare (x.totient * y.totient) :=
  ⟨15, 148, by norm_num, by norm_num, by norm_num, ⟨24, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_164 (ho : ¬ 2 ∣ 164) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 164 ∧ IsSquare (x.totient * y.totient) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_165 (ho : ¬ 2 ∣ 165) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 165 ∧ IsSquare (x.totient * y.totient) :=
  ⟨5, 160, by norm_num, by norm_num, by norm_num, ⟨16, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_166 (ho : ¬ 2 ∣ 166) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 166 ∧ IsSquare (x.totient * y.totient) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_167 (ho : ¬ 2 ∣ 167) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 167 ∧ IsSquare (x.totient * y.totient) :=
  ⟨4, 163, by norm_num, by norm_num, by norm_num, ⟨18, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_168 (ho : ¬ 2 ∣ 168) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 168 ∧ IsSquare (x.totient * y.totient) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_169 (ho : ¬ 2 ∣ 169) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 169 ∧ IsSquare (x.totient * y.totient) :=
  ⟨6, 163, by norm_num, by norm_num, by norm_num, ⟨18, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_170 (ho : ¬ 2 ∣ 170) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 170 ∧ IsSquare (x.totient * y.totient) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_171 (ho : ¬ 2 ∣ 171) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 171 ∧ IsSquare (x.totient * y.totient) :=
  ⟨1, 170, by norm_num, by norm_num, by norm_num, ⟨8, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_172 (ho : ¬ 2 ∣ 172) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 172 ∧ IsSquare (x.totient * y.totient) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_173 (ho : ¬ 2 ∣ 173) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 173 ∧ IsSquare (x.totient * y.totient) :=
  ⟨27, 146, by norm_num, by norm_num, by norm_num, ⟨36, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_174 (ho : ¬ 2 ∣ 174) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 174 ∧ IsSquare (x.totient * y.totient) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_175 (ho : ¬ 2 ∣ 175) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 175 ∧ IsSquare (x.totient * y.totient) :=
  ⟨5, 170, by norm_num, by norm_num, by norm_num, ⟨16, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_176 (ho : ¬ 2 ∣ 176) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 176 ∧ IsSquare (x.totient * y.totient) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_177 (ho : ¬ 2 ∣ 177) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 177 ∧ IsSquare (x.totient * y.totient) :=
  ⟨17, 160, by norm_num, by norm_num, by norm_num, ⟨32, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_178 (ho : ¬ 2 ∣ 178) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 178 ∧ IsSquare (x.totient * y.totient) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_179 (ho : ¬ 2 ∣ 179) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 179 ∧ IsSquare (x.totient * y.totient) :=
  ⟨16, 163, by norm_num, by norm_num, by norm_num, ⟨36, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_180 (ho : ¬ 2 ∣ 180) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 180 ∧ IsSquare (x.totient * y.totient) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_181 (ho : ¬ 2 ∣ 181) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 181 ∧ IsSquare (x.totient * y.totient) :=
  ⟨13, 168, by norm_num, by norm_num, by norm_num, ⟨24, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_182 (ho : ¬ 2 ∣ 182) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 182 ∧ IsSquare (x.totient * y.totient) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_183 (ho : ¬ 2 ∣ 183) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 183 ∧ IsSquare (x.totient * y.totient) :=
  ⟨20, 163, by norm_num, by norm_num, by norm_num, ⟨36, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_184 (ho : ¬ 2 ∣ 184) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 184 ∧ IsSquare (x.totient * y.totient) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_185 (ho : ¬ 2 ∣ 185) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 185 ∧ IsSquare (x.totient * y.totient) :=
  ⟨3, 182, by norm_num, by norm_num, by norm_num, ⟨12, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_186 (ho : ¬ 2 ∣ 186) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 186 ∧ IsSquare (x.totient * y.totient) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_187 (ho : ¬ 2 ∣ 187) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 187 ∧ IsSquare (x.totient * y.totient) :=
  ⟨2, 185, by norm_num, by norm_num, by norm_num, ⟨12, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_188 (ho : ¬ 2 ∣ 188) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 188 ∧ IsSquare (x.totient * y.totient) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_189 (ho : ¬ 2 ∣ 189) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 189 ∧ IsSquare (x.totient * y.totient) :=
  ⟨21, 168, by norm_num, by norm_num, by norm_num, ⟨24, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_190 (ho : ¬ 2 ∣ 190) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 190 ∧ IsSquare (x.totient * y.totient) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_191 (ho : ¬ 2 ∣ 191) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 191 ∧ IsSquare (x.totient * y.totient) :=
  ⟨41, 150, by norm_num, by norm_num, by norm_num, ⟨40, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_192 (ho : ¬ 2 ∣ 192) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 192 ∧ IsSquare (x.totient * y.totient) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_193 (ho : ¬ 2 ∣ 193) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 193 ∧ IsSquare (x.totient * y.totient) :=
  ⟨1, 192, by norm_num, by norm_num, by norm_num, ⟨8, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_194 (ho : ¬ 2 ∣ 194) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 194 ∧ IsSquare (x.totient * y.totient) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_195 (ho : ¬ 2 ∣ 195) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 195 ∧ IsSquare (x.totient * y.totient) :=
  ⟨10, 185, by norm_num, by norm_num, by norm_num, ⟨24, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_196 (ho : ¬ 2 ∣ 196) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 196 ∧ IsSquare (x.totient * y.totient) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_197 (ho : ¬ 2 ∣ 197) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 197 ∧ IsSquare (x.totient * y.totient) :=
  ⟨5, 192, by norm_num, by norm_num, by norm_num, ⟨16, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_198 (ho : ¬ 2 ∣ 198) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 198 ∧ IsSquare (x.totient * y.totient) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_199 (ho : ¬ 2 ∣ 199) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 199 ∧ IsSquare (x.totient * y.totient) :=
  ⟨2, 197, by norm_num, by norm_num, by norm_num, ⟨14, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_200 (ho : ¬ 2 ∣ 200) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 200 ∧ IsSquare (x.totient * y.totient) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_201 (ho : ¬ 2 ∣ 201) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 201 ∧ IsSquare (x.totient * y.totient) :=
  ⟨7, 194, by norm_num, by norm_num, by norm_num, ⟨24, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_202 (ho : ¬ 2 ∣ 202) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 202 ∧ IsSquare (x.totient * y.totient) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_203 (ho : ¬ 2 ∣ 203) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 203 ∧ IsSquare (x.totient * y.totient) :=
  ⟨1, 202, by norm_num, by norm_num, by norm_num, ⟨10, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_204 (ho : ¬ 2 ∣ 204) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 204 ∧ IsSquare (x.totient * y.totient) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_205 (ho : ¬ 2 ∣ 205) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 205 ∧ IsSquare (x.totient * y.totient) :=
  ⟨1, 204, by norm_num, by norm_num, by norm_num, ⟨8, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_206 (ho : ¬ 2 ∣ 206) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 206 ∧ IsSquare (x.totient * y.totient) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_207 (ho : ¬ 2 ∣ 207) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 207 ∧ IsSquare (x.totient * y.totient) :=
  ⟨5, 202, by norm_num, by norm_num, by norm_num, ⟨20, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_208 (ho : ¬ 2 ∣ 208) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 208 ∧ IsSquare (x.totient * y.totient) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_209 (ho : ¬ 2 ∣ 209) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 209 ∧ IsSquare (x.totient * y.totient) :=
  ⟨5, 204, by norm_num, by norm_num, by norm_num, ⟨16, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_210 (ho : ¬ 2 ∣ 210) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 210 ∧ IsSquare (x.totient * y.totient) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_211 (ho : ¬ 2 ∣ 211) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 211 ∧ IsSquare (x.totient * y.totient) :=
  ⟨85, 126, by norm_num, by norm_num, by norm_num, ⟨48, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_212 (ho : ¬ 2 ∣ 212) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 212 ∧ IsSquare (x.totient * y.totient) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_213 (ho : ¬ 2 ∣ 213) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 213 ∧ IsSquare (x.totient * y.totient) :=
  ⟨18, 195, by norm_num, by norm_num, by norm_num, ⟨24, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_214 (ho : ¬ 2 ∣ 214) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 214 ∧ IsSquare (x.totient * y.totient) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_215 (ho : ¬ 2 ∣ 215) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 215 ∧ IsSquare (x.totient * y.totient) :=
  ⟨7, 208, by norm_num, by norm_num, by norm_num, ⟨24, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_216 (ho : ¬ 2 ∣ 216) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 216 ∧ IsSquare (x.totient * y.totient) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_217 (ho : ¬ 2 ∣ 217) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 217 ∧ IsSquare (x.totient * y.totient) :=
  ⟨9, 208, by norm_num, by norm_num, by norm_num, ⟨24, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_218 (ho : ¬ 2 ∣ 218) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 218 ∧ IsSquare (x.totient * y.totient) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_219 (ho : ¬ 2 ∣ 219) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 219 ∧ IsSquare (x.totient * y.totient) :=
  ⟨3, 216, by norm_num, by norm_num, by norm_num, ⟨12, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_220 (ho : ¬ 2 ∣ 220) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 220 ∧ IsSquare (x.totient * y.totient) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_221 (ho : ¬ 2 ∣ 221) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 221 ∧ IsSquare (x.totient * y.totient) :=
  ⟨2, 219, by norm_num, by norm_num, by norm_num, ⟨12, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_222 (ho : ¬ 2 ∣ 222) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 222 ∧ IsSquare (x.totient * y.totient) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_223 (ho : ¬ 2 ∣ 223) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 223 ∧ IsSquare (x.totient * y.totient) :=
  ⟨13, 210, by norm_num, by norm_num, by norm_num, ⟨24, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_224 (ho : ¬ 2 ∣ 224) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 224 ∧ IsSquare (x.totient * y.totient) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_225 (ho : ¬ 2 ∣ 225) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 225 ∧ IsSquare (x.totient * y.totient) :=
  ⟨3, 222, by norm_num, by norm_num, by norm_num, ⟨12, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_226 (ho : ¬ 2 ∣ 226) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 226 ∧ IsSquare (x.totient * y.totient) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_227 (ho : ¬ 2 ∣ 227) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 227 ∧ IsSquare (x.totient * y.totient) :=
  ⟨8, 219, by norm_num, by norm_num, by norm_num, ⟨24, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_228 (ho : ¬ 2 ∣ 228) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 228 ∧ IsSquare (x.totient * y.totient) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_229 (ho : ¬ 2 ∣ 229) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 229 ∧ IsSquare (x.totient * y.totient) :=
  ⟨10, 219, by norm_num, by norm_num, by norm_num, ⟨24, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_230 (ho : ¬ 2 ∣ 230) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 230 ∧ IsSquare (x.totient * y.totient) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_231 (ho : ¬ 2 ∣ 231) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 231 ∧ IsSquare (x.totient * y.totient) :=
  ⟨3, 228, by norm_num, by norm_num, by norm_num, ⟨12, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_232 (ho : ¬ 2 ∣ 232) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 232 ∧ IsSquare (x.totient * y.totient) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_233 (ho : ¬ 2 ∣ 233) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 233 ∧ IsSquare (x.totient * y.totient) :=
  ⟨9, 224, by norm_num, by norm_num, by norm_num, ⟨24, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_234 (ho : ¬ 2 ∣ 234) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 234 ∧ IsSquare (x.totient * y.totient) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_235 (ho : ¬ 2 ∣ 235) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 235 ∧ IsSquare (x.totient * y.totient) :=
  ⟨19, 216, by norm_num, by norm_num, by norm_num, ⟨36, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_236 (ho : ¬ 2 ∣ 236) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 236 ∧ IsSquare (x.totient * y.totient) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_237 (ho : ¬ 2 ∣ 237) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 237 ∧ IsSquare (x.totient * y.totient) :=
  ⟨3, 234, by norm_num, by norm_num, by norm_num, ⟨12, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_238 (ho : ¬ 2 ∣ 238) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 238 ∧ IsSquare (x.totient * y.totient) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_239 (ho : ¬ 2 ∣ 239) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 239 ∧ IsSquare (x.totient * y.totient) :=
  ⟨21, 218, by norm_num, by norm_num, by norm_num, ⟨36, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_240 (ho : ¬ 2 ∣ 240) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 240 ∧ IsSquare (x.totient * y.totient) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_241 (ho : ¬ 2 ∣ 241) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 241 ∧ IsSquare (x.totient * y.totient) :=
  ⟨1, 240, by norm_num, by norm_num, by norm_num, ⟨8, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_242 (ho : ¬ 2 ∣ 242) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 242 ∧ IsSquare (x.totient * y.totient) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_243 (ho : ¬ 2 ∣ 243) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 243 ∧ IsSquare (x.totient * y.totient) :=
  ⟨15, 228, by norm_num, by norm_num, by norm_num, ⟨24, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_244 (ho : ¬ 2 ∣ 244) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 244 ∧ IsSquare (x.totient * y.totient) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_245 (ho : ¬ 2 ∣ 245) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 245 ∧ IsSquare (x.totient * y.totient) :=
  ⟨5, 240, by norm_num, by norm_num, by norm_num, ⟨16, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_246 (ho : ¬ 2 ∣ 246) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 246 ∧ IsSquare (x.totient * y.totient) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_247 (ho : ¬ 2 ∣ 247) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 247 ∧ IsSquare (x.totient * y.totient) :=
  ⟨4, 243, by norm_num, by norm_num, by norm_num, ⟨18, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_248 (ho : ¬ 2 ∣ 248) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 248 ∧ IsSquare (x.totient * y.totient) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_249 (ho : ¬ 2 ∣ 249) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 249 ∧ IsSquare (x.totient * y.totient) :=
  ⟨6, 243, by norm_num, by norm_num, by norm_num, ⟨18, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_250 (ho : ¬ 2 ∣ 250) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 250 ∧ IsSquare (x.totient * y.totient) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_block_101_120 (m : ℕ) (hlo : 101 ≤ m) (hhi : m ≤ 120) (ho : ¬ 2 ∣ m) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = m ∧ IsSquare (x.totient * y.totient) := by
  interval_cases m
  · exact exists_101 ho
  · exact exists_102 ho
  · exact exists_103 ho
  · exact exists_104 ho
  · exact exists_105 ho
  · exact exists_106 ho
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
private theorem exists_block_121_140 (m : ℕ) (hlo : 121 ≤ m) (hhi : m ≤ 140) (ho : ¬ 2 ∣ m) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = m ∧ IsSquare (x.totient * y.totient) := by
  interval_cases m
  · exact exists_121 ho
  · exact exists_122 ho
  · exact exists_123 ho
  · exact exists_124 ho
  · exact exists_125 ho
  · exact exists_126 ho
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
private theorem exists_block_141_160 (m : ℕ) (hlo : 141 ≤ m) (hhi : m ≤ 160) (ho : ¬ 2 ∣ m) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = m ∧ IsSquare (x.totient * y.totient) := by
  interval_cases m
  · exact exists_141 ho
  · exact exists_142 ho
  · exact exists_143 ho
  · exact exists_144 ho
  · exact exists_145 ho
  · exact exists_146 ho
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
  · exact exists_157 ho
  · exact exists_158 ho
  · exact exists_159 ho
  · exact exists_160 ho
private theorem exists_block_161_180 (m : ℕ) (hlo : 161 ≤ m) (hhi : m ≤ 180) (ho : ¬ 2 ∣ m) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = m ∧ IsSquare (x.totient * y.totient) := by
  interval_cases m
  · exact exists_161 ho
  · exact exists_162 ho
  · exact exists_163 ho
  · exact exists_164 ho
  · exact exists_165 ho
  · exact exists_166 ho
  · exact exists_167 ho
  · exact exists_168 ho
  · exact exists_169 ho
  · exact exists_170 ho
  · exact exists_171 ho
  · exact exists_172 ho
  · exact exists_173 ho
  · exact exists_174 ho
  · exact exists_175 ho
  · exact exists_176 ho
  · exact exists_177 ho
  · exact exists_178 ho
  · exact exists_179 ho
  · exact exists_180 ho
private theorem exists_block_181_200 (m : ℕ) (hlo : 181 ≤ m) (hhi : m ≤ 200) (ho : ¬ 2 ∣ m) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = m ∧ IsSquare (x.totient * y.totient) := by
  interval_cases m
  · exact exists_181 ho
  · exact exists_182 ho
  · exact exists_183 ho
  · exact exists_184 ho
  · exact exists_185 ho
  · exact exists_186 ho
  · exact exists_187 ho
  · exact exists_188 ho
  · exact exists_189 ho
  · exact exists_190 ho
  · exact exists_191 ho
  · exact exists_192 ho
  · exact exists_193 ho
  · exact exists_194 ho
  · exact exists_195 ho
  · exact exists_196 ho
  · exact exists_197 ho
  · exact exists_198 ho
  · exact exists_199 ho
  · exact exists_200 ho
private theorem exists_block_201_220 (m : ℕ) (hlo : 201 ≤ m) (hhi : m ≤ 220) (ho : ¬ 2 ∣ m) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = m ∧ IsSquare (x.totient * y.totient) := by
  interval_cases m
  · exact exists_201 ho
  · exact exists_202 ho
  · exact exists_203 ho
  · exact exists_204 ho
  · exact exists_205 ho
  · exact exists_206 ho
  · exact exists_207 ho
  · exact exists_208 ho
  · exact exists_209 ho
  · exact exists_210 ho
  · exact exists_211 ho
  · exact exists_212 ho
  · exact exists_213 ho
  · exact exists_214 ho
  · exact exists_215 ho
  · exact exists_216 ho
  · exact exists_217 ho
  · exact exists_218 ho
  · exact exists_219 ho
  · exact exists_220 ho
private theorem exists_block_221_240 (m : ℕ) (hlo : 221 ≤ m) (hhi : m ≤ 240) (ho : ¬ 2 ∣ m) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = m ∧ IsSquare (x.totient * y.totient) := by
  interval_cases m
  · exact exists_221 ho
  · exact exists_222 ho
  · exact exists_223 ho
  · exact exists_224 ho
  · exact exists_225 ho
  · exact exists_226 ho
  · exact exists_227 ho
  · exact exists_228 ho
  · exact exists_229 ho
  · exact exists_230 ho
  · exact exists_231 ho
  · exact exists_232 ho
  · exact exists_233 ho
  · exact exists_234 ho
  · exact exists_235 ho
  · exact exists_236 ho
  · exact exists_237 ho
  · exact exists_238 ho
  · exact exists_239 ho
  · exact exists_240 ho
private theorem exists_block_241_250 (m : ℕ) (hlo : 241 ≤ m) (hhi : m ≤ 250) (ho : ¬ 2 ∣ m) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = m ∧ IsSquare (x.totient * y.totient) := by
  interval_cases m
  · exact exists_241 ho
  · exact exists_242 ho
  · exact exists_243 ho
  · exact exists_244 ho
  · exact exists_245 ho
  · exact exists_246 ho
  · exact exists_247 ho
  · exact exists_248 ho
  · exact exists_249 ho
  · exact exists_250 ho

private theorem exists_of_range (m : ℕ) (hn : 100 < m) (hN : m ≤ 250) (ho : ¬ 2 ∣ m) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = m ∧ IsSquare (x.totient * y.totient) := by
  rcases Nat.lt_or_ge m 121 with h121 | h121
  · exact exists_block_101_120 m (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h121) ho
  rcases Nat.lt_or_ge m 141 with h141 | h141
  · exact exists_block_121_140 m h121 (Nat.lt_succ_iff.mp h141) ho
  rcases Nat.lt_or_ge m 161 with h161 | h161
  · exact exists_block_141_160 m h141 (Nat.lt_succ_iff.mp h161) ho
  rcases Nat.lt_or_ge m 181 with h181 | h181
  · exact exists_block_161_180 m h161 (Nat.lt_succ_iff.mp h181) ho
  rcases Nat.lt_or_ge m 201 with h201 | h201
  · exact exists_block_181_200 m h181 (Nat.lt_succ_iff.mp h201) ho
  rcases Nat.lt_or_ge m 221 with h221 | h221
  · exact exists_block_201_220 m h201 (Nat.lt_succ_iff.mp h221) ho
  rcases Nat.lt_or_ge m 241 with h241 | h241
  · exact exists_block_221_240 m h221 (Nat.lt_succ_iff.mp h241) ho
  exact exists_block_241_250 m h241 hN ho

def H1 : Prop :=
  ∀ m : ℕ, 100 < m → m ≤ 250 → ¬ 2 ∣ m →
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = m ∧ IsSquare (x.totient * y.totient)

def H2 : Prop :=
  ∀ m : ℕ, 250 < m → ¬ 2 ∣ m →
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = m ∧ IsSquare (x.totient * y.totient)

theorem H1_holds : H1 := by
  intro m hn hN ho
  exact exists_of_range m hn hN ho

theorem main : H1 → H2 → OMA.R_OeisA236998_conjecture_1_R1_H2_R2.H1 := by
  intro h1 h2 m hn ho
  rcases Nat.lt_or_ge 250 m with h | h
  · exact h2 m h ho
  · exact h1 m hn h ho

end OMA.R_OeisA236998_conjecture_1_R1_H2_R2_H1_R1
