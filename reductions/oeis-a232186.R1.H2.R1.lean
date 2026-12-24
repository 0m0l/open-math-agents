import OMAReductions.R_oeis_a232186_R1
import Mathlib

/-
  Every n with 101 ≤ n ≤ 250: n = p + q with q > 0, p prime and p^3 + nq^2 prime.
  The leftover is every n > 250.
-/

namespace OMA.R_oeis_a232186_R1_H2_R1

private theorem exists_101 : ∃ p q : ℕ, 0 < q ∧ 101 = p + q ∧ p.Prime ∧ (p ^ 3 + 101 * q ^ 2).Prime :=
  ⟨2, 99, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_102 : ∃ p q : ℕ, 0 < q ∧ 102 = p + q ∧ p.Prime ∧ (p ^ 3 + 102 * q ^ 2).Prime :=
  ⟨19, 83, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_103 : ∃ p q : ℕ, 0 < q ∧ 103 = p + q ∧ p.Prime ∧ (p ^ 3 + 103 * q ^ 2).Prime :=
  ⟨3, 100, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_104 : ∃ p q : ℕ, 0 < q ∧ 104 = p + q ∧ p.Prime ∧ (p ^ 3 + 104 * q ^ 2).Prime :=
  ⟨23, 81, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_105 : ∃ p q : ℕ, 0 < q ∧ 105 = p + q ∧ p.Prime ∧ (p ^ 3 + 105 * q ^ 2).Prime :=
  ⟨2, 103, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_106 : ∃ p q : ℕ, 0 < q ∧ 106 = p + q ∧ p.Prime ∧ (p ^ 3 + 106 * q ^ 2).Prime :=
  ⟨3, 103, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_107 : ∃ p q : ℕ, 0 < q ∧ 107 = p + q ∧ p.Prime ∧ (p ^ 3 + 107 * q ^ 2).Prime :=
  ⟨3, 104, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_108 : ∃ p q : ℕ, 0 < q ∧ 108 = p + q ∧ p.Prime ∧ (p ^ 3 + 108 * q ^ 2).Prime :=
  ⟨5, 103, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_109 : ∃ p q : ℕ, 0 < q ∧ 109 = p + q ∧ p.Prime ∧ (p ^ 3 + 109 * q ^ 2).Prime :=
  ⟨37, 72, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_110 : ∃ p q : ℕ, 0 < q ∧ 110 = p + q ∧ p.Prime ∧ (p ^ 3 + 110 * q ^ 2).Prime :=
  ⟨17, 93, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_111 : ∃ p q : ℕ, 0 < q ∧ 111 = p + q ∧ p.Prime ∧ (p ^ 3 + 111 * q ^ 2).Prime :=
  ⟨5, 106, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_112 : ∃ p q : ℕ, 0 < q ∧ 112 = p + q ∧ p.Prime ∧ (p ^ 3 + 112 * q ^ 2).Prime :=
  ⟨3, 109, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_113 : ∃ p q : ℕ, 0 < q ∧ 113 = p + q ∧ p.Prime ∧ (p ^ 3 + 113 * q ^ 2).Prime :=
  ⟨5, 108, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_114 : ∃ p q : ℕ, 0 < q ∧ 114 = p + q ∧ p.Prime ∧ (p ^ 3 + 114 * q ^ 2).Prime :=
  ⟨17, 97, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_115 : ∃ p q : ℕ, 0 < q ∧ 115 = p + q ∧ p.Prime ∧ (p ^ 3 + 115 * q ^ 2).Prime :=
  ⟨31, 84, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_116 : ∃ p q : ℕ, 0 < q ∧ 116 = p + q ∧ p.Prime ∧ (p ^ 3 + 116 * q ^ 2).Prime :=
  ⟨3, 113, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_117 : ∃ p q : ℕ, 0 < q ∧ 117 = p + q ∧ p.Prime ∧ (p ^ 3 + 117 * q ^ 2).Prime :=
  ⟨5, 112, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_118 : ∃ p q : ℕ, 0 < q ∧ 118 = p + q ∧ p.Prime ∧ (p ^ 3 + 118 * q ^ 2).Prime :=
  ⟨67, 51, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_119 : ∃ p q : ℕ, 0 < q ∧ 119 = p + q ∧ p.Prime ∧ (p ^ 3 + 119 * q ^ 2).Prime :=
  ⟨11, 108, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_120 : ∃ p q : ℕ, 0 < q ∧ 120 = p + q ∧ p.Prime ∧ (p ^ 3 + 120 * q ^ 2).Prime :=
  ⟨13, 107, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_121 : ∃ p q : ℕ, 0 < q ∧ 121 = p + q ∧ p.Prime ∧ (p ^ 3 + 121 * q ^ 2).Prime :=
  ⟨13, 108, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_122 : ∃ p q : ℕ, 0 < q ∧ 122 = p + q ∧ p.Prime ∧ (p ^ 3 + 122 * q ^ 2).Prime :=
  ⟨3, 119, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_123 : ∃ p q : ℕ, 0 < q ∧ 123 = p + q ∧ p.Prime ∧ (p ^ 3 + 123 * q ^ 2).Prime :=
  ⟨19, 104, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_124 : ∃ p q : ℕ, 0 < q ∧ 124 = p + q ∧ p.Prime ∧ (p ^ 3 + 124 * q ^ 2).Prime :=
  ⟨19, 105, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_125 : ∃ p q : ℕ, 0 < q ∧ 125 = p + q ∧ p.Prime ∧ (p ^ 3 + 125 * q ^ 2).Prime :=
  ⟨2, 123, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_126 : ∃ p q : ℕ, 0 < q ∧ 126 = p + q ∧ p.Prime ∧ (p ^ 3 + 126 * q ^ 2).Prime :=
  ⟨23, 103, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_127 : ∃ p q : ℕ, 0 < q ∧ 127 = p + q ∧ p.Prime ∧ (p ^ 3 + 127 * q ^ 2).Prime :=
  ⟨3, 124, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_128 : ∃ p q : ℕ, 0 < q ∧ 128 = p + q ∧ p.Prime ∧ (p ^ 3 + 128 * q ^ 2).Prime :=
  ⟨5, 123, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_129 : ∃ p q : ℕ, 0 < q ∧ 129 = p + q ∧ p.Prime ∧ (p ^ 3 + 129 * q ^ 2).Prime :=
  ⟨7, 122, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_130 : ∃ p q : ℕ, 0 < q ∧ 130 = p + q ∧ p.Prime ∧ (p ^ 3 + 130 * q ^ 2).Prime :=
  ⟨43, 87, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_131 : ∃ p q : ℕ, 0 < q ∧ 131 = p + q ∧ p.Prime ∧ (p ^ 3 + 131 * q ^ 2).Prime :=
  ⟨17, 114, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_132 : ∃ p q : ℕ, 0 < q ∧ 132 = p + q ∧ p.Prime ∧ (p ^ 3 + 132 * q ^ 2).Prime :=
  ⟨7, 125, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_133 : ∃ p q : ℕ, 0 < q ∧ 133 = p + q ∧ p.Prime ∧ (p ^ 3 + 133 * q ^ 2).Prime :=
  ⟨3, 130, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_134 : ∃ p q : ℕ, 0 < q ∧ 134 = p + q ∧ p.Prime ∧ (p ^ 3 + 134 * q ^ 2).Prime :=
  ⟨3, 131, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_135 : ∃ p q : ℕ, 0 < q ∧ 135 = p + q ∧ p.Prime ∧ (p ^ 3 + 135 * q ^ 2).Prime :=
  ⟨7, 128, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_136 : ∃ p q : ℕ, 0 < q ∧ 136 = p + q ∧ p.Prime ∧ (p ^ 3 + 136 * q ^ 2).Prime :=
  ⟨7, 129, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_137 : ∃ p q : ℕ, 0 < q ∧ 137 = p + q ∧ p.Prime ∧ (p ^ 3 + 137 * q ^ 2).Prime :=
  ⟨41, 96, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_138 : ∃ p q : ℕ, 0 < q ∧ 138 = p + q ∧ p.Prime ∧ (p ^ 3 + 138 * q ^ 2).Prime :=
  ⟨5, 133, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_139 : ∃ p q : ℕ, 0 < q ∧ 139 = p + q ∧ p.Prime ∧ (p ^ 3 + 139 * q ^ 2).Prime :=
  ⟨43, 96, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_140 : ∃ p q : ℕ, 0 < q ∧ 140 = p + q ∧ p.Prime ∧ (p ^ 3 + 140 * q ^ 2).Prime :=
  ⟨29, 111, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_141 : ∃ p q : ℕ, 0 < q ∧ 141 = p + q ∧ p.Prime ∧ (p ^ 3 + 141 * q ^ 2).Prime :=
  ⟨2, 139, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_142 : ∃ p q : ℕ, 0 < q ∧ 142 = p + q ∧ p.Prime ∧ (p ^ 3 + 142 * q ^ 2).Prime :=
  ⟨7, 135, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_143 : ∃ p q : ℕ, 0 < q ∧ 143 = p + q ∧ p.Prime ∧ (p ^ 3 + 143 * q ^ 2).Prime :=
  ⟨2, 141, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_144 : ∃ p q : ℕ, 0 < q ∧ 144 = p + q ∧ p.Prime ∧ (p ^ 3 + 144 * q ^ 2).Prime :=
  ⟨5, 139, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_145 : ∃ p q : ℕ, 0 < q ∧ 145 = p + q ∧ p.Prime ∧ (p ^ 3 + 145 * q ^ 2).Prime :=
  ⟨3, 142, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_146 : ∃ p q : ℕ, 0 < q ∧ 146 = p + q ∧ p.Prime ∧ (p ^ 3 + 146 * q ^ 2).Prime :=
  ⟨41, 105, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_147 : ∃ p q : ℕ, 0 < q ∧ 147 = p + q ∧ p.Prime ∧ (p ^ 3 + 147 * q ^ 2).Prime :=
  ⟨5, 142, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_148 : ∃ p q : ℕ, 0 < q ∧ 148 = p + q ∧ p.Prime ∧ (p ^ 3 + 148 * q ^ 2).Prime :=
  ⟨3, 145, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_149 : ∃ p q : ℕ, 0 < q ∧ 149 = p + q ∧ p.Prime ∧ (p ^ 3 + 149 * q ^ 2).Prime :=
  ⟨3, 146, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_150 : ∃ p q : ℕ, 0 < q ∧ 150 = p + q ∧ p.Prime ∧ (p ^ 3 + 150 * q ^ 2).Prime :=
  ⟨13, 137, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_151 : ∃ p q : ℕ, 0 < q ∧ 151 = p + q ∧ p.Prime ∧ (p ^ 3 + 151 * q ^ 2).Prime :=
  ⟨13, 138, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_152 : ∃ p q : ℕ, 0 < q ∧ 152 = p + q ∧ p.Prime ∧ (p ^ 3 + 152 * q ^ 2).Prime :=
  ⟨5, 147, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_153 : ∃ p q : ℕ, 0 < q ∧ 153 = p + q ∧ p.Prime ∧ (p ^ 3 + 153 * q ^ 2).Prime :=
  ⟨11, 142, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_154 : ∃ p q : ℕ, 0 < q ∧ 154 = p + q ∧ p.Prime ∧ (p ^ 3 + 154 * q ^ 2).Prime :=
  ⟨19, 135, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_155 : ∃ p q : ℕ, 0 < q ∧ 155 = p + q ∧ p.Prime ∧ (p ^ 3 + 155 * q ^ 2).Prime :=
  ⟨2, 153, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_156 : ∃ p q : ℕ, 0 < q ∧ 156 = p + q ∧ p.Prime ∧ (p ^ 3 + 156 * q ^ 2).Prime :=
  ⟨17, 139, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_157 : ∃ p q : ℕ, 0 < q ∧ 157 = p + q ∧ p.Prime ∧ (p ^ 3 + 157 * q ^ 2).Prime :=
  ⟨3, 154, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_158 : ∃ p q : ℕ, 0 < q ∧ 158 = p + q ∧ p.Prime ∧ (p ^ 3 + 158 * q ^ 2).Prime :=
  ⟨3, 155, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_159 : ∃ p q : ℕ, 0 < q ∧ 159 = p + q ∧ p.Prime ∧ (p ^ 3 + 159 * q ^ 2).Prime :=
  ⟨2, 157, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_160 : ∃ p q : ℕ, 0 < q ∧ 160 = p + q ∧ p.Prime ∧ (p ^ 3 + 160 * q ^ 2).Prime :=
  ⟨7, 153, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_161 : ∃ p q : ℕ, 0 < q ∧ 161 = p + q ∧ p.Prime ∧ (p ^ 3 + 161 * q ^ 2).Prime :=
  ⟨3, 158, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_162 : ∃ p q : ℕ, 0 < q ∧ 162 = p + q ∧ p.Prime ∧ (p ^ 3 + 162 * q ^ 2).Prime :=
  ⟨5, 157, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_163 : ∃ p q : ℕ, 0 < q ∧ 163 = p + q ∧ p.Prime ∧ (p ^ 3 + 163 * q ^ 2).Prime :=
  ⟨7, 156, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_164 : ∃ p q : ℕ, 0 < q ∧ 164 = p + q ∧ p.Prime ∧ (p ^ 3 + 164 * q ^ 2).Prime :=
  ⟨23, 141, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_165 : ∃ p q : ℕ, 0 < q ∧ 165 = p + q ∧ p.Prime ∧ (p ^ 3 + 165 * q ^ 2).Prime :=
  ⟨43, 122, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_166 : ∃ p q : ℕ, 0 < q ∧ 166 = p + q ∧ p.Prime ∧ (p ^ 3 + 166 * q ^ 2).Prime :=
  ⟨3, 163, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_167 : ∃ p q : ℕ, 0 < q ∧ 167 = p + q ∧ p.Prime ∧ (p ^ 3 + 167 * q ^ 2).Prime :=
  ⟨3, 164, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_168 : ∃ p q : ℕ, 0 < q ∧ 168 = p + q ∧ p.Prime ∧ (p ^ 3 + 168 * q ^ 2).Prime :=
  ⟨11, 157, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_169 : ∃ p q : ℕ, 0 < q ∧ 169 = p + q ∧ p.Prime ∧ (p ^ 3 + 169 * q ^ 2).Prime :=
  ⟨37, 132, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_170 : ∃ p q : ℕ, 0 < q ∧ 170 = p + q ∧ p.Prime ∧ (p ^ 3 + 170 * q ^ 2).Prime :=
  ⟨47, 123, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_171 : ∃ p q : ℕ, 0 < q ∧ 171 = p + q ∧ p.Prime ∧ (p ^ 3 + 171 * q ^ 2).Prime :=
  ⟨2, 169, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_172 : ∃ p q : ℕ, 0 < q ∧ 172 = p + q ∧ p.Prime ∧ (p ^ 3 + 172 * q ^ 2).Prime :=
  ⟨19, 153, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_173 : ∃ p q : ℕ, 0 < q ∧ 173 = p + q ∧ p.Prime ∧ (p ^ 3 + 173 * q ^ 2).Prime :=
  ⟨3, 170, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_174 : ∃ p q : ℕ, 0 < q ∧ 174 = p + q ∧ p.Prime ∧ (p ^ 3 + 174 * q ^ 2).Prime :=
  ⟨13, 161, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_175 : ∃ p q : ℕ, 0 < q ∧ 175 = p + q ∧ p.Prime ∧ (p ^ 3 + 175 * q ^ 2).Prime :=
  ⟨13, 162, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_176 : ∃ p q : ℕ, 0 < q ∧ 176 = p + q ∧ p.Prime ∧ (p ^ 3 + 176 * q ^ 2).Prime :=
  ⟨17, 159, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_177 : ∃ p q : ℕ, 0 < q ∧ 177 = p + q ∧ p.Prime ∧ (p ^ 3 + 177 * q ^ 2).Prime :=
  ⟨2, 175, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_178 : ∃ p q : ℕ, 0 < q ∧ 178 = p + q ∧ p.Prime ∧ (p ^ 3 + 178 * q ^ 2).Prime :=
  ⟨37, 141, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_179 : ∃ p q : ℕ, 0 < q ∧ 179 = p + q ∧ p.Prime ∧ (p ^ 3 + 179 * q ^ 2).Prime :=
  ⟨23, 156, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_180 : ∃ p q : ℕ, 0 < q ∧ 180 = p + q ∧ p.Prime ∧ (p ^ 3 + 180 * q ^ 2).Prime :=
  ⟨37, 143, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_181 : ∃ p q : ℕ, 0 < q ∧ 181 = p + q ∧ p.Prime ∧ (p ^ 3 + 181 * q ^ 2).Prime :=
  ⟨13, 168, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_182 : ∃ p q : ℕ, 0 < q ∧ 182 = p + q ∧ p.Prime ∧ (p ^ 3 + 182 * q ^ 2).Prime :=
  ⟨5, 177, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_183 : ∃ p q : ℕ, 0 < q ∧ 183 = p + q ∧ p.Prime ∧ (p ^ 3 + 183 * q ^ 2).Prime :=
  ⟨7, 176, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_184 : ∃ p q : ℕ, 0 < q ∧ 184 = p + q ∧ p.Prime ∧ (p ^ 3 + 184 * q ^ 2).Prime :=
  ⟨3, 181, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_185 : ∃ p q : ℕ, 0 < q ∧ 185 = p + q ∧ p.Prime ∧ (p ^ 3 + 185 * q ^ 2).Prime :=
  ⟨3, 182, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_186 : ∃ p q : ℕ, 0 < q ∧ 186 = p + q ∧ p.Prime ∧ (p ^ 3 + 186 * q ^ 2).Prime :=
  ⟨5, 181, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_187 : ∃ p q : ℕ, 0 < q ∧ 187 = p + q ∧ p.Prime ∧ (p ^ 3 + 187 * q ^ 2).Prime :=
  ⟨67, 120, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_188 : ∃ p q : ℕ, 0 < q ∧ 188 = p + q ∧ p.Prime ∧ (p ^ 3 + 188 * q ^ 2).Prime :=
  ⟨23, 165, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_189 : ∃ p q : ℕ, 0 < q ∧ 189 = p + q ∧ p.Prime ∧ (p ^ 3 + 189 * q ^ 2).Prime :=
  ⟨2, 187, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_190 : ∃ p q : ℕ, 0 < q ∧ 190 = p + q ∧ p.Prime ∧ (p ^ 3 + 190 * q ^ 2).Prime :=
  ⟨31, 159, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_191 : ∃ p q : ℕ, 0 < q ∧ 191 = p + q ∧ p.Prime ∧ (p ^ 3 + 191 * q ^ 2).Prime :=
  ⟨2, 189, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_192 : ∃ p q : ℕ, 0 < q ∧ 192 = p + q ∧ p.Prime ∧ (p ^ 3 + 192 * q ^ 2).Prime :=
  ⟨5, 187, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_193 : ∃ p q : ℕ, 0 < q ∧ 193 = p + q ∧ p.Prime ∧ (p ^ 3 + 193 * q ^ 2).Prime :=
  ⟨19, 174, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_194 : ∃ p q : ℕ, 0 < q ∧ 194 = p + q ∧ p.Prime ∧ (p ^ 3 + 194 * q ^ 2).Prime :=
  ⟨11, 183, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_195 : ∃ p q : ℕ, 0 < q ∧ 195 = p + q ∧ p.Prime ∧ (p ^ 3 + 195 * q ^ 2).Prime :=
  ⟨2, 193, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_196 : ∃ p q : ℕ, 0 < q ∧ 196 = p + q ∧ p.Prime ∧ (p ^ 3 + 196 * q ^ 2).Prime :=
  ⟨3, 193, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_197 : ∃ p q : ℕ, 0 < q ∧ 197 = p + q ∧ p.Prime ∧ (p ^ 3 + 197 * q ^ 2).Prime :=
  ⟨11, 186, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_198 : ∃ p q : ℕ, 0 < q ∧ 198 = p + q ∧ p.Prime ∧ (p ^ 3 + 198 * q ^ 2).Prime :=
  ⟨29, 169, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_199 : ∃ p q : ℕ, 0 < q ∧ 199 = p + q ∧ p.Prime ∧ (p ^ 3 + 199 * q ^ 2).Prime :=
  ⟨7, 192, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_200 : ∃ p q : ℕ, 0 < q ∧ 200 = p + q ∧ p.Prime ∧ (p ^ 3 + 200 * q ^ 2).Prime :=
  ⟨3, 197, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_201 : ∃ p q : ℕ, 0 < q ∧ 201 = p + q ∧ p.Prime ∧ (p ^ 3 + 201 * q ^ 2).Prime :=
  ⟨11, 190, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_202 : ∃ p q : ℕ, 0 < q ∧ 202 = p + q ∧ p.Prime ∧ (p ^ 3 + 202 * q ^ 2).Prime :=
  ⟨73, 129, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_203 : ∃ p q : ℕ, 0 < q ∧ 203 = p + q ∧ p.Prime ∧ (p ^ 3 + 203 * q ^ 2).Prime :=
  ⟨3, 200, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_204 : ∃ p q : ℕ, 0 < q ∧ 204 = p + q ∧ p.Prime ∧ (p ^ 3 + 204 * q ^ 2).Prime :=
  ⟨41, 163, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_205 : ∃ p q : ℕ, 0 < q ∧ 205 = p + q ∧ p.Prime ∧ (p ^ 3 + 205 * q ^ 2).Prime :=
  ⟨7, 198, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_206 : ∃ p q : ℕ, 0 < q ∧ 206 = p + q ∧ p.Prime ∧ (p ^ 3 + 206 * q ^ 2).Prime :=
  ⟨5, 201, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_207 : ∃ p q : ℕ, 0 < q ∧ 207 = p + q ∧ p.Prime ∧ (p ^ 3 + 207 * q ^ 2).Prime :=
  ⟨53, 154, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_208 : ∃ p q : ℕ, 0 < q ∧ 208 = p + q ∧ p.Prime ∧ (p ^ 3 + 208 * q ^ 2).Prime :=
  ⟨31, 177, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_209 : ∃ p q : ℕ, 0 < q ∧ 209 = p + q ∧ p.Prime ∧ (p ^ 3 + 209 * q ^ 2).Prime :=
  ⟨2, 207, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_210 : ∃ p q : ℕ, 0 < q ∧ 210 = p + q ∧ p.Prime ∧ (p ^ 3 + 210 * q ^ 2).Prime :=
  ⟨23, 187, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_211 : ∃ p q : ℕ, 0 < q ∧ 211 = p + q ∧ p.Prime ∧ (p ^ 3 + 211 * q ^ 2).Prime :=
  ⟨7, 204, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_212 : ∃ p q : ℕ, 0 < q ∧ 212 = p + q ∧ p.Prime ∧ (p ^ 3 + 212 * q ^ 2).Prime :=
  ⟨3, 209, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_213 : ∃ p q : ℕ, 0 < q ∧ 213 = p + q ∧ p.Prime ∧ (p ^ 3 + 213 * q ^ 2).Prime :=
  ⟨2, 211, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_214 : ∃ p q : ℕ, 0 < q ∧ 214 = p + q ∧ p.Prime ∧ (p ^ 3 + 214 * q ^ 2).Prime :=
  ⟨151, 63, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_215 : ∃ p q : ℕ, 0 < q ∧ 215 = p + q ∧ p.Prime ∧ (p ^ 3 + 215 * q ^ 2).Prime :=
  ⟨2, 213, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_216 : ∃ p q : ℕ, 0 < q ∧ 216 = p + q ∧ p.Prime ∧ (p ^ 3 + 216 * q ^ 2).Prime :=
  ⟨19, 197, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_217 : ∃ p q : ℕ, 0 < q ∧ 217 = p + q ∧ p.Prime ∧ (p ^ 3 + 217 * q ^ 2).Prime :=
  ⟨43, 174, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_218 : ∃ p q : ℕ, 0 < q ∧ 218 = p + q ∧ p.Prime ∧ (p ^ 3 + 218 * q ^ 2).Prime :=
  ⟨29, 189, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_219 : ∃ p q : ℕ, 0 < q ∧ 219 = p + q ∧ p.Prime ∧ (p ^ 3 + 219 * q ^ 2).Prime :=
  ⟨7, 212, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_220 : ∃ p q : ℕ, 0 < q ∧ 220 = p + q ∧ p.Prime ∧ (p ^ 3 + 220 * q ^ 2).Prime :=
  ⟨31, 189, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_221 : ∃ p q : ℕ, 0 < q ∧ 221 = p + q ∧ p.Prime ∧ (p ^ 3 + 221 * q ^ 2).Prime :=
  ⟨5, 216, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_222 : ∃ p q : ℕ, 0 < q ∧ 222 = p + q ∧ p.Prime ∧ (p ^ 3 + 222 * q ^ 2).Prime :=
  ⟨17, 205, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_223 : ∃ p q : ℕ, 0 < q ∧ 223 = p + q ∧ p.Prime ∧ (p ^ 3 + 223 * q ^ 2).Prime :=
  ⟨3, 220, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_224 : ∃ p q : ℕ, 0 < q ∧ 224 = p + q ∧ p.Prime ∧ (p ^ 3 + 224 * q ^ 2).Prime :=
  ⟨5, 219, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_225 : ∃ p q : ℕ, 0 < q ∧ 225 = p + q ∧ p.Prime ∧ (p ^ 3 + 225 * q ^ 2).Prime :=
  ⟨2, 223, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_226 : ∃ p q : ℕ, 0 < q ∧ 226 = p + q ∧ p.Prime ∧ (p ^ 3 + 226 * q ^ 2).Prime :=
  ⟨67, 159, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_227 : ∃ p q : ℕ, 0 < q ∧ 227 = p + q ∧ p.Prime ∧ (p ^ 3 + 227 * q ^ 2).Prime :=
  ⟨3, 224, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_228 : ∃ p q : ℕ, 0 < q ∧ 228 = p + q ∧ p.Prime ∧ (p ^ 3 + 228 * q ^ 2).Prime :=
  ⟨13, 215, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_229 : ∃ p q : ℕ, 0 < q ∧ 229 = p + q ∧ p.Prime ∧ (p ^ 3 + 229 * q ^ 2).Prime :=
  ⟨3, 226, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_230 : ∃ p q : ℕ, 0 < q ∧ 230 = p + q ∧ p.Prime ∧ (p ^ 3 + 230 * q ^ 2).Prime :=
  ⟨71, 159, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_231 : ∃ p q : ℕ, 0 < q ∧ 231 = p + q ∧ p.Prime ∧ (p ^ 3 + 231 * q ^ 2).Prime :=
  ⟨19, 212, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_232 : ∃ p q : ℕ, 0 < q ∧ 232 = p + q ∧ p.Prime ∧ (p ^ 3 + 232 * q ^ 2).Prime :=
  ⟨13, 219, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_233 : ∃ p q : ℕ, 0 < q ∧ 233 = p + q ∧ p.Prime ∧ (p ^ 3 + 233 * q ^ 2).Prime :=
  ⟨2, 231, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_234 : ∃ p q : ℕ, 0 < q ∧ 234 = p + q ∧ p.Prime ∧ (p ^ 3 + 234 * q ^ 2).Prime :=
  ⟨11, 223, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_235 : ∃ p q : ℕ, 0 < q ∧ 235 = p + q ∧ p.Prime ∧ (p ^ 3 + 235 * q ^ 2).Prime :=
  ⟨7, 228, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_236 : ∃ p q : ℕ, 0 < q ∧ 236 = p + q ∧ p.Prime ∧ (p ^ 3 + 236 * q ^ 2).Prime :=
  ⟨11, 225, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_237 : ∃ p q : ℕ, 0 < q ∧ 237 = p + q ∧ p.Prime ∧ (p ^ 3 + 237 * q ^ 2).Prime :=
  ⟨2, 235, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_238 : ∃ p q : ℕ, 0 < q ∧ 238 = p + q ∧ p.Prime ∧ (p ^ 3 + 238 * q ^ 2).Prime :=
  ⟨13, 225, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_239 : ∃ p q : ℕ, 0 < q ∧ 239 = p + q ∧ p.Prime ∧ (p ^ 3 + 239 * q ^ 2).Prime :=
  ⟨3, 236, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_240 : ∃ p q : ℕ, 0 < q ∧ 240 = p + q ∧ p.Prime ∧ (p ^ 3 + 240 * q ^ 2).Prime :=
  ⟨13, 227, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_241 : ∃ p q : ℕ, 0 < q ∧ 241 = p + q ∧ p.Prime ∧ (p ^ 3 + 241 * q ^ 2).Prime :=
  ⟨73, 168, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_242 : ∃ p q : ℕ, 0 < q ∧ 242 = p + q ∧ p.Prime ∧ (p ^ 3 + 242 * q ^ 2).Prime :=
  ⟨3, 239, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_243 : ∃ p q : ℕ, 0 < q ∧ 243 = p + q ∧ p.Prime ∧ (p ^ 3 + 243 * q ^ 2).Prime :=
  ⟨5, 238, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_244 : ∃ p q : ℕ, 0 < q ∧ 244 = p + q ∧ p.Prime ∧ (p ^ 3 + 244 * q ^ 2).Prime :=
  ⟨67, 177, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_245 : ∃ p q : ℕ, 0 < q ∧ 245 = p + q ∧ p.Prime ∧ (p ^ 3 + 245 * q ^ 2).Prime :=
  ⟨11, 234, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_246 : ∃ p q : ℕ, 0 < q ∧ 246 = p + q ∧ p.Prime ∧ (p ^ 3 + 246 * q ^ 2).Prime :=
  ⟨5, 241, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_247 : ∃ p q : ℕ, 0 < q ∧ 247 = p + q ∧ p.Prime ∧ (p ^ 3 + 247 * q ^ 2).Prime :=
  ⟨3, 244, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_248 : ∃ p q : ℕ, 0 < q ∧ 248 = p + q ∧ p.Prime ∧ (p ^ 3 + 248 * q ^ 2).Prime :=
  ⟨3, 245, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_249 : ∃ p q : ℕ, 0 < q ∧ 249 = p + q ∧ p.Prime ∧ (p ^ 3 + 249 * q ^ 2).Prime :=
  ⟨2, 247, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_250 : ∃ p q : ℕ, 0 < q ∧ 250 = p + q ∧ p.Prime ∧ (p ^ 3 + 250 * q ^ 2).Prime :=
  ⟨13, 237, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_101_120 (n : ℕ) (hlo : 101 ≤ n) (hhi : n ≤ 120) :
    ∃ p q : ℕ, 0 < q ∧ n = p + q ∧ p.Prime ∧ (p ^ 3 + n * q ^ 2).Prime := by
  interval_cases n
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
private theorem exists_block_121_140 (n : ℕ) (hlo : 121 ≤ n) (hhi : n ≤ 140) :
    ∃ p q : ℕ, 0 < q ∧ n = p + q ∧ p.Prime ∧ (p ^ 3 + n * q ^ 2).Prime := by
  interval_cases n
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
private theorem exists_block_141_160 (n : ℕ) (hlo : 141 ≤ n) (hhi : n ≤ 160) :
    ∃ p q : ℕ, 0 < q ∧ n = p + q ∧ p.Prime ∧ (p ^ 3 + n * q ^ 2).Prime := by
  interval_cases n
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
private theorem exists_block_161_180 (n : ℕ) (hlo : 161 ≤ n) (hhi : n ≤ 180) :
    ∃ p q : ℕ, 0 < q ∧ n = p + q ∧ p.Prime ∧ (p ^ 3 + n * q ^ 2).Prime := by
  interval_cases n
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
private theorem exists_block_181_200 (n : ℕ) (hlo : 181 ≤ n) (hhi : n ≤ 200) :
    ∃ p q : ℕ, 0 < q ∧ n = p + q ∧ p.Prime ∧ (p ^ 3 + n * q ^ 2).Prime := by
  interval_cases n
  · exact exists_181
  · exact exists_182
  · exact exists_183
  · exact exists_184
  · exact exists_185
  · exact exists_186
  · exact exists_187
  · exact exists_188
  · exact exists_189
  · exact exists_190
  · exact exists_191
  · exact exists_192
  · exact exists_193
  · exact exists_194
  · exact exists_195
  · exact exists_196
  · exact exists_197
  · exact exists_198
  · exact exists_199
  · exact exists_200
private theorem exists_block_201_220 (n : ℕ) (hlo : 201 ≤ n) (hhi : n ≤ 220) :
    ∃ p q : ℕ, 0 < q ∧ n = p + q ∧ p.Prime ∧ (p ^ 3 + n * q ^ 2).Prime := by
  interval_cases n
  · exact exists_201
  · exact exists_202
  · exact exists_203
  · exact exists_204
  · exact exists_205
  · exact exists_206
  · exact exists_207
  · exact exists_208
  · exact exists_209
  · exact exists_210
  · exact exists_211
  · exact exists_212
  · exact exists_213
  · exact exists_214
  · exact exists_215
  · exact exists_216
  · exact exists_217
  · exact exists_218
  · exact exists_219
  · exact exists_220
private theorem exists_block_221_240 (n : ℕ) (hlo : 221 ≤ n) (hhi : n ≤ 240) :
    ∃ p q : ℕ, 0 < q ∧ n = p + q ∧ p.Prime ∧ (p ^ 3 + n * q ^ 2).Prime := by
  interval_cases n
  · exact exists_221
  · exact exists_222
  · exact exists_223
  · exact exists_224
  · exact exists_225
  · exact exists_226
  · exact exists_227
  · exact exists_228
  · exact exists_229
  · exact exists_230
  · exact exists_231
  · exact exists_232
  · exact exists_233
  · exact exists_234
  · exact exists_235
  · exact exists_236
  · exact exists_237
  · exact exists_238
  · exact exists_239
  · exact exists_240
private theorem exists_block_241_250 (n : ℕ) (hlo : 241 ≤ n) (hhi : n ≤ 250) :
    ∃ p q : ℕ, 0 < q ∧ n = p + q ∧ p.Prime ∧ (p ^ 3 + n * q ^ 2).Prime := by
  interval_cases n
  · exact exists_241
  · exact exists_242
  · exact exists_243
  · exact exists_244
  · exact exists_245
  · exact exists_246
  · exact exists_247
  · exact exists_248
  · exact exists_249
  · exact exists_250

private theorem exists_of_range (n : ℕ) (hn : 100 < n) (hN : n ≤ 250) :
    ∃ p q : ℕ, 0 < q ∧ n = p + q ∧ p.Prime ∧ (p ^ 3 + n * q ^ 2).Prime := by
  rcases Nat.lt_or_ge n 121 with h121 | h121
  · exact exists_block_101_120 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h121)
  rcases Nat.lt_or_ge n 141 with h141 | h141
  · exact exists_block_121_140 n h121 (Nat.lt_succ_iff.mp h141)
  rcases Nat.lt_or_ge n 161 with h161 | h161
  · exact exists_block_141_160 n h141 (Nat.lt_succ_iff.mp h161)
  rcases Nat.lt_or_ge n 181 with h181 | h181
  · exact exists_block_161_180 n h161 (Nat.lt_succ_iff.mp h181)
  rcases Nat.lt_or_ge n 201 with h201 | h201
  · exact exists_block_181_200 n h181 (Nat.lt_succ_iff.mp h201)
  rcases Nat.lt_or_ge n 221 with h221 | h221
  · exact exists_block_201_220 n h201 (Nat.lt_succ_iff.mp h221)
  rcases Nat.lt_or_ge n 241 with h241 | h241
  · exact exists_block_221_240 n h221 (Nat.lt_succ_iff.mp h241)
  exact exists_block_241_250 n h241 hN

def H1 : Prop :=
  ∀ n : ℕ, 100 < n → n ≤ 250 → ∃ p q : ℕ, 0 < q ∧ n = p + q ∧ p.Prime ∧ (p ^ 3 + n * q ^ 2).Prime

def H2 : Prop :=
  ∀ n : ℕ, 250 < n → ∃ p q : ℕ, 0 < q ∧ n = p + q ∧ p.Prime ∧ (p ^ 3 + n * q ^ 2).Prime

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a232186_R1.H2 := by
  intro h1 h2 n hl
  rcases Nat.lt_or_ge 250 n with h | h
  · exact h2 n h
  · exact h1 n hl h

end OMA.R_oeis_a232186_R1_H2_R1
