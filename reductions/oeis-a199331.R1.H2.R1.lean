import OMAReductions.R_oeis_a199331_R1
import Mathlib

/-
  Every n with 100 < n ≤ 300 is the sum of two semiprimes.
  The leftover is every n > 300.
-/

namespace OMA.R_oeis_a199331_R1_H2_R1

open OMA.S_oeis_a199331

private theorem exists_101 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 101 :=
  ⟨6, 95, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨5, 19, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_102 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 102 :=
  ⟨9, 93, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨3, 31, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_103 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 103 :=
  ⟨9, 94, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨2, 47, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_104 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 104 :=
  ⟨9, 95, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨5, 19, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_105 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 105 :=
  ⟨10, 95, ⟨2, 5, by norm_num, by norm_num, by norm_num⟩, ⟨5, 19, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_106 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 106 :=
  ⟨15, 91, ⟨3, 5, by norm_num, by norm_num, by norm_num⟩, ⟨7, 13, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_107 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 107 :=
  ⟨14, 93, ⟨2, 7, by norm_num, by norm_num, by norm_num⟩, ⟨3, 31, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_108 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 108 :=
  ⟨14, 94, ⟨2, 7, by norm_num, by norm_num, by norm_num⟩, ⟨2, 47, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_109 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 109 :=
  ⟨14, 95, ⟨2, 7, by norm_num, by norm_num, by norm_num⟩, ⟨5, 19, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_110 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 110 :=
  ⟨4, 106, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨2, 53, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_111 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 111 :=
  ⟨25, 86, ⟨5, 5, by norm_num, by norm_num, by norm_num⟩, ⟨2, 43, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_112 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 112 :=
  ⟨6, 106, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨2, 53, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_113 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 113 :=
  ⟨22, 91, ⟨2, 11, by norm_num, by norm_num, by norm_num⟩, ⟨7, 13, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_114 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 114 :=
  ⟨21, 93, ⟨3, 7, by norm_num, by norm_num, by norm_num⟩, ⟨3, 31, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_115 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 115 :=
  ⟨4, 111, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨3, 37, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_116 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 116 :=
  ⟨10, 106, ⟨2, 5, by norm_num, by norm_num, by norm_num⟩, ⟨2, 53, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_117 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 117 :=
  ⟨6, 111, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨3, 37, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_118 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 118 :=
  ⟨25, 93, ⟨5, 5, by norm_num, by norm_num, by norm_num⟩, ⟨3, 31, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_119 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 119 :=
  ⟨4, 115, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨5, 23, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_120 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 120 :=
  ⟨9, 111, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨3, 37, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_121 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 121 :=
  ⟨6, 115, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨5, 23, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_122 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 122 :=
  ⟨4, 118, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨2, 59, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_123 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 123 :=
  ⟨4, 119, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨7, 17, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_124 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 124 :=
  ⟨6, 118, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨2, 59, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_125 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 125 :=
  ⟨4, 121, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨11, 11, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_126 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 126 :=
  ⟨4, 122, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨2, 61, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_127 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 127 :=
  ⟨4, 123, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨3, 41, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_128 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 128 :=
  ⟨6, 122, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨2, 61, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_129 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 129 :=
  ⟨6, 123, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨3, 41, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_130 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 130 :=
  ⟨9, 121, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨11, 11, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_131 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 131 :=
  ⟨9, 122, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨2, 61, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_132 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 132 :=
  ⟨9, 123, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨3, 41, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_133 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 133 :=
  ⟨4, 129, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨3, 43, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_134 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 134 :=
  ⟨15, 119, ⟨3, 5, by norm_num, by norm_num, by norm_num⟩, ⟨7, 17, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_135 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 135 :=
  ⟨6, 129, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨3, 43, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_136 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 136 :=
  ⟨14, 122, ⟨2, 7, by norm_num, by norm_num, by norm_num⟩, ⟨2, 61, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_137 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 137 :=
  ⟨4, 133, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨7, 19, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_138 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 138 :=
  ⟨4, 134, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨2, 67, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_139 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 139 :=
  ⟨6, 133, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨7, 19, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_140 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 140 :=
  ⟨6, 134, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨2, 67, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_141 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 141 :=
  ⟨22, 119, ⟨2, 11, by norm_num, by norm_num, by norm_num⟩, ⟨7, 17, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_142 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 142 :=
  ⟨9, 133, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨7, 19, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_143 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 143 :=
  ⟨9, 134, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨2, 67, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_144 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 144 :=
  ⟨10, 134, ⟨2, 5, by norm_num, by norm_num, by norm_num⟩, ⟨2, 67, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_145 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 145 :=
  ⟨4, 141, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨3, 47, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_146 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 146 :=
  ⟨4, 142, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨2, 71, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_147 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 147 :=
  ⟨4, 143, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨11, 13, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_148 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 148 :=
  ⟨6, 142, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨2, 71, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_149 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 149 :=
  ⟨4, 145, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨5, 29, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_150 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 150 :=
  ⟨4, 146, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨2, 73, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_151 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 151 :=
  ⟨6, 145, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨5, 29, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_152 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 152 :=
  ⟨6, 146, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨2, 73, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_153 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 153 :=
  ⟨10, 143, ⟨2, 5, by norm_num, by norm_num, by norm_num⟩, ⟨11, 13, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_154 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 154 :=
  ⟨9, 145, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨5, 29, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_155 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 155 :=
  ⟨9, 146, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨2, 73, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_156 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 156 :=
  ⟨10, 146, ⟨2, 5, by norm_num, by norm_num, by norm_num⟩, ⟨2, 73, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_157 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 157 :=
  ⟨14, 143, ⟨2, 7, by norm_num, by norm_num, by norm_num⟩, ⟨11, 13, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_158 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 158 :=
  ⟨15, 143, ⟨3, 5, by norm_num, by norm_num, by norm_num⟩, ⟨11, 13, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_159 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 159 :=
  ⟨4, 155, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨5, 31, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_160 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 160 :=
  ⟨14, 146, ⟨2, 7, by norm_num, by norm_num, by norm_num⟩, ⟨2, 73, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_161 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 161 :=
  ⟨6, 155, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨5, 31, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_162 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 162 :=
  ⟨4, 158, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨2, 79, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_163 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 163 :=
  ⟨4, 159, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨3, 53, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_164 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 164 :=
  ⟨6, 158, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨2, 79, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_165 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 165 :=
  ⟨4, 161, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨7, 23, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_166 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 166 :=
  ⟨21, 145, ⟨3, 7, by norm_num, by norm_num, by norm_num⟩, ⟨5, 29, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_167 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 167 :=
  ⟨6, 161, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨7, 23, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_168 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 168 :=
  ⟨9, 159, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨3, 53, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_169 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 169 :=
  ⟨10, 159, ⟨2, 5, by norm_num, by norm_num, by norm_num⟩, ⟨3, 53, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_170 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 170 :=
  ⟨4, 166, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨2, 83, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_171 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 171 :=
  ⟨10, 161, ⟨2, 5, by norm_num, by norm_num, by norm_num⟩, ⟨7, 23, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_172 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 172 :=
  ⟨6, 166, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨2, 83, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_173 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 173 :=
  ⟨4, 169, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨13, 13, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_174 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 174 :=
  ⟨15, 159, ⟨3, 5, by norm_num, by norm_num, by norm_num⟩, ⟨3, 53, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_175 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 175 :=
  ⟨6, 169, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨13, 13, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_176 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 176 :=
  ⟨10, 166, ⟨2, 5, by norm_num, by norm_num, by norm_num⟩, ⟨2, 83, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_177 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 177 :=
  ⟨22, 155, ⟨2, 11, by norm_num, by norm_num, by norm_num⟩, ⟨5, 31, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_178 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 178 :=
  ⟨9, 169, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨13, 13, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_179 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 179 :=
  ⟨10, 169, ⟨2, 5, by norm_num, by norm_num, by norm_num⟩, ⟨13, 13, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_180 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 180 :=
  ⟨14, 166, ⟨2, 7, by norm_num, by norm_num, by norm_num⟩, ⟨2, 83, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_181 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 181 :=
  ⟨4, 177, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨3, 59, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_182 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 182 :=
  ⟨4, 178, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨2, 89, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_183 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 183 :=
  ⟨6, 177, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨3, 59, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_184 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 184 :=
  ⟨6, 178, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨2, 89, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_185 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 185 :=
  ⟨26, 159, ⟨2, 13, by norm_num, by norm_num, by norm_num⟩, ⟨3, 53, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_186 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 186 :=
  ⟨9, 177, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨3, 59, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_187 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 187 :=
  ⟨4, 183, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨3, 61, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_188 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 188 :=
  ⟨10, 178, ⟨2, 5, by norm_num, by norm_num, by norm_num⟩, ⟨2, 89, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_189 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 189 :=
  ⟨4, 185, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨5, 37, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_190 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 190 :=
  ⟨21, 169, ⟨3, 7, by norm_num, by norm_num, by norm_num⟩, ⟨13, 13, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_191 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 191 :=
  ⟨4, 187, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨11, 17, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_192 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 192 :=
  ⟨9, 183, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨3, 61, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_193 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 193 :=
  ⟨6, 187, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨11, 17, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_194 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 194 :=
  ⟨9, 185, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨5, 37, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_195 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 195 :=
  ⟨10, 185, ⟨2, 5, by norm_num, by norm_num, by norm_num⟩, ⟨5, 37, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_196 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 196 :=
  ⟨9, 187, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨11, 17, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_197 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 197 :=
  ⟨10, 187, ⟨2, 5, by norm_num, by norm_num, by norm_num⟩, ⟨11, 17, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_198 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 198 :=
  ⟨4, 194, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨2, 97, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_199 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 199 :=
  ⟨14, 185, ⟨2, 7, by norm_num, by norm_num, by norm_num⟩, ⟨5, 37, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_200 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 200 :=
  ⟨6, 194, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨2, 97, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_201 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 201 :=
  ⟨14, 187, ⟨2, 7, by norm_num, by norm_num, by norm_num⟩, ⟨11, 17, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_202 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 202 :=
  ⟨15, 187, ⟨3, 5, by norm_num, by norm_num, by norm_num⟩, ⟨11, 17, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_203 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 203 :=
  ⟨9, 194, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨2, 97, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_204 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 204 :=
  ⟨10, 194, ⟨2, 5, by norm_num, by norm_num, by norm_num⟩, ⟨2, 97, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_205 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 205 :=
  ⟨4, 201, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨3, 67, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_206 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 206 :=
  ⟨4, 202, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨2, 101, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_207 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 207 :=
  ⟨4, 203, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨7, 29, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_208 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 208 :=
  ⟨6, 202, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨2, 101, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_209 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 209 :=
  ⟨4, 205, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨5, 41, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_210 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 210 :=
  ⟨4, 206, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨2, 103, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_211 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 211 :=
  ⟨6, 205, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨5, 41, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_212 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 212 :=
  ⟨6, 206, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨2, 103, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_213 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 213 :=
  ⟨4, 209, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨11, 19, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_214 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 214 :=
  ⟨9, 205, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨5, 41, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_215 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 215 :=
  ⟨6, 209, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨11, 19, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_216 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 216 :=
  ⟨10, 206, ⟨2, 5, by norm_num, by norm_num, by norm_num⟩, ⟨2, 103, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_217 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 217 :=
  ⟨4, 213, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨3, 71, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_218 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 218 :=
  ⟨4, 214, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨2, 107, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_219 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 219 :=
  ⟨4, 215, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨5, 43, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_220 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 220 :=
  ⟨6, 214, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨2, 107, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_221 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 221 :=
  ⟨4, 217, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨7, 31, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_222 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 222 :=
  ⟨4, 218, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨2, 109, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_223 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 223 :=
  ⟨4, 219, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨3, 73, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_224 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 224 :=
  ⟨6, 218, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨2, 109, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_225 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 225 :=
  ⟨4, 221, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨13, 17, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_226 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 226 :=
  ⟨9, 217, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨7, 31, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_227 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 227 :=
  ⟨6, 221, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨13, 17, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_228 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 228 :=
  ⟨9, 219, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨3, 73, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_229 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 229 :=
  ⟨10, 219, ⟨2, 5, by norm_num, by norm_num, by norm_num⟩, ⟨3, 73, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_230 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 230 :=
  ⟨4, 226, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨2, 113, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_231 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 231 :=
  ⟨10, 221, ⟨2, 5, by norm_num, by norm_num, by norm_num⟩, ⟨13, 17, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_232 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 232 :=
  ⟨6, 226, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨2, 113, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_233 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 233 :=
  ⟨14, 219, ⟨2, 7, by norm_num, by norm_num, by norm_num⟩, ⟨3, 73, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_234 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 234 :=
  ⟨15, 219, ⟨3, 5, by norm_num, by norm_num, by norm_num⟩, ⟨3, 73, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_235 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 235 :=
  ⟨9, 226, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨2, 113, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_236 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 236 :=
  ⟨10, 226, ⟨2, 5, by norm_num, by norm_num, by norm_num⟩, ⟨2, 113, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_237 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 237 :=
  ⟨22, 215, ⟨2, 11, by norm_num, by norm_num, by norm_num⟩, ⟨5, 43, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_238 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 238 :=
  ⟨21, 217, ⟨3, 7, by norm_num, by norm_num, by norm_num⟩, ⟨7, 31, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_239 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 239 :=
  ⟨4, 235, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨5, 47, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_240 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 240 :=
  ⟨14, 226, ⟨2, 7, by norm_num, by norm_num, by norm_num⟩, ⟨2, 113, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_241 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 241 :=
  ⟨4, 237, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨3, 79, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_242 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 242 :=
  ⟨21, 221, ⟨3, 7, by norm_num, by norm_num, by norm_num⟩, ⟨13, 17, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_243 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 243 :=
  ⟨6, 237, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨3, 79, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_244 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 244 :=
  ⟨9, 235, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨5, 47, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_245 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 245 :=
  ⟨10, 235, ⟨2, 5, by norm_num, by norm_num, by norm_num⟩, ⟨5, 47, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_246 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 246 :=
  ⟨9, 237, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨3, 79, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_247 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 247 :=
  ⟨10, 237, ⟨2, 5, by norm_num, by norm_num, by norm_num⟩, ⟨3, 79, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_248 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 248 :=
  ⟨22, 226, ⟨2, 11, by norm_num, by norm_num, by norm_num⟩, ⟨2, 113, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_249 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 249 :=
  ⟨14, 235, ⟨2, 7, by norm_num, by norm_num, by norm_num⟩, ⟨5, 47, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_250 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 250 :=
  ⟨15, 235, ⟨3, 5, by norm_num, by norm_num, by norm_num⟩, ⟨5, 47, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_251 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 251 :=
  ⟨4, 247, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨13, 19, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_252 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 252 :=
  ⟨15, 237, ⟨3, 5, by norm_num, by norm_num, by norm_num⟩, ⟨3, 79, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_253 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 253 :=
  ⟨4, 249, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨3, 83, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_254 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 254 :=
  ⟨33, 221, ⟨3, 11, by norm_num, by norm_num, by norm_num⟩, ⟨13, 17, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_255 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 255 :=
  ⟨6, 249, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨3, 83, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_256 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 256 :=
  ⟨9, 247, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨13, 19, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_257 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 257 :=
  ⟨4, 253, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨11, 23, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_258 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 258 :=
  ⟨4, 254, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨2, 127, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_259 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 259 :=
  ⟨6, 253, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨11, 23, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_260 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 260 :=
  ⟨6, 254, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨2, 127, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_261 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 261 :=
  ⟨14, 247, ⟨2, 7, by norm_num, by norm_num, by norm_num⟩, ⟨13, 19, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_262 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 262 :=
  ⟨9, 253, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨11, 23, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_263 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 263 :=
  ⟨4, 259, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨7, 37, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_264 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 264 :=
  ⟨10, 254, ⟨2, 5, by norm_num, by norm_num, by norm_num⟩, ⟨2, 127, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_265 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 265 :=
  ⟨6, 259, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨7, 37, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_266 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 266 :=
  ⟨4, 262, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨2, 131, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_267 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 267 :=
  ⟨14, 253, ⟨2, 7, by norm_num, by norm_num, by norm_num⟩, ⟨11, 23, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_268 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 268 :=
  ⟨6, 262, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨2, 131, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_269 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 269 :=
  ⟨4, 265, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨5, 53, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_270 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 270 :=
  ⟨21, 249, ⟨3, 7, by norm_num, by norm_num, by norm_num⟩, ⟨3, 83, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_271 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 271 :=
  ⟨4, 267, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨3, 89, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_272 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 272 :=
  ⟨10, 262, ⟨2, 5, by norm_num, by norm_num, by norm_num⟩, ⟨2, 131, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_273 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 273 :=
  ⟨6, 267, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨3, 89, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_274 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 274 :=
  ⟨9, 265, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨5, 53, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_275 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 275 :=
  ⟨10, 265, ⟨2, 5, by norm_num, by norm_num, by norm_num⟩, ⟨5, 53, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_276 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 276 :=
  ⟨9, 267, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨3, 89, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_277 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 277 :=
  ⟨10, 267, ⟨2, 5, by norm_num, by norm_num, by norm_num⟩, ⟨3, 89, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_278 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 278 :=
  ⟨4, 274, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨2, 137, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_279 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 279 :=
  ⟨14, 265, ⟨2, 7, by norm_num, by norm_num, by norm_num⟩, ⟨5, 53, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_280 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 280 :=
  ⟨6, 274, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨2, 137, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_281 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 281 :=
  ⟨14, 267, ⟨2, 7, by norm_num, by norm_num, by norm_num⟩, ⟨3, 89, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_282 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 282 :=
  ⟨4, 278, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨2, 139, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_283 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 283 :=
  ⟨9, 274, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨2, 137, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_284 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 284 :=
  ⟨6, 278, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨2, 139, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_285 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 285 :=
  ⟨26, 259, ⟨2, 13, by norm_num, by norm_num, by norm_num⟩, ⟨7, 37, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_286 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 286 :=
  ⟨21, 265, ⟨3, 7, by norm_num, by norm_num, by norm_num⟩, ⟨5, 53, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_287 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 287 :=
  ⟨9, 278, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨2, 139, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_288 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 288 :=
  ⟨10, 278, ⟨2, 5, by norm_num, by norm_num, by norm_num⟩, ⟨2, 139, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_289 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 289 :=
  ⟨15, 274, ⟨3, 5, by norm_num, by norm_num, by norm_num⟩, ⟨2, 137, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_290 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 290 :=
  ⟨25, 265, ⟨5, 5, by norm_num, by norm_num, by norm_num⟩, ⟨5, 53, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_291 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 291 :=
  ⟨4, 287, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨7, 41, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_292 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 292 :=
  ⟨14, 278, ⟨2, 7, by norm_num, by norm_num, by norm_num⟩, ⟨2, 139, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_293 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 293 :=
  ⟨4, 289, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨17, 17, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_294 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 294 :=
  ⟨35, 259, ⟨5, 7, by norm_num, by norm_num, by norm_num⟩, ⟨7, 37, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_295 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 295 :=
  ⟨4, 291, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨3, 97, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_296 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 296 :=
  ⟨9, 287, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨7, 41, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_297 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 297 :=
  ⟨6, 291, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨3, 97, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_298 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 298 :=
  ⟨9, 289, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨17, 17, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_299 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 299 :=
  ⟨4, 295, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨5, 59, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_300 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 300 :=
  ⟨9, 291, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨3, 97, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_block_101_120 (n : ℕ) (hlo : 101 ≤ n) (hhi : n ≤ 120) :
    ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = n := by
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
    ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = n := by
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
    ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = n := by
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
    ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = n := by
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
    ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = n := by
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
    ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = n := by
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
    ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = n := by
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
private theorem exists_block_241_260 (n : ℕ) (hlo : 241 ≤ n) (hhi : n ≤ 260) :
    ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = n := by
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
  · exact exists_251
  · exact exists_252
  · exact exists_253
  · exact exists_254
  · exact exists_255
  · exact exists_256
  · exact exists_257
  · exact exists_258
  · exact exists_259
  · exact exists_260
private theorem exists_block_261_280 (n : ℕ) (hlo : 261 ≤ n) (hhi : n ≤ 280) :
    ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = n := by
  interval_cases n
  · exact exists_261
  · exact exists_262
  · exact exists_263
  · exact exists_264
  · exact exists_265
  · exact exists_266
  · exact exists_267
  · exact exists_268
  · exact exists_269
  · exact exists_270
  · exact exists_271
  · exact exists_272
  · exact exists_273
  · exact exists_274
  · exact exists_275
  · exact exists_276
  · exact exists_277
  · exact exists_278
  · exact exists_279
  · exact exists_280
private theorem exists_block_281_300 (n : ℕ) (hlo : 281 ≤ n) (hhi : n ≤ 300) :
    ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = n := by
  interval_cases n
  · exact exists_281
  · exact exists_282
  · exact exists_283
  · exact exists_284
  · exact exists_285
  · exact exists_286
  · exact exists_287
  · exact exists_288
  · exact exists_289
  · exact exists_290
  · exact exists_291
  · exact exists_292
  · exact exists_293
  · exact exists_294
  · exact exists_295
  · exact exists_296
  · exact exists_297
  · exact exists_298
  · exact exists_299
  · exact exists_300

private theorem exists_of_range (n : ℕ) (hn : 100 < n) (hN : n ≤ 300) :
    ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = n := by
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
  rcases Nat.lt_or_ge n 261 with h261 | h261
  · exact exists_block_241_260 n h241 (Nat.lt_succ_iff.mp h261)
  rcases Nat.lt_or_ge n 281 with h281 | h281
  · exact exists_block_261_280 n h261 (Nat.lt_succ_iff.mp h281)
  exact exists_block_281_300 n h281 hN

def H1 : Prop :=
  ∀ n : ℕ, 100 < n → n ≤ 300 → ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = n

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = n

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a199331_R1.H2 := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 300 n with h | h
  · exact h2 n h
  · exact h1 n hn h

end OMA.R_oeis_a199331_R1_H2_R1
