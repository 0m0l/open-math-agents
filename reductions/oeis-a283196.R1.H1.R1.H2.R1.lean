import OMAReductions.R_oeis_a283196_R1_H1_R1
import Mathlib

/-! Threshold split for H2 of oeis-a283196.R1.H1.R1 at n = 300 (cases in [151, 300]). -/

namespace OMA.R_oeis_a283196_R1_H1_R1_H2_R1

private theorem exists_151 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 151 :=
  ⟨(-1 : ℤ), (2 : ℤ), (11 : ℤ), (5 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_152 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 152 :=
  ⟨(2 : ℤ), (0 : ℤ), (12 : ℤ), (2 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨4, by norm_num⟩, by norm_num⟩
private theorem exists_153 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 153 :=
  ⟨(-4 : ℤ), (8 : ℤ), (8 : ℤ), (3 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_154 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 154 :=
  ⟨(-3 : ℤ), (6 : ℤ), (10 : ℤ), (3 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_155 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 155 :=
  ⟨(11 : ℤ), (3 : ℤ), (3 : ℤ), (4 : ℤ), by norm_num, by norm_num, ⟨5, by norm_num⟩, ⟨5, by norm_num⟩, by norm_num⟩
private theorem exists_156 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 156 :=
  ⟨(-3 : ℤ), (7 : ℤ), (7 : ℤ), (7 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_157 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 157 :=
  ⟨(-2 : ℤ), (4 : ℤ), (4 : ℤ), (11 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_158 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 158 :=
  ⟨(-3 : ℤ), (6 : ℤ), (7 : ℤ), (8 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_159 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 159 :=
  ⟨(-3 : ℤ), (7 : ℤ), (10 : ℤ), (1 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_160 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 160 :=
  ⟨(-4 : ℤ), (8 : ℤ), (8 : ℤ), (4 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_161 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 161 :=
  ⟨(-3 : ℤ), (6 : ℤ), (10 : ℤ), (4 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_162 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 162 :=
  ⟨(-4 : ℤ), (8 : ℤ), (9 : ℤ), (1 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_163 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 163 :=
  ⟨(-1 : ℤ), (3 : ℤ), (3 : ℤ), (12 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_164 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 164 :=
  ⟨(2 : ℤ), (0 : ℤ), (-4 : ℤ), (12 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_165 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 165 :=
  ⟨(-4 : ℤ), (8 : ℤ), (9 : ℤ), (2 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_166 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 166 :=
  ⟨(-2 : ℤ), (4 : ℤ), (5 : ℤ), (11 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_167 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 167 :=
  ⟨(-3 : ℤ), (7 : ℤ), (10 : ℤ), (3 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_168 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 168 :=
  ⟨(-2 : ℤ), (8 : ℤ), (8 : ℤ), (6 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_169 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 169 :=
  ⟨(-4 : ℤ), (8 : ℤ), (8 : ℤ), (5 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_170 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 170 :=
  ⟨(-4 : ℤ), (8 : ℤ), (9 : ℤ), (3 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_171 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 171 :=
  ⟨(-3 : ℤ), (7 : ℤ), (7 : ℤ), (8 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_172 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 172 :=
  ⟨(1 : ℤ), (-1 : ℤ), (-1 : ℤ), (13 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_173 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 173 :=
  ⟨(-1 : ℤ), (6 : ℤ), (6 : ℤ), (10 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_174 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 174 :=
  ⟨(-3 : ℤ), (7 : ℤ), (10 : ℤ), (4 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_175 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 175 :=
  ⟨(-3 : ℤ), (6 : ℤ), (7 : ℤ), (9 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_176 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 176 :=
  ⟨(0 : ℤ), (4 : ℤ), (4 : ℤ), (12 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_177 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 177 :=
  ⟨(-4 : ℤ), (8 : ℤ), (9 : ℤ), (4 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_178 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 178 :=
  ⟨(-1 : ℤ), (2 : ℤ), (2 : ℤ), (13 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_179 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 179 :=
  ⟨(-4 : ℤ), (9 : ℤ), (9 : ℤ), (1 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_180 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 180 :=
  ⟨(-4 : ℤ), (8 : ℤ), (8 : ℤ), (6 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_181 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 181 :=
  ⟨(-3 : ℤ), (6 : ℤ), (6 : ℤ), (10 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_182 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 182 :=
  ⟨(-4 : ℤ), (9 : ℤ), (9 : ℤ), (2 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_183 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 183 :=
  ⟨(-3 : ℤ), (7 : ℤ), (10 : ℤ), (5 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_184 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 184 :=
  ⟨(-2 : ℤ), (4 : ℤ), (8 : ℤ), (10 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_185 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 185 :=
  ⟨(-1 : ℤ), (2 : ℤ), (6 : ℤ), (12 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_186 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 186 :=
  ⟨(-4 : ℤ), (8 : ℤ), (9 : ℤ), (5 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_187 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 187 :=
  ⟨(-4 : ℤ), (9 : ℤ), (9 : ℤ), (3 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_188 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 188 :=
  ⟨(-3 : ℤ), (7 : ℤ), (7 : ℤ), (9 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_189 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 189 :=
  ⟨(-2 : ℤ), (4 : ℤ), (5 : ℤ), (12 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_190 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 190 :=
  ⟨(-2 : ℤ), (4 : ℤ), (13 : ℤ), (1 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_191 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 191 :=
  ⟨(2 : ℤ), (-3 : ℤ), (-3 : ℤ), (13 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_192 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 192 :=
  ⟨(4 : ℤ), (-4 : ℤ), (-4 : ℤ), (12 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_193 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 193 :=
  ⟨(-4 : ℤ), (8 : ℤ), (8 : ℤ), (7 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_194 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 194 :=
  ⟨(-4 : ℤ), (9 : ℤ), (9 : ℤ), (4 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_195 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 195 :=
  ⟨(-1 : ℤ), (3 : ℤ), (11 : ℤ), (8 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_196 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 196 :=
  ⟨(-2 : ℤ), (8 : ℤ), (8 : ℤ), (8 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_197 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 197 :=
  ⟨(-4 : ℤ), (8 : ℤ), (9 : ℤ), (6 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_198 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 198 :=
  ⟨(-2 : ℤ), (4 : ℤ), (13 : ℤ), (3 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_199 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 199 :=
  ⟨(-2 : ℤ), (5 : ℤ), (13 : ℤ), (1 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_200 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 200 :=
  ⟨(2 : ℤ), (-4 : ℤ), (12 : ℤ), (6 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨4, by norm_num⟩, by norm_num⟩
private theorem exists_201 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 201 :=
  ⟨(0 : ℤ), (4 : ℤ), (4 : ℤ), (13 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_202 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 202 :=
  ⟨(-3 : ℤ), (6 : ℤ), (6 : ℤ), (11 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_203 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 203 :=
  ⟨(-4 : ℤ), (9 : ℤ), (9 : ℤ), (5 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_204 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 204 :=
  ⟨(7 : ℤ), (-5 : ℤ), (11 : ℤ), (3 : ℤ), by norm_num, by norm_num, ⟨3, by norm_num⟩, ⟨5, by norm_num⟩, by norm_num⟩
private theorem exists_205 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 205 :=
  ⟨(-2 : ℤ), (4 : ℤ), (4 : ℤ), (13 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_206 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 206 :=
  ⟨(2 : ℤ), (-3 : ℤ), (12 : ℤ), (7 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨4, by norm_num⟩, by norm_num⟩
private theorem exists_207 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 207 :=
  ⟨(-3 : ℤ), (7 : ℤ), (7 : ℤ), (10 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_208 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 208 :=
  ⟨(-4 : ℤ), (8 : ℤ), (8 : ℤ), (8 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_209 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 209 :=
  ⟨(-3 : ℤ), (6 : ℤ), (10 : ℤ), (8 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_210 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 210 :=
  ⟨(-4 : ℤ), (8 : ℤ), (9 : ℤ), (7 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_211 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 211 :=
  ⟨(0 : ℤ), (9 : ℤ), (9 : ℤ), (7 : ℤ), by norm_num, by norm_num, ⟨3, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_212 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 212 :=
  ⟨(-1 : ℤ), (3 : ℤ), (11 : ℤ), (9 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_213 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 213 :=
  ⟨(-3 : ℤ), (10 : ℤ), (10 : ℤ), (2 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_214 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 214 :=
  ⟨(-4 : ℤ), (9 : ℤ), (9 : ℤ), (6 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_215 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 215 :=
  ⟨(-3 : ℤ), (6 : ℤ), (7 : ℤ), (11 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_216 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 216 :=
  ⟨(2 : ℤ), (0 : ℤ), (-4 : ℤ), (14 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_217 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 217 :=
  ⟨(-1 : ℤ), (6 : ℤ), (6 : ℤ), (12 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_218 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 218 :=
  ⟨(-3 : ℤ), (10 : ℤ), (10 : ℤ), (3 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_219 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 219 :=
  ⟨(8 : ℤ), (-7 : ℤ), (9 : ℤ), (5 : ℤ), by norm_num, by norm_num, ⟨3, by norm_num⟩, ⟨5, by norm_num⟩, by norm_num⟩
private theorem exists_220 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 220 :=
  ⟨(1 : ℤ), (-1 : ℤ), (7 : ℤ), (13 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_221 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 221 :=
  ⟨(2 : ℤ), (-3 : ℤ), (12 : ℤ), (8 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨4, by norm_num⟩, by norm_num⟩
private theorem exists_222 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 222 :=
  ⟨(-3 : ℤ), (7 : ℤ), (10 : ℤ), (8 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_223 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 223 :=
  ⟨(-2 : ℤ), (5 : ℤ), (5 : ℤ), (13 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_224 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 224 :=
  ⟨(8 : ℤ), (0 : ℤ), (-12 : ℤ), (4 : ℤ), by norm_num, by norm_num, ⟨4, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_225 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 225 :=
  ⟨(-4 : ℤ), (8 : ℤ), (8 : ℤ), (9 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_226 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 226 :=
  ⟨(-5 : ℤ), (10 : ℤ), (10 : ℤ), (1 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_227 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 227 :=
  ⟨(-4 : ℤ), (9 : ℤ), (9 : ℤ), (7 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_228 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 228 :=
  ⟨(-4 : ℤ), (8 : ℤ), (12 : ℤ), (2 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_229 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 229 :=
  ⟨(-5 : ℤ), (10 : ℤ), (10 : ℤ), (2 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_230 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 230 :=
  ⟨(6 : ℤ), (-8 : ℤ), (-11 : ℤ), (3 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_231 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 231 :=
  ⟨(-1 : ℤ), (3 : ℤ), (11 : ℤ), (10 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_232 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 232 :=
  ⟨(-2 : ℤ), (4 : ℤ), (4 : ℤ), (14 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_233 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 233 :=
  ⟨(-4 : ℤ), (8 : ℤ), (12 : ℤ), (3 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_234 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 234 :=
  ⟨(-5 : ℤ), (10 : ℤ), (10 : ℤ), (3 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_235 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 235 :=
  ⟨(4 : ℤ), (-7 : ℤ), (-7 : ℤ), (11 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_236 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 236 :=
  ⟨(5 : ℤ), (-9 : ℤ), (-9 : ℤ), (7 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_237 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 237 :=
  ⟨(-2 : ℤ), (5 : ℤ), (8 : ℤ), (12 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_238 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 238 :=
  ⟨(-3 : ℤ), (6 : ℤ), (7 : ℤ), (12 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_239 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 239 :=
  ⟨(-3 : ℤ), (7 : ℤ), (10 : ℤ), (9 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_240 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 240 :=
  ⟨(-4 : ℤ), (8 : ℤ), (12 : ℤ), (4 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_241 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 241 :=
  ⟨(-5 : ℤ), (10 : ℤ), (10 : ℤ), (4 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_242 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 242 :=
  ⟨(-4 : ℤ), (8 : ℤ), (9 : ℤ), (9 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_243 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 243 :=
  ⟨(0 : ℤ), (9 : ℤ), (9 : ℤ), (9 : ℤ), by norm_num, by norm_num, ⟨3, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_244 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 244 :=
  ⟨(-4 : ℤ), (8 : ℤ), (8 : ℤ), (10 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_245 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 245 :=
  ⟨(-4 : ℤ), (9 : ℤ), (12 : ℤ), (2 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_246 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 246 :=
  ⟨(-2 : ℤ), (8 : ℤ), (13 : ℤ), (3 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_247 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 247 :=
  ⟨(-5 : ℤ), (10 : ℤ), (11 : ℤ), (1 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_248 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 248 :=
  ⟨(2 : ℤ), (0 : ℤ), (12 : ℤ), (10 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨4, by norm_num⟩, by norm_num⟩
private theorem exists_249 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 249 :=
  ⟨(-4 : ℤ), (8 : ℤ), (12 : ℤ), (5 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_250 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 250 :=
  ⟨(-5 : ℤ), (10 : ℤ), (10 : ℤ), (5 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_251 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 251 :=
  ⟨(-3 : ℤ), (7 : ℤ), (7 : ℤ), (12 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_252 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 252 :=
  ⟨(-1 : ℤ), (3 : ℤ), (11 : ℤ), (11 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_253 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 253 :=
  ⟨(-2 : ℤ), (4 : ℤ), (8 : ℤ), (13 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_254 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 254 :=
  ⟨(2 : ℤ), (-3 : ℤ), (-4 : ℤ), (15 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_255 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 255 :=
  ⟨(-5 : ℤ), (10 : ℤ), (11 : ℤ), (3 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_256 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 256 :=
  ⟨(0 : ℤ), (0 : ℤ), (0 : ℤ), (16 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_257 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 257 :=
  ⟨(-4 : ℤ), (9 : ℤ), (12 : ℤ), (4 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_258 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 258 :=
  ⟨(-3 : ℤ), (7 : ℤ), (10 : ℤ), (10 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_259 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 259 :=
  ⟨(-4 : ℤ), (9 : ℤ), (9 : ℤ), (9 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_260 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 260 :=
  ⟨(-4 : ℤ), (8 : ℤ), (12 : ℤ), (6 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_261 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 261 :=
  ⟨(-5 : ℤ), (10 : ℤ), (10 : ℤ), (6 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_262 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 262 :=
  ⟨(-5 : ℤ), (10 : ℤ), (11 : ℤ), (4 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_263 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 263 :=
  ⟨(-3 : ℤ), (6 : ℤ), (7 : ℤ), (13 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_264 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 264 :=
  ⟨(2 : ℤ), (-4 : ℤ), (12 : ℤ), (10 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨4, by norm_num⟩, by norm_num⟩
private theorem exists_265 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 265 :=
  ⟨(-4 : ℤ), (8 : ℤ), (8 : ℤ), (11 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_266 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 266 :=
  ⟨(-4 : ℤ), (9 : ℤ), (12 : ℤ), (5 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_267 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 267 :=
  ⟨(5 : ℤ), (-1 : ℤ), (15 : ℤ), (4 : ℤ), by norm_num, by norm_num, ⟨3, by norm_num⟩, ⟨5, by norm_num⟩, by norm_num⟩
private theorem exists_268 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 268 :=
  ⟨(-5 : ℤ), (11 : ℤ), (11 : ℤ), (1 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_269 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 269 :=
  ⟨(-1 : ℤ), (6 : ℤ), (6 : ℤ), (14 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_270 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 270 :=
  ⟨(-2 : ℤ), (4 : ℤ), (5 : ℤ), (15 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_271 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 271 :=
  ⟨(-5 : ℤ), (10 : ℤ), (11 : ℤ), (5 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_272 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 272 :=
  ⟨(0 : ℤ), (0 : ℤ), (4 : ℤ), (16 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_273 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 273 :=
  ⟨(-4 : ℤ), (8 : ℤ), (12 : ℤ), (7 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_274 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 274 :=
  ⟨(-5 : ℤ), (10 : ℤ), (10 : ℤ), (7 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_275 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 275 :=
  ⟨(-1 : ℤ), (3 : ℤ), (3 : ℤ), (16 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_276 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 276 :=
  ⟨(-5 : ℤ), (11 : ℤ), (11 : ℤ), (3 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_277 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 277 :=
  ⟨(-4 : ℤ), (9 : ℤ), (12 : ℤ), (6 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_278 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 278 :=
  ⟨(-4 : ℤ), (9 : ℤ), (9 : ℤ), (10 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_279 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 279 :=
  ⟨(-3 : ℤ), (6 : ℤ), (15 : ℤ), (3 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_280 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 280 :=
  ⟨(-2 : ℤ), (4 : ℤ), (8 : ℤ), (14 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_281 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 281 :=
  ⟨(0 : ℤ), (0 : ℤ), (16 : ℤ), (5 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨4, by norm_num⟩, by norm_num⟩
private theorem exists_282 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 282 :=
  ⟨(-5 : ℤ), (10 : ℤ), (11 : ℤ), (6 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_283 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 283 :=
  ⟨(-5 : ℤ), (11 : ℤ), (11 : ℤ), (4 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_284 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 284 :=
  ⟨(-3 : ℤ), (7 : ℤ), (15 : ℤ), (1 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_285 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 285 :=
  ⟨(2 : ℤ), (-4 : ℤ), (12 : ℤ), (11 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨4, by norm_num⟩, by norm_num⟩
private theorem exists_286 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 286 :=
  ⟨(-3 : ℤ), (6 : ℤ), (15 : ℤ), (4 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_287 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 287 :=
  ⟨(-3 : ℤ), (7 : ℤ), (15 : ℤ), (2 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_288 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 288 :=
  ⟨(-4 : ℤ), (8 : ℤ), (8 : ℤ), (12 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_289 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 289 :=
  ⟨(-5 : ℤ), (10 : ℤ), (10 : ℤ), (8 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_290 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 290 :=
  ⟨(-4 : ℤ), (9 : ℤ), (12 : ℤ), (7 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_291 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 291 :=
  ⟨(0 : ℤ), (1 : ℤ), (1 : ℤ), (17 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_292 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 292 :=
  ⟨(-5 : ℤ), (11 : ℤ), (11 : ℤ), (5 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_293 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 293 :=
  ⟨(0 : ℤ), (1 : ℤ), (16 : ℤ), (6 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨4, by norm_num⟩, by norm_num⟩
private theorem exists_294 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 294 :=
  ⟨(2 : ℤ), (-3 : ℤ), (5 : ℤ), (16 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_295 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 295 :=
  ⟨(-5 : ℤ), (10 : ℤ), (11 : ℤ), (7 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_296 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 296 :=
  ⟨(2 : ℤ), (12 : ℤ), (12 : ℤ), (2 : ℤ), by norm_num, by norm_num, ⟨4, by norm_num⟩, ⟨4, by norm_num⟩, by norm_num⟩
private theorem exists_297 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 297 :=
  ⟨(-1 : ℤ), (2 : ℤ), (6 : ℤ), (16 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_298 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 298 :=
  ⟨(-2 : ℤ), (5 : ℤ), (13 : ℤ), (10 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_299 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 299 :=
  ⟨(-4 : ℤ), (9 : ℤ), (9 : ℤ), (11 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_300 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 300 :=
  ⟨(-1 : ℤ), (3 : ℤ), (11 : ℤ), (13 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num⟩

private theorem block_151_175 (n : ℕ) (hlo : 151 ≤ n) (hhi : n ≤ 175) :
    ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n := by
  interval_cases n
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
  · exact exists_171
  · exact exists_172
  · exact exists_173
  · exact exists_174
  · exact exists_175
private theorem block_176_200 (n : ℕ) (hlo : 176 ≤ n) (hhi : n ≤ 200) :
    ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n := by
  interval_cases n
  · exact exists_176
  · exact exists_177
  · exact exists_178
  · exact exists_179
  · exact exists_180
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
private theorem block_201_225 (n : ℕ) (hlo : 201 ≤ n) (hhi : n ≤ 225) :
    ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n := by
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
  · exact exists_221
  · exact exists_222
  · exact exists_223
  · exact exists_224
  · exact exists_225
private theorem block_226_250 (n : ℕ) (hlo : 226 ≤ n) (hhi : n ≤ 250) :
    ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n := by
  interval_cases n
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
private theorem block_251_275 (n : ℕ) (hlo : 251 ≤ n) (hhi : n ≤ 275) :
    ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n := by
  interval_cases n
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
private theorem block_276_300 (n : ℕ) (hlo : 276 ≤ n) (hhi : n ≤ 300) :
    ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n := by
  interval_cases n
  · exact exists_276
  · exact exists_277
  · exact exists_278
  · exact exists_279
  · exact exists_280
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

private theorem of_range (n : ℕ) (hlo : 151 ≤ n) (hN : n ≤ 300) :
    ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n := by
  rcases Nat.lt_or_ge n 176 with h176 | h176
  · exact block_151_175 n hlo (Nat.lt_succ_iff.mp h176)
  rcases Nat.lt_or_ge n 201 with h201 | h201
  · exact block_176_200 n h176 (Nat.lt_succ_iff.mp h201)
  rcases Nat.lt_or_ge n 226 with h226 | h226
  · exact block_201_225 n h201 (Nat.lt_succ_iff.mp h226)
  rcases Nat.lt_or_ge n 251 with h251 | h251
  · exact block_226_250 n h226 (Nat.lt_succ_iff.mp h251)
  rcases Nat.lt_or_ge n 276 with h276 | h276
  · exact block_251_275 n h251 (Nat.lt_succ_iff.mp h276)
  exact block_276_300 n h276 hN

def H1 : Prop := ∀ n : ℕ, 150 < n → n ≤ 300 → ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n

def H2 : Prop := ∀ n : ℕ, 300 < n → ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 151 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a283196_R1_H1_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 300
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a283196_R1_H1_R1_H2_R1
