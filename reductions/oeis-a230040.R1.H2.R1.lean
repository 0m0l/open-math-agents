import OMAReductions.R_oeis_a230040_R1
import Mathlib

/-
  Every n with 150 < n ≤ 300 has x+y+z=n with y≤z and all five 6x-1, 6y-1, 6z-1, 6xy-1, 6xz-1 Sophie Germain primes.
  The leftover is every n > 300.
-/

namespace OMA.R_oeis_a230040_R1_H2_R1

open OMA.S_oeis_a230040

private theorem exists_151 : ∃ x y z : ℕ, x + y + z = 151 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 15, 135, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_152 : ∃ x y z : ℕ, x + y + z = 152 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 42, 109, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_153 : ∃ x y z : ℕ, x + y + z = 153 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 32, 120, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_154 : ∃ x y z : ℕ, x + y + z = 154 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 1, 152, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_155 : ∃ x y z : ℕ, x + y + z = 155 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 2, 152, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_156 : ∃ x y z : ℕ, x + y + z = 156 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 70, 85, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_157 : ∃ x y z : ℕ, x + y + z = 157 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 4, 152, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_158 : ∃ x y z : ℕ, x + y + z = 158 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 5, 152, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_159 : ∃ x y z : ℕ, x + y + z = 159 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 49, 109, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_160 : ∃ x y z : ℕ, x + y + z = 160 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 7, 152, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_161 : ∃ x y z : ℕ, x + y + z = 161 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 1, 159, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_162 : ∃ x y z : ℕ, x + y + z = 162 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 2, 159, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_163 : ∃ x y z : ℕ, x + y + z = 163 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 42, 120, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_164 : ∃ x y z : ℕ, x + y + z = 164 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 4, 159, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_165 : ∃ x y z : ℕ, x + y + z = 165 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 5, 159, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_166 : ∃ x y z : ℕ, x + y + z = 166 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 30, 135, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_167 : ∃ x y z : ℕ, x + y + z = 167 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 7, 159, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_168 : ∃ x y z : ℕ, x + y + z = 168 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 15, 152, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_169 : ∃ x y z : ℕ, x + y + z = 169 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 9, 159, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_170 : ∃ x y z : ℕ, x + y + z = 170 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 42, 127, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_171 : ∃ x y z : ℕ, x + y + z = 171 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 1, 169, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_172 : ∃ x y z : ℕ, x + y + z = 172 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 1, 170, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_173 : ∃ x y z : ℕ, x + y + z = 173 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 2, 170, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_174 : ∃ x y z : ℕ, x + y + z = 174 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 1, 172, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_175 : ∃ x y z : ℕ, x + y + z = 175 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 2, 172, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_176 : ∃ x y z : ℕ, x + y + z = 176 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 5, 170, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_177 : ∃ x y z : ℕ, x + y + z = 177 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 1, 175, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_178 : ∃ x y z : ℕ, x + y + z = 178 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 2, 175, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_179 : ∃ x y z : ℕ, x + y + z = 179 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 9, 169, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_180 : ∃ x y z : ℕ, x + y + z = 180 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 4, 175, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_181 : ∃ x y z : ℕ, x + y + z = 181 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 5, 175, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_182 : ∃ x y z : ℕ, x + y + z = 182 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 9, 172, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_183 : ∃ x y z : ℕ, x + y + z = 183 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 7, 175, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_184 : ∃ x y z : ℕ, x + y + z = 184 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 14, 169, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_185 : ∃ x y z : ℕ, x + y + z = 185 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 9, 175, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_186 : ∃ x y z : ℕ, x + y + z = 186 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 1, 184, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_187 : ∃ x y z : ℕ, x + y + z = 187 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 2, 184, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_188 : ∃ x y z : ℕ, x + y + z = 188 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 15, 172, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_189 : ∃ x y z : ℕ, x + y + z = 189 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 4, 184, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_190 : ∃ x y z : ℕ, x + y + z = 190 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 5, 184, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_191 : ∃ x y z : ℕ, x + y + z = 191 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 15, 175, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_192 : ∃ x y z : ℕ, x + y + z = 192 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 7, 184, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_193 : ∃ x y z : ℕ, x + y + z = 193 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 22, 170, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_194 : ∃ x y z : ℕ, x + y + z = 194 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 9, 184, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_195 : ∃ x y z : ℕ, x + y + z = 195 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 19, 175, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_196 : ∃ x y z : ℕ, x + y + z = 196 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 60, 135, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_197 : ∃ x y z : ℕ, x + y + z = 197 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 72, 124, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_198 : ∃ x y z : ℕ, x + y + z = 198 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 22, 175, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_199 : ∃ x y z : ℕ, x + y + z = 199 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 14, 184, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_200 : ∃ x y z : ℕ, x + y + z = 200 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 15, 184, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_201 : ∃ x y z : ℕ, x + y + z = 201 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 30, 170, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_202 : ∃ x y z : ℕ, x + y + z = 202 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 29, 172, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_203 : ∃ x y z : ℕ, x + y + z = 203 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 30, 172, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_204 : ∃ x y z : ℕ, x + y + z = 204 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 19, 184, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_205 : ∃ x y z : ℕ, x + y + z = 205 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 29, 175, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_206 : ∃ x y z : ℕ, x + y + z = 206 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 1, 204, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_207 : ∃ x y z : ℕ, x + y + z = 207 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 1, 205, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_208 : ∃ x y z : ℕ, x + y + z = 208 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 2, 205, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_209 : ∃ x y z : ℕ, x + y + z = 209 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 4, 204, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_210 : ∃ x y z : ℕ, x + y + z = 210 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 4, 205, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_211 : ∃ x y z : ℕ, x + y + z = 211 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 5, 205, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_212 : ∃ x y z : ℕ, x + y + z = 212 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 7, 204, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_213 : ∃ x y z : ℕ, x + y + z = 213 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 7, 205, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_214 : ∃ x y z : ℕ, x + y + z = 214 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 9, 204, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_215 : ∃ x y z : ℕ, x + y + z = 215 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 9, 205, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_216 : ∃ x y z : ℕ, x + y + z = 216 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 40, 175, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_217 : ∃ x y z : ℕ, x + y + z = 217 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 1, 215, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_218 : ∃ x y z : ℕ, x + y + z = 218 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 2, 215, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_219 : ∃ x y z : ℕ, x + y + z = 219 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 14, 204, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_220 : ∃ x y z : ℕ, x + y + z = 220 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 4, 215, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_221 : ∃ x y z : ℕ, x + y + z = 221 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 5, 215, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_222 : ∃ x y z : ℕ, x + y + z = 222 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 49, 172, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_223 : ∃ x y z : ℕ, x + y + z = 223 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 7, 215, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_224 : ∃ x y z : ℕ, x + y + z = 224 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 19, 204, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_225 : ∃ x y z : ℕ, x + y + z = 225 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 9, 215, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_226 : ∃ x y z : ℕ, x + y + z = 226 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨175, 22, 29, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_227 : ∃ x y z : ℕ, x + y + z = 227 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 22, 204, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_228 : ∃ x y z : ℕ, x + y + z = 228 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 22, 205, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_229 : ∃ x y z : ℕ, x + y + z = 229 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 114, 114, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_230 : ∃ x y z : ℕ, x + y + z = 230 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 14, 215, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_231 : ∃ x y z : ℕ, x + y + z = 231 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 15, 215, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_232 : ∃ x y z : ℕ, x + y + z = 232 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 47, 184, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_233 : ∃ x y z : ℕ, x + y + z = 233 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 60, 172, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_234 : ∃ x y z : ℕ, x + y + z = 234 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 29, 204, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_235 : ∃ x y z : ℕ, x + y + z = 235 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 19, 215, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_236 : ∃ x y z : ℕ, x + y + z = 236 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 30, 205, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_237 : ∃ x y z : ℕ, x + y + z = 237 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 1, 235, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_238 : ∃ x y z : ℕ, x + y + z = 238 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 2, 235, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_239 : ∃ x y z : ℕ, x + y + z = 239 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 114, 124, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_240 : ∃ x y z : ℕ, x + y + z = 240 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 4, 235, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_241 : ∃ x y z : ℕ, x + y + z = 241 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 5, 235, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_242 : ∃ x y z : ℕ, x + y + z = 242 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 1, 240, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_243 : ∃ x y z : ℕ, x + y + z = 243 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 2, 240, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_244 : ∃ x y z : ℕ, x + y + z = 244 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 1, 242, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_245 : ∃ x y z : ℕ, x + y + z = 245 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 2, 242, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_246 : ∃ x y z : ℕ, x + y + z = 246 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 5, 240, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_247 : ∃ x y z : ℕ, x + y + z = 247 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 4, 242, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_248 : ∃ x y z : ℕ, x + y + z = 248 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 5, 242, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_249 : ∃ x y z : ℕ, x + y + z = 249 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 1, 247, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_250 : ∃ x y z : ℕ, x + y + z = 250 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 2, 247, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_251 : ∃ x y z : ℕ, x + y + z = 251 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 15, 235, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_252 : ∃ x y z : ℕ, x + y + z = 252 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 1, 250, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_253 : ∃ x y z : ℕ, x + y + z = 253 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 2, 250, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_254 : ∃ x y z : ℕ, x + y + z = 254 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 1, 252, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_255 : ∃ x y z : ℕ, x + y + z = 255 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 2, 252, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_256 : ∃ x y z : ℕ, x + y + z = 256 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 5, 250, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_257 : ∃ x y z : ℕ, x + y + z = 257 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 4, 252, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_258 : ∃ x y z : ℕ, x + y + z = 258 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 5, 252, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_259 : ∃ x y z : ℕ, x + y + z = 259 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 74, 184, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_260 : ∃ x y z : ℕ, x + y + z = 260 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 7, 252, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_261 : ∃ x y z : ℕ, x + y + z = 261 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 85, 175, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_262 : ∃ x y z : ℕ, x + y + z = 262 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 1, 260, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_263 : ∃ x y z : ℕ, x + y + z = 263 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 2, 260, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_264 : ∃ x y z : ℕ, x + y + z = 264 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨2, 15, 247, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_265 : ∃ x y z : ℕ, x + y + z = 265 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 4, 260, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_266 : ∃ x y z : ℕ, x + y + z = 266 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 1, 264, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_267 : ∃ x y z : ℕ, x + y + z = 267 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 2, 264, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_268 : ∃ x y z : ℕ, x + y + z = 268 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 7, 260, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_269 : ∃ x y z : ℕ, x + y + z = 269 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 1, 267, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_270 : ∃ x y z : ℕ, x + y + z = 270 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 2, 267, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_271 : ∃ x y z : ℕ, x + y + z = 271 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 30, 240, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_272 : ∃ x y z : ℕ, x + y + z = 272 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 4, 267, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_273 : ∃ x y z : ℕ, x + y + z = 273 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 5, 267, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_274 : ∃ x y z : ℕ, x + y + z = 274 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 9, 264, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_275 : ∃ x y z : ℕ, x + y + z = 275 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 7, 267, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_276 : ∃ x y z : ℕ, x + y + z = 276 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 15, 260, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_277 : ∃ x y z : ℕ, x + y + z = 277 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 9, 267, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_278 : ∃ x y z : ℕ, x + y + z = 278 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 30, 247, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_279 : ∃ x y z : ℕ, x + y + z = 279 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 14, 264, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_280 : ∃ x y z : ℕ, x + y + z = 280 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 15, 264, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_281 : ∃ x y z : ℕ, x + y + z = 281 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 30, 250, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_282 : ∃ x y z : ℕ, x + y + z = 282 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 14, 267, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_283 : ∃ x y z : ℕ, x + y + z = 283 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 15, 267, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_284 : ∃ x y z : ℕ, x + y + z = 284 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 19, 264, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_285 : ∃ x y z : ℕ, x + y + z = 285 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 32, 252, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_286 : ∃ x y z : ℕ, x + y + z = 286 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 70, 215, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_287 : ∃ x y z : ℕ, x + y + z = 287 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 19, 267, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_288 : ∃ x y z : ℕ, x + y + z = 288 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 40, 247, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_289 : ∃ x y z : ℕ, x + y + z = 289 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨175, 7, 107, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_290 : ∃ x y z : ℕ, x + y + z = 290 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 22, 267, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_291 : ∃ x y z : ℕ, x + y + z = 291 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 1, 289, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_292 : ∃ x y z : ℕ, x + y + z = 292 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 2, 289, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_293 : ∃ x y z : ℕ, x + y + z = 293 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 32, 260, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_294 : ∃ x y z : ℕ, x + y + z = 294 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 4, 289, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_295 : ∃ x y z : ℕ, x + y + z = 295 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 5, 289, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_296 : ∃ x y z : ℕ, x + y + z = 296 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 60, 235, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_297 : ∃ x y z : ℕ, x + y + z = 297 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 7, 289, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_298 : ∃ x y z : ℕ, x + y + z = 298 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 30, 267, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_299 : ∃ x y z : ℕ, x + y + z = 299 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 9, 289, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_300 : ∃ x y z : ℕ, x + y + z = 300 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 32, 267, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_block_151_170 (n : ℕ) (hlo : 151 ≤ n) (hhi : n ≤ 170) :
    ∃ x y z : ℕ, x + y + z = n ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) := by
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
private theorem exists_block_171_190 (n : ℕ) (hlo : 171 ≤ n) (hhi : n ≤ 190) :
    ∃ x y z : ℕ, x + y + z = n ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) := by
  interval_cases n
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
private theorem exists_block_191_210 (n : ℕ) (hlo : 191 ≤ n) (hhi : n ≤ 210) :
    ∃ x y z : ℕ, x + y + z = n ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) := by
  interval_cases n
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
private theorem exists_block_211_230 (n : ℕ) (hlo : 211 ≤ n) (hhi : n ≤ 230) :
    ∃ x y z : ℕ, x + y + z = n ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) := by
  interval_cases n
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
  · exact exists_226
  · exact exists_227
  · exact exists_228
  · exact exists_229
  · exact exists_230
private theorem exists_block_231_250 (n : ℕ) (hlo : 231 ≤ n) (hhi : n ≤ 250) :
    ∃ x y z : ℕ, x + y + z = n ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) := by
  interval_cases n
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
private theorem exists_block_251_270 (n : ℕ) (hlo : 251 ≤ n) (hhi : n ≤ 270) :
    ∃ x y z : ℕ, x + y + z = n ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) := by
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
private theorem exists_block_271_290 (n : ℕ) (hlo : 271 ≤ n) (hhi : n ≤ 290) :
    ∃ x y z : ℕ, x + y + z = n ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) := by
  interval_cases n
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
private theorem exists_block_291_300 (n : ℕ) (hlo : 291 ≤ n) (hhi : n ≤ 300) :
    ∃ x y z : ℕ, x + y + z = n ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) := by
  interval_cases n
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

private theorem exists_of_range (n : ℕ) (hn : 150 < n) (hN : n ≤ 300) :
    ∃ x y z : ℕ, x + y + z = n ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) := by
  rcases Nat.lt_or_ge n 171 with h171 | h171
  · exact exists_block_151_170 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h171)
  rcases Nat.lt_or_ge n 191 with h191 | h191
  · exact exists_block_171_190 n h171 (Nat.lt_succ_iff.mp h191)
  rcases Nat.lt_or_ge n 211 with h211 | h211
  · exact exists_block_191_210 n h191 (Nat.lt_succ_iff.mp h211)
  rcases Nat.lt_or_ge n 231 with h231 | h231
  · exact exists_block_211_230 n h211 (Nat.lt_succ_iff.mp h231)
  rcases Nat.lt_or_ge n 251 with h251 | h251
  · exact exists_block_231_250 n h231 (Nat.lt_succ_iff.mp h251)
  rcases Nat.lt_or_ge n 271 with h271 | h271
  · exact exists_block_251_270 n h251 (Nat.lt_succ_iff.mp h271)
  rcases Nat.lt_or_ge n 291 with h291 | h291
  · exact exists_block_271_290 n h271 (Nat.lt_succ_iff.mp h291)
  exact exists_block_291_300 n h291 hN

def H1 : Prop :=
  ∀ n : ℕ, 150 < n → n ≤ 300 → ∃ x y z : ℕ, x + y + z = n ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1)

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → 2 < n → ∃ x y z : ℕ, x + y + z = n ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1)

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a230040_R1.H2 := by
  intro h1 h2 n hn h2n
  rcases Nat.lt_or_ge 300 n with h | h
  · exact h2 n h h2n
  · exact h1 n hn h

end OMA.R_oeis_a230040_R1_H2_R1
