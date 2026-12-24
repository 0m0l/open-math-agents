import OMAReductions.R_oeis_a266364_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a266364.R1.H2.R1 at n = 300 (cases in [151, 300]). -/

namespace OMA.R_oeis_a266364_R1_H2_R1_H2_R1

private theorem exists_151 (hpos : 0 < 151) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 151)) (h69984 : 151 % 69984 ≠ 0) (h8 : 151 % 8 ≠ 0) (h26 : 151 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(151:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h26
private theorem exists_152 (hpos : 0 < 152) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 152)) (h69984 : 152 % 69984 ≠ 0) (h8 : 152 % 8 ≠ 0) (h26 : 152 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(152:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_153 (hpos : 0 < 153) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 153)) (h69984 : 153 % 69984 ≠ 0) (h8 : 153 % 8 ≠ 0) (h26 : 153 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(153:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨14, 3, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_154 (hpos : 0 < 154) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 154)) (h69984 : 154 % 69984 ≠ 0) (h8 : 154 % 8 ≠ 0) (h26 : 154 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(154:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨309, 31, 16, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_155 (hpos : 0 < 155) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 155)) (h69984 : 155 % 69984 ≠ 0) (h8 : 155 % 8 ≠ 0) (h26 : 155 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(155:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨19, 5, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_156 (hpos : 0 < 156) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 156)) (h69984 : 156 % 69984 ≠ 0) (h8 : 156 % 8 ≠ 0) (h26 : 156 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(156:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨54, 14, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_157 (hpos : 0 < 157) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 157)) (h69984 : 157 % 69984 ≠ 0) (h8 : 157 % 8 ≠ 0) (h26 : 157 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(157:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨127, 11, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_158 (hpos : 0 < 158) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 158)) (h69984 : 158 % 69984 ≠ 0) (h8 : 158 % 8 ≠ 0) (h26 : 158 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(158:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨21, 3, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_159 (hpos : 0 < 159) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 159)) (h69984 : 159 % 69984 ≠ 0) (h8 : 159 % 8 ≠ 0) (h26 : 159 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(159:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨36, 8, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_160 (hpos : 0 < 160) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 160)) (h69984 : 160 % 69984 ≠ 0) (h8 : 160 % 8 ≠ 0) (h26 : 160 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(160:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_161 (hpos : 0 < 161) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 161)) (h69984 : 161 % 69984 ≠ 0) (h8 : 161 % 8 ≠ 0) (h26 : 161 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(161:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨39, 4, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_162 (hpos : 0 < 162) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 162)) (h69984 : 162 % 69984 ≠ 0) (h8 : 162 % 8 ≠ 0) (h26 : 162 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(162:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨82, 1, 9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_163 (hpos : 0 < 163) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 163)) (h69984 : 163 % 69984 ≠ 0) (h8 : 163 % 8 ≠ 0) (h26 : 163 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(163:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨17, 5, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_164 (hpos : 0 < 164) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 164)) (h69984 : 164 % 69984 ≠ 0) (h8 : 164 % 8 ≠ 0) (h26 : 164 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(164:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨22, 4, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_165 (hpos : 0 < 165) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 165)) (h69984 : 165 % 69984 ≠ 0) (h8 : 165 % 8 ≠ 0) (h26 : 165 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(165:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨1783, 147, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_166 (hpos : 0 < 166) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 166)) (h69984 : 166 % 69984 ≠ 0) (h8 : 166 % 8 ≠ 0) (h26 : 166 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(166:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨1273, 83, 32, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_167 (hpos : 0 < 167) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 167)) (h69984 : 167 % 69984 ≠ 0) (h8 : 167 % 8 ≠ 0) (h26 : 167 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(167:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨13, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_168 (hpos : 0 < 168) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 168)) (h69984 : 168 % 69984 ≠ 0) (h8 : 168 % 8 ≠ 0) (h26 : 168 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(168:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_169 (hpos : 0 < 169) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 169)) (h69984 : 169 % 69984 ≠ 0) (h8 : 169 % 8 ≠ 0) (h26 : 169 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(169:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨41, 6, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_170 (hpos : 0 < 170) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 170)) (h69984 : 170 % 69984 ≠ 0) (h8 : 170 % 8 ≠ 0) (h26 : 170 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(170:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨23, 7, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_171 (hpos : 0 < 171) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 171)) (h69984 : 171 % 69984 ≠ 0) (h8 : 171 % 8 ≠ 0) (h26 : 171 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(171:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨34, 9, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_172 (hpos : 0 < 172) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 172)) (h69984 : 172 % 69984 ≠ 0) (h8 : 172 % 8 ≠ 0) (h26 : 172 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(172:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨14, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_173 (hpos : 0 < 173) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 173)) (h69984 : 173 % 69984 ≠ 0) (h8 : 173 % 8 ≠ 0) (h26 : 173 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(173:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨51, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_174 (hpos : 0 < 174) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 174)) (h69984 : 174 % 69984 ≠ 0) (h8 : 174 % 8 ≠ 0) (h26 : 174 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(174:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨16, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_175 (hpos : 0 < 175) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 175)) (h69984 : 175 % 69984 ≠ 0) (h8 : 175 % 8 ≠ 0) (h26 : 175 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(175:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨92, 12, 9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_176 (hpos : 0 < 176) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 176)) (h69984 : 176 % 69984 ≠ 0) (h8 : 176 % 8 ≠ 0) (h26 : 176 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(176:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_177 (hpos : 0 < 177) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 177)) (h69984 : 177 % 69984 ≠ 0) (h8 : 177 % 8 ≠ 0) (h26 : 177 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(177:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h26
private theorem exists_178 (hpos : 0 < 178) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 178)) (h69984 : 178 % 69984 ≠ 0) (h8 : 178 % 8 ≠ 0) (h26 : 178 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(178:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨52, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_179 (hpos : 0 < 179) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 179)) (h69984 : 179 % 69984 ≠ 0) (h8 : 179 % 8 ≠ 0) (h26 : 179 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(179:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨14, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_180 (hpos : 0 < 180) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 180)) (h69984 : 180 % 69984 ≠ 0) (h8 : 180 % 8 ≠ 0) (h26 : 180 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(180:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨770, 84, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_181 (hpos : 0 < 181) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 181)) (h69984 : 181 % 69984 ≠ 0) (h8 : 181 % 8 ≠ 0) (h26 : 181 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(181:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨17, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_182 (hpos : 0 < 182) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 182)) (h69984 : 182 % 69984 ≠ 0) (h8 : 182 % 8 ≠ 0) (h26 : 182 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(182:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨15, 3, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_183 (hpos : 0 < 183) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 183)) (h69984 : 183 % 69984 ≠ 0) (h8 : 183 % 8 ≠ 0) (h26 : 183 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(183:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨18, 5, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_184 (hpos : 0 < 184) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 184)) (h69984 : 184 % 69984 ≠ 0) (h8 : 184 % 8 ≠ 0) (h26 : 184 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(184:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_185 (hpos : 0 < 185) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 185)) (h69984 : 185 % 69984 ≠ 0) (h8 : 185 % 8 ≠ 0) (h26 : 185 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(185:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨23, 7, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_186 (hpos : 0 < 186) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 186)) (h69984 : 186 % 69984 ≠ 0) (h8 : 186 % 8 ≠ 0) (h26 : 186 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(186:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨8448, 413, 31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_187 (hpos : 0 < 187) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 187)) (h69984 : 187 % 69984 ≠ 0) (h8 : 187 % 8 ≠ 0) (h26 : 187 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(187:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨14, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_188 (hpos : 0 < 188) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 188)) (h69984 : 188 % 69984 ≠ 0) (h8 : 188 % 8 ≠ 0) (h26 : 188 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(188:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨34, 7, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_189 (hpos : 0 < 189) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 189)) (h69984 : 189 % 69984 ≠ 0) (h8 : 189 % 8 ≠ 0) (h26 : 189 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(189:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨29, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_190 (hpos : 0 < 190) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 190)) (h69984 : 190 % 69984 ≠ 0) (h8 : 190 % 8 ≠ 0) (h26 : 190 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(190:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨72, 17, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_191 (hpos : 0 < 191) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 191)) (h69984 : 191 % 69984 ≠ 0) (h8 : 191 % 8 ≠ 0) (h26 : 191 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(191:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨16, 4, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_192 (hpos : 0 < 192) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 192)) (h69984 : 192 % 69984 ≠ 0) (h8 : 192 % 8 ≠ 0) (h26 : 192 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(192:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_193 (hpos : 0 < 193) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 193)) (h69984 : 193 % 69984 ≠ 0) (h8 : 193 % 8 ≠ 0) (h26 : 193 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(193:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨31, 8, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_194 (hpos : 0 < 194) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 194)) (h69984 : 194 % 69984 ≠ 0) (h8 : 194 % 8 ≠ 0) (h26 : 194 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(194:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨14, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_195 (hpos : 0 < 195) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 195)) (h69984 : 195 % 69984 ≠ 0) (h8 : 195 % 8 ≠ 0) (h26 : 195 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(195:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨24, 5, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_196 (hpos : 0 < 196) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 196)) (h69984 : 196 % 69984 ≠ 0) (h8 : 196 % 8 ≠ 0) (h26 : 196 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(196:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨66, 4, 8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_197 (hpos : 0 < 197) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 197)) (h69984 : 197 % 69984 ≠ 0) (h8 : 197 % 8 ≠ 0) (h26 : 197 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(197:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨15, 3, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_198 (hpos : 0 < 198) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 198)) (h69984 : 198 % 69984 ≠ 0) (h8 : 198 % 8 ≠ 0) (h26 : 198 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(198:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨18, 5, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_199 (hpos : 0 < 199) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 199)) (h69984 : 199 % 69984 ≠ 0) (h8 : 199 % 8 ≠ 0) (h26 : 199 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(199:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨51, 1, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_200 (hpos : 0 < 200) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 200)) (h69984 : 200 % 69984 ≠ 0) (h8 : 200 % 8 ≠ 0) (h26 : 200 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(200:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_201 (hpos : 0 < 201) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 201)) (h69984 : 201 % 69984 ≠ 0) (h8 : 201 % 8 ≠ 0) (h26 : 201 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(201:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨15, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_202 (hpos : 0 < 202) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 202)) (h69984 : 202 % 69984 ≠ 0) (h8 : 202 % 8 ≠ 0) (h26 : 202 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(202:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨749, 47, 26, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_203 (hpos : 0 < 203) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 203)) (h69984 : 203 % 69984 ≠ 0) (h8 : 203 % 8 ≠ 0) (h26 : 203 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(203:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h26
private theorem exists_204 (hpos : 0 < 204) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 204)) (h69984 : 204 % 69984 ≠ 0) (h8 : 204 % 8 ≠ 0) (h26 : 204 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(204:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨26, 6, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_205 (hpos : 0 < 205) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 205)) (h69984 : 205 % 69984 ≠ 0) (h8 : 205 % 8 ≠ 0) (h26 : 205 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(205:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨463, 27, 21, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_206 (hpos : 0 < 206) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 206)) (h69984 : 206 % 69984 ≠ 0) (h8 : 206 % 8 ≠ 0) (h26 : 206 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(206:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨364, 49, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_207 (hpos : 0 < 207) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 207)) (h69984 : 207 % 69984 ≠ 0) (h8 : 207 % 8 ≠ 0) (h26 : 207 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(207:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨17, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_208 (hpos : 0 < 208) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 208)) (h69984 : 208 % 69984 ≠ 0) (h8 : 208 % 8 ≠ 0) (h26 : 208 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(208:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_209 (hpos : 0 < 209) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 209)) (h69984 : 209 % 69984 ≠ 0) (h8 : 209 % 8 ≠ 0) (h26 : 209 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(209:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨17, 4, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_210 (hpos : 0 < 210) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 210)) (h69984 : 210 % 69984 ≠ 0) (h8 : 210 % 8 ≠ 0) (h26 : 210 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(210:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨43, 7, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_211 (hpos : 0 < 211) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 211)) (h69984 : 211 % 69984 ≠ 0) (h8 : 211 % 8 ≠ 0) (h26 : 211 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(211:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨30, 4, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_212 (hpos : 0 < 212) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 212)) (h69984 : 212 % 69984 ≠ 0) (h8 : 212 % 8 ≠ 0) (h26 : 212 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(212:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨242, 31, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_213 (hpos : 0 < 213) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 213)) (h69984 : 213 % 69984 ≠ 0) (h8 : 213 % 8 ≠ 0) (h26 : 213 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(213:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨16, 3, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_214 (hpos : 0 < 214) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 214)) (h69984 : 214 % 69984 ≠ 0) (h8 : 214 % 8 ≠ 0) (h26 : 214 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(214:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨32, 9, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_215 (hpos : 0 < 215) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 215)) (h69984 : 215 % 69984 ≠ 0) (h8 : 215 % 8 ≠ 0) (h26 : 215 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(215:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨29, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_216 (hpos : 0 < 216) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 216)) (h69984 : 216 % 69984 ≠ 0) (h8 : 216 % 8 ≠ 0) (h26 : 216 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(216:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_217 (hpos : 0 < 217) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 217)) (h69984 : 217 % 69984 ≠ 0) (h8 : 217 % 8 ≠ 0) (h26 : 217 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(217:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨24, 7, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_218 (hpos : 0 < 218) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 218)) (h69984 : 218 % 69984 ≠ 0) (h8 : 218 % 8 ≠ 0) (h26 : 218 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(218:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨176, 13, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_219 (hpos : 0 < 219) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 219)) (h69984 : 219 % 69984 ≠ 0) (h8 : 219 % 8 ≠ 0) (h26 : 219 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(219:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨109, 21, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_220 (hpos : 0 < 220) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 220)) (h69984 : 220 % 69984 ≠ 0) (h8 : 220 % 8 ≠ 0) (h26 : 220 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(220:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨19, 5, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_221 (hpos : 0 < 221) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 221)) (h69984 : 221 % 69984 ≠ 0) (h8 : 221 % 8 ≠ 0) (h26 : 221 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(221:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨182, 23, 12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_222 (hpos : 0 < 222) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 222)) (h69984 : 222 % 69984 ≠ 0) (h8 : 222 % 8 ≠ 0) (h26 : 222 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(222:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨50, 13, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_223 (hpos : 0 < 223) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 223)) (h69984 : 223 % 69984 ≠ 0) (h8 : 223 % 8 ≠ 0) (h26 : 223 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(223:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨15, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_224 (hpos : 0 < 224) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 224)) (h69984 : 224 % 69984 ≠ 0) (h8 : 224 % 8 ≠ 0) (h26 : 224 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(224:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_225 (hpos : 0 < 225) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 225)) (h69984 : 225 % 69984 ≠ 0) (h8 : 225 % 8 ≠ 0) (h26 : 225 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(225:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨47, 12, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_226 (hpos : 0 < 226) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 226)) (h69984 : 226 % 69984 ≠ 0) (h8 : 226 % 8 ≠ 0) (h26 : 226 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(226:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨117, 23, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_227 (hpos : 0 < 227) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 227)) (h69984 : 227 % 69984 ≠ 0) (h8 : 227 % 8 ≠ 0) (h26 : 227 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(227:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨22, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_228 (hpos : 0 < 228) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 228)) (h69984 : 228 % 69984 ≠ 0) (h8 : 228 % 8 ≠ 0) (h26 : 228 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(228:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨16, 3, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_229 (hpos : 0 < 229) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 229)) (h69984 : 229 % 69984 ≠ 0) (h8 : 229 % 8 ≠ 0) (h26 : 229 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(229:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h26
private theorem exists_230 (hpos : 0 < 230) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 230)) (h69984 : 230 % 69984 ≠ 0) (h8 : 230 % 8 ≠ 0) (h26 : 230 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(230:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨1641, 51, 40, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_231 (hpos : 0 < 231) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 231)) (h69984 : 231 % 69984 ≠ 0) (h8 : 231 % 8 ≠ 0) (h26 : 231 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(231:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨31, 9, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_232 (hpos : 0 < 232) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 232)) (h69984 : 232 % 69984 ≠ 0) (h8 : 232 % 8 ≠ 0) (h26 : 232 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(232:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_233 (hpos : 0 < 233) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 233)) (h69984 : 233 % 69984 ≠ 0) (h8 : 233 % 8 ≠ 0) (h26 : 233 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(233:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨66, 3, 8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_234 (hpos : 0 < 234) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 234)) (h69984 : 234 % 69984 ≠ 0) (h8 : 234 % 8 ≠ 0) (h26 : 234 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(234:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨58, 9, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_235 (hpos : 0 < 235) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 235)) (h69984 : 235 % 69984 ≠ 0) (h8 : 235 % 8 ≠ 0) (h26 : 235 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(235:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨18, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_236 (hpos : 0 < 236) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 236)) (h69984 : 236 % 69984 ≠ 0) (h8 : 236 % 8 ≠ 0) (h26 : 236 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(236:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨78, 18, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_237 (hpos : 0 < 237) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 237)) (h69984 : 237 % 69984 ≠ 0) (h8 : 237 % 8 ≠ 0) (h26 : 237 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(237:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨63, 11, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_238 (hpos : 0 < 238) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 238)) (h69984 : 238 % 69984 ≠ 0) (h8 : 238 % 8 ≠ 0) (h26 : 238 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(238:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨76, 17, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_239 (hpos : 0 < 239) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 239)) (h69984 : 239 % 69984 ≠ 0) (h8 : 239 % 8 ≠ 0) (h26 : 239 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(239:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨16, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_240 (hpos : 0 < 240) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 240)) (h69984 : 240 % 69984 ≠ 0) (h8 : 240 % 8 ≠ 0) (h26 : 240 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(240:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_241 (hpos : 0 < 241) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 241)) (h69984 : 241 % 69984 ≠ 0) (h8 : 241 % 8 ≠ 0) (h26 : 241 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(241:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨275, 42, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_242 (hpos : 0 < 242) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 242)) (h69984 : 242 % 69984 ≠ 0) (h8 : 242 % 8 ≠ 0) (h26 : 242 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(242:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨18, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_243 (hpos : 0 < 243) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 243)) (h69984 : 243 % 69984 ≠ 0) (h8 : 243 % 8 ≠ 0) (h26 : 243 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(243:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨218, 36, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_244 (hpos : 0 < 244) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 244)) (h69984 : 244 % 69984 ≠ 0) (h8 : 244 % 8 ≠ 0) (h26 : 244 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(244:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨18, 4, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_245 (hpos : 0 < 245) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 245)) (h69984 : 245 % 69984 ≠ 0) (h8 : 245 % 8 ≠ 0) (h26 : 245 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(245:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨2506, 31, 50, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_246 (hpos : 0 < 246) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 246)) (h69984 : 246 % 69984 ≠ 0) (h8 : 246 % 8 ≠ 0) (h26 : 246 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(246:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨17, 3, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_247 (hpos : 0 < 247) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 247)) (h69984 : 247 % 69984 ≠ 0) (h8 : 247 % 8 ≠ 0) (h26 : 247 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(247:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨16, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_248 (hpos : 0 < 248) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 248)) (h69984 : 248 % 69984 ≠ 0) (h8 : 248 % 8 ≠ 0) (h26 : 248 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(248:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_249 (hpos : 0 < 249) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 249)) (h69984 : 249 % 69984 ≠ 0) (h8 : 249 % 8 ≠ 0) (h26 : 249 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(249:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨57, 14, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_250 (hpos : 0 < 250) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 250)) (h69984 : 250 % 69984 ≠ 0) (h8 : 250 % 8 ≠ 0) (h26 : 250 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(250:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨126, 25, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_251 (hpos : 0 < 251) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 251)) (h69984 : 251 % 69984 ≠ 0) (h8 : 251 % 8 ≠ 0) (h26 : 251 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(251:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨52, 13, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_252 (hpos : 0 < 252) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 252)) (h69984 : 252 % 69984 ≠ 0) (h8 : 252 % 8 ≠ 0) (h26 : 252 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(252:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨22, 6, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_253 (hpos : 0 < 253) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 253)) (h69984 : 253 % 69984 ≠ 0) (h8 : 253 % 8 ≠ 0) (h26 : 253 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(253:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨19, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_254 (hpos : 0 < 254) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 254)) (h69984 : 254 % 69984 ≠ 0) (h8 : 254 % 8 ≠ 0) (h26 : 254 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(254:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨16, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_255 (hpos : 0 < 255) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 255)) (h69984 : 255 % 69984 ≠ 0) (h8 : 255 % 8 ≠ 0) (h26 : 255 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(255:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h26
private theorem exists_256 (hpos : 0 < 256) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 256)) (h69984 : 256 % 69984 ≠ 0) (h8 : 256 % 8 ≠ 0) (h26 : 256 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(256:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_257 (hpos : 0 < 257) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 257)) (h69984 : 257 % 69984 ≠ 0) (h8 : 257 % 8 ≠ 0) (h26 : 257 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(257:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨27, 6, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_258 (hpos : 0 < 258) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 258)) (h69984 : 258 % 69984 ≠ 0) (h8 : 258 % 8 ≠ 0) (h26 : 258 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(258:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨263, 15, 16, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_259 (hpos : 0 < 259) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 259)) (h69984 : 259 % 69984 ≠ 0) (h8 : 259 % 8 ≠ 0) (h26 : 259 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(259:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨18, 4, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_260 (hpos : 0 < 260) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 260)) (h69984 : 260 % 69984 ≠ 0) (h8 : 260 % 8 ≠ 0) (h26 : 260 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(260:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨41, 5, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_261 (hpos : 0 < 261) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 261)) (h69984 : 261 % 69984 ≠ 0) (h8 : 261 % 8 ≠ 0) (h26 : 261 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(261:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨17, 3, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_262 (hpos : 0 < 262) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 262)) (h69984 : 262 % 69984 ≠ 0) (h8 : 262 % 8 ≠ 0) (h26 : 262 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(262:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨43, 11, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_263 (hpos : 0 < 263) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 263)) (h69984 : 263 % 69984 ≠ 0) (h8 : 263 % 8 ≠ 0) (h26 : 263 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(263:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨144, 18, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_264 (hpos : 0 < 264) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 264)) (h69984 : 264 % 69984 ≠ 0) (h8 : 264 % 8 ≠ 0) (h26 : 264 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(264:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_265 (hpos : 0 < 265) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 265)) (h69984 : 265 % 69984 ≠ 0) (h8 : 265 % 8 ≠ 0) (h26 : 265 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(265:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨17, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_266 (hpos : 0 < 266) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 266)) (h69984 : 266 % 69984 ≠ 0) (h8 : 266 % 8 ≠ 0) (h26 : 266 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(266:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨25, 7, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_267 (hpos : 0 < 267) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 267)) (h69984 : 267 % 69984 ≠ 0) (h8 : 267 % 8 ≠ 0) (h26 : 267 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(267:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨22, 6, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_268 (hpos : 0 < 268) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 268)) (h69984 : 268 % 69984 ≠ 0) (h8 : 268 % 8 ≠ 0) (h26 : 268 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(268:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨40, 11, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_269 (hpos : 0 < 269) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 269)) (h69984 : 269 % 69984 ≠ 0) (h8 : 269 % 8 ≠ 0) (h26 : 269 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(269:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨41, 11, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_270 (hpos : 0 < 270) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 270)) (h69984 : 270 % 69984 ≠ 0) (h8 : 270 % 8 ≠ 0) (h26 : 270 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(270:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨72, 17, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_271 (hpos : 0 < 271) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 271)) (h69984 : 271 % 69984 ≠ 0) (h8 : 271 % 8 ≠ 0) (h26 : 271 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(271:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨28, 8, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_272 (hpos : 0 < 272) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 272)) (h69984 : 272 % 69984 ≠ 0) (h8 : 272 % 8 ≠ 0) (h26 : 272 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(272:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_273 (hpos : 0 < 273) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 273)) (h69984 : 273 % 69984 ≠ 0) (h8 : 273 % 8 ≠ 0) (h26 : 273 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(273:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨88, 15, 8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_274 (hpos : 0 < 274) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 274)) (h69984 : 274 % 69984 ≠ 0) (h8 : 274 % 8 ≠ 0) (h26 : 274 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(274:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨20, 5, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_275 (hpos : 0 < 275) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 275)) (h69984 : 275 % 69984 ≠ 0) (h8 : 275 % 8 ≠ 0) (h26 : 275 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(275:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨170, 4, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_276 (hpos : 0 < 276) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 276)) (h69984 : 276 % 69984 ≠ 0) (h8 : 276 % 8 ≠ 0) (h26 : 276 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(276:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨52, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_277 (hpos : 0 < 277) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 277)) (h69984 : 277 % 69984 ≠ 0) (h8 : 277 % 8 ≠ 0) (h26 : 277 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(277:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨40, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_278 (hpos : 0 < 278) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 278)) (h69984 : 278 % 69984 ≠ 0) (h8 : 278 % 8 ≠ 0) (h26 : 278 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(278:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨22, 5, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_279 (hpos : 0 < 279) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 279)) (h69984 : 279 % 69984 ≠ 0) (h8 : 279 % 8 ≠ 0) (h26 : 279 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(279:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨19, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_280 (hpos : 0 < 280) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 280)) (h69984 : 280 % 69984 ≠ 0) (h8 : 280 % 8 ≠ 0) (h26 : 280 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(280:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_281 (hpos : 0 < 281) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 281)) (h69984 : 281 % 69984 ≠ 0) (h8 : 281 % 8 ≠ 0) (h26 : 281 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(281:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h26
private theorem exists_282 (hpos : 0 < 282) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 282)) (h69984 : 282 % 69984 ≠ 0) (h8 : 282 % 8 ≠ 0) (h26 : 282 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(282:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨3005, 207, 20, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_283 (hpos : 0 < 283) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 283)) (h69984 : 283 % 69984 ≠ 0) (h8 : 283 % 8 ≠ 0) (h26 : 283 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(283:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨53, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_284 (hpos : 0 < 284) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 284)) (h69984 : 284 % 69984 ≠ 0) (h8 : 284 % 8 ≠ 0) (h26 : 284 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(284:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨99, 21, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_285 (hpos : 0 < 285) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 285)) (h69984 : 285 % 69984 ≠ 0) (h8 : 285 % 8 ≠ 0) (h26 : 285 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(285:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨85, 19, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_286 (hpos : 0 < 286) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 286)) (h69984 : 286 % 69984 ≠ 0) (h8 : 286 % 8 ≠ 0) (h26 : 286 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(286:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨1177, 107, 20, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_287 (hpos : 0 < 287) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 287)) (h69984 : 287 % 69984 ≠ 0) (h8 : 287 % 8 ≠ 0) (h26 : 287 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(287:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨17, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_288 (hpos : 0 < 288) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 288)) (h69984 : 288 % 69984 ≠ 0) (h8 : 288 % 8 ≠ 0) (h26 : 288 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(288:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_289 (hpos : 0 < 289) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 289)) (h69984 : 289 % 69984 ≠ 0) (h8 : 289 % 8 ≠ 0) (h26 : 289 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(289:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨54, 11, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_290 (hpos : 0 < 290) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 290)) (h69984 : 290 % 69984 ≠ 0) (h8 : 290 % 8 ≠ 0) (h26 : 290 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(290:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨2358, 177, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_291 (hpos : 0 < 291) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 291)) (h69984 : 291 % 69984 ≠ 0) (h8 : 291 % 8 ≠ 0) (h26 : 291 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(291:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨690, 44, 25, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_292 (hpos : 0 < 292) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 292)) (h69984 : 292 % 69984 ≠ 0) (h8 : 292 % 8 ≠ 0) (h26 : 292 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(292:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨20, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_293 (hpos : 0 < 293) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 293)) (h69984 : 293 % 69984 ≠ 0) (h8 : 293 % 8 ≠ 0) (h26 : 293 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(293:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨24, 3, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_294 (hpos : 0 < 294) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 294)) (h69984 : 294 % 69984 ≠ 0) (h8 : 294 % 8 ≠ 0) (h26 : 294 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(294:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨32, 9, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_295 (hpos : 0 < 295) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 295)) (h69984 : 295 % 69984 ≠ 0) (h8 : 295 % 8 ≠ 0) (h26 : 295 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(295:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨26, 5, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_296 (hpos : 0 < 296) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 296)) (h69984 : 296 % 69984 ≠ 0) (h8 : 296 % 8 ≠ 0) (h26 : 296 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(296:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_297 (hpos : 0 < 297) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 297)) (h69984 : 297 % 69984 ≠ 0) (h8 : 297 % 8 ≠ 0) (h26 : 297 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(297:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨23, 6, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_298 (hpos : 0 < 298) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 298)) (h69984 : 298 % 69984 ≠ 0) (h8 : 298 % 8 ≠ 0) (h26 : 298 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(298:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨2522, 185, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_299 (hpos : 0 < 299) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 299)) (h69984 : 299 % 69984 ≠ 0) (h8 : 299 % 8 ≠ 0) (h26 : 299 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(299:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨54, 6, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_300 (hpos : 0 < 300) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 300)) (h69984 : 300 % 69984 ≠ 0) (h8 : 300 % 8 ≠ 0) (h26 : 300 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(300:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨18, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_151_175 (n : ℕ) (hlo : 151 ≤ n) (hhi : n ≤ 175) (h0 : 0 < n) (h1 : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n)) (h2 : n % 69984 ≠ 0) (h3 : n % 8 ≠ 0) (h4 : n % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 := by
  interval_cases n
  · exact exists_151 h0 h1 h2 h3 h4
  · exact exists_152 h0 h1 h2 h3 h4
  · exact exists_153 h0 h1 h2 h3 h4
  · exact exists_154 h0 h1 h2 h3 h4
  · exact exists_155 h0 h1 h2 h3 h4
  · exact exists_156 h0 h1 h2 h3 h4
  · exact exists_157 h0 h1 h2 h3 h4
  · exact exists_158 h0 h1 h2 h3 h4
  · exact exists_159 h0 h1 h2 h3 h4
  · exact exists_160 h0 h1 h2 h3 h4
  · exact exists_161 h0 h1 h2 h3 h4
  · exact exists_162 h0 h1 h2 h3 h4
  · exact exists_163 h0 h1 h2 h3 h4
  · exact exists_164 h0 h1 h2 h3 h4
  · exact exists_165 h0 h1 h2 h3 h4
  · exact exists_166 h0 h1 h2 h3 h4
  · exact exists_167 h0 h1 h2 h3 h4
  · exact exists_168 h0 h1 h2 h3 h4
  · exact exists_169 h0 h1 h2 h3 h4
  · exact exists_170 h0 h1 h2 h3 h4
  · exact exists_171 h0 h1 h2 h3 h4
  · exact exists_172 h0 h1 h2 h3 h4
  · exact exists_173 h0 h1 h2 h3 h4
  · exact exists_174 h0 h1 h2 h3 h4
  · exact exists_175 h0 h1 h2 h3 h4
private theorem block_176_200 (n : ℕ) (hlo : 176 ≤ n) (hhi : n ≤ 200) (h0 : 0 < n) (h1 : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n)) (h2 : n % 69984 ≠ 0) (h3 : n % 8 ≠ 0) (h4 : n % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 := by
  interval_cases n
  · exact exists_176 h0 h1 h2 h3 h4
  · exact exists_177 h0 h1 h2 h3 h4
  · exact exists_178 h0 h1 h2 h3 h4
  · exact exists_179 h0 h1 h2 h3 h4
  · exact exists_180 h0 h1 h2 h3 h4
  · exact exists_181 h0 h1 h2 h3 h4
  · exact exists_182 h0 h1 h2 h3 h4
  · exact exists_183 h0 h1 h2 h3 h4
  · exact exists_184 h0 h1 h2 h3 h4
  · exact exists_185 h0 h1 h2 h3 h4
  · exact exists_186 h0 h1 h2 h3 h4
  · exact exists_187 h0 h1 h2 h3 h4
  · exact exists_188 h0 h1 h2 h3 h4
  · exact exists_189 h0 h1 h2 h3 h4
  · exact exists_190 h0 h1 h2 h3 h4
  · exact exists_191 h0 h1 h2 h3 h4
  · exact exists_192 h0 h1 h2 h3 h4
  · exact exists_193 h0 h1 h2 h3 h4
  · exact exists_194 h0 h1 h2 h3 h4
  · exact exists_195 h0 h1 h2 h3 h4
  · exact exists_196 h0 h1 h2 h3 h4
  · exact exists_197 h0 h1 h2 h3 h4
  · exact exists_198 h0 h1 h2 h3 h4
  · exact exists_199 h0 h1 h2 h3 h4
  · exact exists_200 h0 h1 h2 h3 h4
private theorem block_201_225 (n : ℕ) (hlo : 201 ≤ n) (hhi : n ≤ 225) (h0 : 0 < n) (h1 : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n)) (h2 : n % 69984 ≠ 0) (h3 : n % 8 ≠ 0) (h4 : n % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 := by
  interval_cases n
  · exact exists_201 h0 h1 h2 h3 h4
  · exact exists_202 h0 h1 h2 h3 h4
  · exact exists_203 h0 h1 h2 h3 h4
  · exact exists_204 h0 h1 h2 h3 h4
  · exact exists_205 h0 h1 h2 h3 h4
  · exact exists_206 h0 h1 h2 h3 h4
  · exact exists_207 h0 h1 h2 h3 h4
  · exact exists_208 h0 h1 h2 h3 h4
  · exact exists_209 h0 h1 h2 h3 h4
  · exact exists_210 h0 h1 h2 h3 h4
  · exact exists_211 h0 h1 h2 h3 h4
  · exact exists_212 h0 h1 h2 h3 h4
  · exact exists_213 h0 h1 h2 h3 h4
  · exact exists_214 h0 h1 h2 h3 h4
  · exact exists_215 h0 h1 h2 h3 h4
  · exact exists_216 h0 h1 h2 h3 h4
  · exact exists_217 h0 h1 h2 h3 h4
  · exact exists_218 h0 h1 h2 h3 h4
  · exact exists_219 h0 h1 h2 h3 h4
  · exact exists_220 h0 h1 h2 h3 h4
  · exact exists_221 h0 h1 h2 h3 h4
  · exact exists_222 h0 h1 h2 h3 h4
  · exact exists_223 h0 h1 h2 h3 h4
  · exact exists_224 h0 h1 h2 h3 h4
  · exact exists_225 h0 h1 h2 h3 h4
private theorem block_226_250 (n : ℕ) (hlo : 226 ≤ n) (hhi : n ≤ 250) (h0 : 0 < n) (h1 : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n)) (h2 : n % 69984 ≠ 0) (h3 : n % 8 ≠ 0) (h4 : n % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 := by
  interval_cases n
  · exact exists_226 h0 h1 h2 h3 h4
  · exact exists_227 h0 h1 h2 h3 h4
  · exact exists_228 h0 h1 h2 h3 h4
  · exact exists_229 h0 h1 h2 h3 h4
  · exact exists_230 h0 h1 h2 h3 h4
  · exact exists_231 h0 h1 h2 h3 h4
  · exact exists_232 h0 h1 h2 h3 h4
  · exact exists_233 h0 h1 h2 h3 h4
  · exact exists_234 h0 h1 h2 h3 h4
  · exact exists_235 h0 h1 h2 h3 h4
  · exact exists_236 h0 h1 h2 h3 h4
  · exact exists_237 h0 h1 h2 h3 h4
  · exact exists_238 h0 h1 h2 h3 h4
  · exact exists_239 h0 h1 h2 h3 h4
  · exact exists_240 h0 h1 h2 h3 h4
  · exact exists_241 h0 h1 h2 h3 h4
  · exact exists_242 h0 h1 h2 h3 h4
  · exact exists_243 h0 h1 h2 h3 h4
  · exact exists_244 h0 h1 h2 h3 h4
  · exact exists_245 h0 h1 h2 h3 h4
  · exact exists_246 h0 h1 h2 h3 h4
  · exact exists_247 h0 h1 h2 h3 h4
  · exact exists_248 h0 h1 h2 h3 h4
  · exact exists_249 h0 h1 h2 h3 h4
  · exact exists_250 h0 h1 h2 h3 h4
private theorem block_251_275 (n : ℕ) (hlo : 251 ≤ n) (hhi : n ≤ 275) (h0 : 0 < n) (h1 : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n)) (h2 : n % 69984 ≠ 0) (h3 : n % 8 ≠ 0) (h4 : n % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 := by
  interval_cases n
  · exact exists_251 h0 h1 h2 h3 h4
  · exact exists_252 h0 h1 h2 h3 h4
  · exact exists_253 h0 h1 h2 h3 h4
  · exact exists_254 h0 h1 h2 h3 h4
  · exact exists_255 h0 h1 h2 h3 h4
  · exact exists_256 h0 h1 h2 h3 h4
  · exact exists_257 h0 h1 h2 h3 h4
  · exact exists_258 h0 h1 h2 h3 h4
  · exact exists_259 h0 h1 h2 h3 h4
  · exact exists_260 h0 h1 h2 h3 h4
  · exact exists_261 h0 h1 h2 h3 h4
  · exact exists_262 h0 h1 h2 h3 h4
  · exact exists_263 h0 h1 h2 h3 h4
  · exact exists_264 h0 h1 h2 h3 h4
  · exact exists_265 h0 h1 h2 h3 h4
  · exact exists_266 h0 h1 h2 h3 h4
  · exact exists_267 h0 h1 h2 h3 h4
  · exact exists_268 h0 h1 h2 h3 h4
  · exact exists_269 h0 h1 h2 h3 h4
  · exact exists_270 h0 h1 h2 h3 h4
  · exact exists_271 h0 h1 h2 h3 h4
  · exact exists_272 h0 h1 h2 h3 h4
  · exact exists_273 h0 h1 h2 h3 h4
  · exact exists_274 h0 h1 h2 h3 h4
  · exact exists_275 h0 h1 h2 h3 h4
private theorem block_276_300 (n : ℕ) (hlo : 276 ≤ n) (hhi : n ≤ 300) (h0 : 0 < n) (h1 : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n)) (h2 : n % 69984 ≠ 0) (h3 : n % 8 ≠ 0) (h4 : n % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 := by
  interval_cases n
  · exact exists_276 h0 h1 h2 h3 h4
  · exact exists_277 h0 h1 h2 h3 h4
  · exact exists_278 h0 h1 h2 h3 h4
  · exact exists_279 h0 h1 h2 h3 h4
  · exact exists_280 h0 h1 h2 h3 h4
  · exact exists_281 h0 h1 h2 h3 h4
  · exact exists_282 h0 h1 h2 h3 h4
  · exact exists_283 h0 h1 h2 h3 h4
  · exact exists_284 h0 h1 h2 h3 h4
  · exact exists_285 h0 h1 h2 h3 h4
  · exact exists_286 h0 h1 h2 h3 h4
  · exact exists_287 h0 h1 h2 h3 h4
  · exact exists_288 h0 h1 h2 h3 h4
  · exact exists_289 h0 h1 h2 h3 h4
  · exact exists_290 h0 h1 h2 h3 h4
  · exact exists_291 h0 h1 h2 h3 h4
  · exact exists_292 h0 h1 h2 h3 h4
  · exact exists_293 h0 h1 h2 h3 h4
  · exact exists_294 h0 h1 h2 h3 h4
  · exact exists_295 h0 h1 h2 h3 h4
  · exact exists_296 h0 h1 h2 h3 h4
  · exact exists_297 h0 h1 h2 h3 h4
  · exact exists_298 h0 h1 h2 h3 h4
  · exact exists_299 h0 h1 h2 h3 h4
  · exact exists_300 h0 h1 h2 h3 h4

private theorem of_range (n : ℕ) (hlo : 151 ≤ n) (hN : n ≤ 300) (h0 : 0 < n) (h1 : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n)) (h2 : n % 69984 ≠ 0) (h3 : n % 8 ≠ 0) (h4 : n % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 := by
  rcases Nat.lt_or_ge n 176 with h176 | h176
  · exact block_151_175 n hlo (Nat.lt_succ_iff.mp h176) h0 h1 h2 h3 h4
  rcases Nat.lt_or_ge n 201 with h201 | h201
  · exact block_176_200 n h176 (Nat.lt_succ_iff.mp h201) h0 h1 h2 h3 h4
  rcases Nat.lt_or_ge n 226 with h226 | h226
  · exact block_201_225 n h201 (Nat.lt_succ_iff.mp h226) h0 h1 h2 h3 h4
  rcases Nat.lt_or_ge n 251 with h251 | h251
  · exact block_226_250 n h226 (Nat.lt_succ_iff.mp h251) h0 h1 h2 h3 h4
  rcases Nat.lt_or_ge n 276 with h276 | h276
  · exact block_251_275 n h251 (Nat.lt_succ_iff.mp h276) h0 h1 h2 h3 h4
  exact block_276_300 n h276 hN h0 h1 h2 h3 h4

def H1 : Prop := ∀ n : ℕ, 150 < n → n ≤ 300 → 0 < n → (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n) → n % 69984 ≠ 0 → n % 8 ≠ 0 → n % 26 ≠ 21 → ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4

def H2 : Prop := ∀ n : ℕ, 300 < n → 0 < n → (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n) → n % 69984 ≠ 0 → n % 8 ≠ 0 → n % 26 ≠ 21 → ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1 h2 h3 h4
  have hl : 151 ≤ n := by omega
  exact of_range n hl hhi h0 h1 h2 h3 h4

theorem main : H1 → H2 → OMA.R_oeis_a266364_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0 a1 a2 a3 a4
  by_cases hle : n ≤ 300
  · exact h1 n hlo hle a0 a1 a2 a3 a4
  · exact h2 n (by omega) a0 a1 a2 a3 a4

end OMA.R_oeis_a266364_R1_H2_R1_H2_R1
