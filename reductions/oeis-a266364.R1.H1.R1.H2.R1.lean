import OMAReductions.R_oeis_a266364_R1_H1_R1
import Mathlib

/-! Threshold split for H2 of oeis-a266364.R1.H1.R1 at n = 300 (cases in [151, 300]). -/

namespace OMA.R_oeis_a266364_R1_H1_R1_H2_R1

private theorem exists_151 (hpos : 0 < 151) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 151)) (h69984 : 151 % 69984 ≠ 0) (h64 : 151 % 64 ≠ 0) (h22a : 151 % 22 ≠ 1) (h22b : 151 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (151:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h22b
private theorem exists_152 (hpos : 0 < 152) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 152)) (h69984 : 152 % 69984 ≠ 0) (h64 : 152 % 64 ≠ 0) (h22a : 152 % 22 ≠ 1) (h22b : 152 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (152:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨19, 8, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_153 (hpos : 0 < 153) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 153)) (h69984 : 153 % 69984 ≠ 0) (h64 : 153 % 64 ≠ 0) (h22a : 153 % 22 ≠ 1) (h22b : 153 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (153:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨8, 6, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_154 (hpos : 0 < 154) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 154)) (h69984 : 154 % 69984 ≠ 0) (h64 : 154 % 64 ≠ 0) (h22a : 154 % 22 ≠ 1) (h22b : 154 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (154:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨24, 9, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_155 (hpos : 0 < 155) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 155)) (h69984 : 155 % 69984 ≠ 0) (h64 : 155 % 64 ≠ 0) (h22a : 155 % 22 ≠ 1) (h22b : 155 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (155:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h22a
private theorem exists_156 (hpos : 0 < 156) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 156)) (h69984 : 156 % 69984 ≠ 0) (h64 : 156 % 64 ≠ 0) (h22a : 156 % 22 ≠ 1) (h22b : 156 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (156:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨15, 5, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_157 (hpos : 0 < 157) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 157)) (h69984 : 157 % 69984 ≠ 0) (h64 : 157 % 64 ≠ 0) (h22a : 157 % 22 ≠ 1) (h22b : 157 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (157:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨7, 5, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_158 (hpos : 0 < 158) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 158)) (h69984 : 158 % 69984 ≠ 0) (h64 : 158 % 64 ≠ 0) (h22a : 158 % 22 ≠ 1) (h22b : 158 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (158:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨21, 7, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_159 (hpos : 0 < 159) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 159)) (h69984 : 159 % 69984 ≠ 0) (h64 : 159 % 64 ≠ 0) (h22a : 159 % 22 ≠ 1) (h22b : 159 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (159:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨51, 14, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_160 (hpos : 0 < 160) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 160)) (h69984 : 160 % 69984 ≠ 0) (h64 : 160 % 64 ≠ 0) (h22a : 160 % 22 ≠ 1) (h22b : 160 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (160:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨23, 4, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_161 (hpos : 0 < 161) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 161)) (h69984 : 161 % 69984 ≠ 0) (h64 : 161 % 64 ≠ 0) (h22a : 161 % 22 ≠ 1) (h22b : 161 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (161:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨48, 4, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_162 (hpos : 0 < 162) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 162)) (h69984 : 162 % 69984 ≠ 0) (h64 : 162 % 64 ≠ 0) (h22a : 162 % 22 ≠ 1) (h22b : 162 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (162:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨11, 3, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_163 (hpos : 0 < 163) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 163)) (h69984 : 163 % 69984 ≠ 0) (h64 : 163 % 64 ≠ 0) (h22a : 163 % 22 ≠ 1) (h22b : 163 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (163:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨14, 7, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_164 (hpos : 0 < 164) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 164)) (h69984 : 164 % 69984 ≠ 0) (h64 : 164 % 64 ≠ 0) (h22a : 164 % 22 ≠ 1) (h22b : 164 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (164:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨10, 2, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_165 (hpos : 0 < 165) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 165)) (h69984 : 165 % 69984 ≠ 0) (h64 : 165 % 64 ≠ 0) (h22a : 165 % 22 ≠ 1) (h22b : 165 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (165:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨26, 6, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_166 (hpos : 0 < 166) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 166)) (h69984 : 166 % 69984 ≠ 0) (h64 : 166 % 64 ≠ 0) (h22a : 166 % 22 ≠ 1) (h22b : 166 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (166:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨2315, 175, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_167 (hpos : 0 < 167) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 167)) (h69984 : 167 % 69984 ≠ 0) (h64 : 167 % 64 ≠ 0) (h22a : 167 % 22 ≠ 1) (h22b : 167 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (167:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨19, 8, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_168 (hpos : 0 < 168) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 168)) (h69984 : 168 % 69984 ≠ 0) (h64 : 168 % 64 ≠ 0) (h22a : 168 % 22 ≠ 1) (h22b : 168 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (168:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨7, 6, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_169 (hpos : 0 < 169) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 169)) (h69984 : 169 % 69984 ≠ 0) (h64 : 169 % 64 ≠ 0) (h22a : 169 % 22 ≠ 1) (h22b : 169 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (169:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨24, 9, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_170 (hpos : 0 < 170) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 170)) (h69984 : 170 % 69984 ≠ 0) (h64 : 170 % 64 ≠ 0) (h22a : 170 % 22 ≠ 1) (h22b : 170 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (170:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨6, 5, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_171 (hpos : 0 < 171) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 171)) (h69984 : 171 % 69984 ≠ 0) (h64 : 171 % 64 ≠ 0) (h22a : 171 % 22 ≠ 1) (h22b : 171 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (171:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨291, 11, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_172 (hpos : 0 < 172) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 172)) (h69984 : 172 % 69984 ≠ 0) (h64 : 172 % 64 ≠ 0) (h22a : 172 % 22 ≠ 1) (h22b : 172 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (172:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨118, 16, 10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_173 (hpos : 0 < 173) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 173)) (h69984 : 173 % 69984 ≠ 0) (h64 : 173 % 64 ≠ 0) (h22a : 173 % 22 ≠ 1) (h22b : 173 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (173:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h22b
private theorem exists_174 (hpos : 0 < 174) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 174)) (h69984 : 174 % 69984 ≠ 0) (h64 : 174 % 64 ≠ 0) (h22a : 174 % 22 ≠ 1) (h22b : 174 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (174:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨24, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_175 (hpos : 0 < 175) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 175)) (h69984 : 175 % 69984 ≠ 0) (h64 : 175 % 64 ≠ 0) (h22a : 175 % 22 ≠ 1) (h22b : 175 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (175:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨13, 7, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_176 (hpos : 0 < 176) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 176)) (h69984 : 176 % 69984 ≠ 0) (h64 : 176 % 64 ≠ 0) (h22a : 176 % 22 ≠ 1) (h22b : 176 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (176:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨9, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_177 (hpos : 0 < 177) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 177)) (h69984 : 177 % 69984 ≠ 0) (h64 : 177 % 64 ≠ 0) (h22a : 177 % 22 ≠ 1) (h22b : 177 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (177:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h22a
private theorem exists_178 (hpos : 0 < 178) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 178)) (h69984 : 178 % 69984 ≠ 0) (h64 : 178 % 64 ≠ 0) (h22a : 178 % 22 ≠ 1) (h22b : 178 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (178:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨577, 11, 24, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_179 (hpos : 0 < 179) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 179)) (h69984 : 179 % 69984 ≠ 0) (h64 : 179 % 64 ≠ 0) (h22a : 179 % 22 ≠ 1) (h22b : 179 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (179:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨342, 23, 18, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_180 (hpos : 0 < 180) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 180)) (h69984 : 180 % 69984 ≠ 0) (h64 : 180 % 64 ≠ 0) (h22a : 180 % 22 ≠ 1) (h22b : 180 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (180:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨46, 10, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_181 (hpos : 0 < 181) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 181)) (h69984 : 181 % 69984 ≠ 0) (h64 : 181 % 64 ≠ 0) (h22a : 181 % 22 ≠ 1) (h22b : 181 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (181:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨5, 5, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_182 (hpos : 0 < 182) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 182)) (h69984 : 182 % 69984 ≠ 0) (h64 : 182 % 64 ≠ 0) (h22a : 182 % 22 ≠ 1) (h22b : 182 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (182:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨67, 15, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_183 (hpos : 0 < 183) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 183)) (h69984 : 183 % 69984 ≠ 0) (h64 : 183 % 64 ≠ 0) (h22a : 183 % 22 ≠ 1) (h22b : 183 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (183:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨7, 6, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_184 (hpos : 0 < 184) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 184)) (h69984 : 184 % 69984 ≠ 0) (h64 : 184 % 64 ≠ 0) (h22a : 184 % 22 ≠ 1) (h22b : 184 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (184:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨28, 7, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_185 (hpos : 0 < 185) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 185)) (h69984 : 185 % 69984 ≠ 0) (h64 : 185 % 64 ≠ 0) (h22a : 185 % 22 ≠ 1) (h22b : 185 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (185:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨14, 5, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_186 (hpos : 0 < 186) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 186)) (h69984 : 186 % 69984 ≠ 0) (h64 : 186 % 64 ≠ 0) (h22a : 186 % 22 ≠ 1) (h22b : 186 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (186:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨154, 21, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_187 (hpos : 0 < 187) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 187)) (h69984 : 187 % 69984 ≠ 0) (h64 : 187 % 64 ≠ 0) (h22a : 187 % 22 ≠ 1) (h22b : 187 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (187:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨35, 11, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_188 (hpos : 0 < 188) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 188)) (h69984 : 188 % 69984 ≠ 0) (h64 : 188 % 64 ≠ 0) (h22a : 188 % 22 ≠ 1) (h22b : 188 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (188:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨45, 13, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_189 (hpos : 0 < 189) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 189)) (h69984 : 189 % 69984 ≠ 0) (h64 : 189 % 64 ≠ 0) (h22a : 189 % 22 ≠ 1) (h22b : 189 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (189:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨18, 8, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_190 (hpos : 0 < 190) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 190)) (h69984 : 190 % 69984 ≠ 0) (h64 : 190 % 64 ≠ 0) (h22a : 190 % 22 ≠ 1) (h22b : 190 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (190:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨4, 5, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_191 (hpos : 0 < 191) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 191)) (h69984 : 191 % 69984 ≠ 0) (h64 : 191 % 64 ≠ 0) (h22a : 191 % 22 ≠ 1) (h22b : 191 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (191:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨34, 11, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_192 (hpos : 0 < 192) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 192)) (h69984 : 192 % 69984 ≠ 0) (h64 : 192 % 64 ≠ 0) (h22a : 192 % 22 ≠ 1) (h22b : 192 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (192:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h64
private theorem exists_193 (hpos : 0 < 193) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 193)) (h69984 : 193 % 69984 ≠ 0) (h64 : 193 % 64 ≠ 0) (h22a : 193 % 22 ≠ 1) (h22b : 193 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (193:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨8, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_194 (hpos : 0 < 194) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 194)) (h69984 : 194 % 69984 ≠ 0) (h64 : 194 % 64 ≠ 0) (h22a : 194 % 22 ≠ 1) (h22b : 194 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (194:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨1141, 99, 24, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_195 (hpos : 0 < 195) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 195)) (h69984 : 195 % 69984 ≠ 0) (h64 : 195 % 64 ≠ 0) (h22a : 195 % 22 ≠ 1) (h22b : 195 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (195:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h22b
private theorem exists_196 (hpos : 0 < 196) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 196)) (h69984 : 196 % 69984 ≠ 0) (h64 : 196 % 64 ≠ 0) (h22a : 196 % 22 ≠ 1) (h22b : 196 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (196:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨6, 6, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_197 (hpos : 0 < 197) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 197)) (h69984 : 197 % 69984 ≠ 0) (h64 : 197 % 64 ≠ 0) (h22a : 197 % 22 ≠ 1) (h22b : 197 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (197:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨3, 5, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_198 (hpos : 0 < 198) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 198)) (h69984 : 198 % 69984 ≠ 0) (h64 : 198 % 64 ≠ 0) (h22a : 198 % 22 ≠ 1) (h22b : 198 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (198:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨34, 9, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_199 (hpos : 0 < 199) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 199)) (h69984 : 199 % 69984 ≠ 0) (h64 : 199 % 64 ≠ 0) (h22a : 199 % 22 ≠ 1) (h22b : 199 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (199:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h22a
private theorem exists_200 (hpos : 0 < 200) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 200)) (h69984 : 200 % 69984 ≠ 0) (h64 : 200 % 64 ≠ 0) (h22a : 200 % 22 ≠ 1) (h22b : 200 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (200:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨8, 2, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_201 (hpos : 0 < 201) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 201)) (h69984 : 201 % 69984 ≠ 0) (h64 : 201 % 64 ≠ 0) (h22a : 201 % 22 ≠ 1) (h22b : 201 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (201:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨4, 6, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_202 (hpos : 0 < 202) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 202)) (h69984 : 202 % 69984 ≠ 0) (h64 : 202 % 64 ≠ 0) (h22a : 202 % 22 ≠ 1) (h22b : 202 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (202:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨2, 5, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_203 (hpos : 0 < 203) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 203)) (h69984 : 203 % 69984 ≠ 0) (h64 : 203 % 64 ≠ 0) (h22a : 203 % 22 ≠ 1) (h22b : 203 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (203:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨6483, 331, 49, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_204 (hpos : 0 < 204) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 204)) (h69984 : 204 % 69984 ≠ 0) (h64 : 204 % 64 ≠ 0) (h22a : 204 % 22 ≠ 1) (h22b : 204 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (204:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨18, 8, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_205 (hpos : 0 < 205) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 205)) (h69984 : 205 % 69984 ≠ 0) (h64 : 205 % 64 ≠ 0) (h22a : 205 % 22 ≠ 1) (h22b : 205 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (205:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨1, 5, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_206 (hpos : 0 < 206) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 206)) (h69984 : 206 % 69984 ≠ 0) (h64 : 206 % 64 ≠ 0) (h22a : 206 % 22 ≠ 1) (h22b : 206 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (206:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨1354, 113, 25, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_207 (hpos : 0 < 207) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 207)) (h69984 : 207 % 69984 ≠ 0) (h64 : 207 % 64 ≠ 0) (h22a : 207 % 22 ≠ 1) (h22b : 207 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (207:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨5, 6, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_208 (hpos : 0 < 208) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 208)) (h69984 : 208 % 69984 ≠ 0) (h64 : 208 % 64 ≠ 0) (h22a : 208 % 22 ≠ 1) (h22b : 208 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (208:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨3, 6, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_209 (hpos : 0 < 209) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 209)) (h69984 : 209 % 69984 ≠ 0) (h64 : 209 % 64 ≠ 0) (h22a : 209 % 22 ≠ 1) (h22b : 209 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (209:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨40, 12, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_210 (hpos : 0 < 210) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 210)) (h69984 : 210 % 69984 ≠ 0) (h64 : 210 % 64 ≠ 0) (h22a : 210 % 22 ≠ 1) (h22b : 210 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (210:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨858, 77, 23, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_211 (hpos : 0 < 211) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 211)) (h69984 : 211 % 69984 ≠ 0) (h64 : 211 % 64 ≠ 0) (h22a : 211 % 22 ≠ 1) (h22b : 211 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (211:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨21, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_212 (hpos : 0 < 212) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 212)) (h69984 : 212 % 69984 ≠ 0) (h64 : 212 % 64 ≠ 0) (h22a : 212 % 22 ≠ 1) (h22b : 212 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (212:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨13, 5, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_213 (hpos : 0 < 213) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 213)) (h69984 : 213 % 69984 ≠ 0) (h64 : 213 % 64 ≠ 0) (h22a : 213 % 22 ≠ 1) (h22b : 213 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (213:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨2, 6, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_214 (hpos : 0 < 214) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 214)) (h69984 : 214 % 69984 ≠ 0) (h64 : 214 % 64 ≠ 0) (h22a : 214 % 22 ≠ 1) (h22b : 214 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (214:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨54, 9, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_215 (hpos : 0 < 215) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 215)) (h69984 : 215 % 69984 ≠ 0) (h64 : 215 % 64 ≠ 0) (h22a : 215 % 22 ≠ 1) (h22b : 215 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (215:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨7, 2, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_216 (hpos : 0 < 216) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 216)) (h69984 : 216 % 69984 ≠ 0) (h64 : 216 % 64 ≠ 0) (h22a : 216 % 22 ≠ 1) (h22b : 216 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (216:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨1, 6, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_217 (hpos : 0 < 217) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 217)) (h69984 : 217 % 69984 ≠ 0) (h64 : 217 % 64 ≠ 0) (h22a : 217 % 22 ≠ 1) (h22b : 217 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (217:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h22b
private theorem exists_218 (hpos : 0 < 218) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 218)) (h69984 : 218 % 69984 ≠ 0) (h64 : 218 % 64 ≠ 0) (h22a : 218 % 22 ≠ 1) (h22b : 218 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (218:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨37, 11, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_219 (hpos : 0 < 219) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 219)) (h69984 : 219 % 69984 ≠ 0) (h64 : 219 % 64 ≠ 0) (h22a : 219 % 22 ≠ 1) (h22b : 219 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (219:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨8, 3, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_220 (hpos : 0 < 220) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 220)) (h69984 : 220 % 69984 ≠ 0) (h64 : 220 % 64 ≠ 0) (h22a : 220 % 22 ≠ 1) (h22b : 220 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (220:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨10, 4, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_221 (hpos : 0 < 221) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 221)) (h69984 : 221 % 69984 ≠ 0) (h64 : 221 % 64 ≠ 0) (h22a : 221 % 22 ≠ 1) (h22b : 221 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (221:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h22a
private theorem exists_222 (hpos : 0 < 222) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 222)) (h69984 : 222 % 69984 ≠ 0) (h64 : 222 % 64 ≠ 0) (h22a : 222 % 22 ≠ 1) (h22b : 222 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (222:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨48, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_223 (hpos : 0 < 223) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 223)) (h69984 : 223 % 69984 ≠ 0) (h64 : 223 % 64 ≠ 0) (h22a : 223 % 22 ≠ 1) (h22b : 223 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (223:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨3, 6, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_224 (hpos : 0 < 224) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 224)) (h69984 : 224 % 69984 ≠ 0) (h64 : 224 % 64 ≠ 0) (h22a : 224 % 22 ≠ 1) (h22b : 224 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (224:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨17, 8, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_225 (hpos : 0 < 225) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 225)) (h69984 : 225 % 69984 ≠ 0) (h64 : 225 % 64 ≠ 0) (h22a : 225 % 22 ≠ 1) (h22b : 225 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (225:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨80, 4, 9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_226 (hpos : 0 < 226) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 226)) (h69984 : 226 % 69984 ≠ 0) (h64 : 226 % 64 ≠ 0) (h22a : 226 % 22 ≠ 1) (h22b : 226 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (226:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨20, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_227 (hpos : 0 < 227) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 227)) (h69984 : 227 % 69984 ≠ 0) (h64 : 227 % 64 ≠ 0) (h22a : 227 % 22 ≠ 1) (h22b : 227 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (227:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨868, 75, 24, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_228 (hpos : 0 < 228) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 228)) (h69984 : 228 % 69984 ≠ 0) (h64 : 228 % 64 ≠ 0) (h22a : 228 % 22 ≠ 1) (h22b : 228 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (228:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨2, 6, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_229 (hpos : 0 < 229) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 229)) (h69984 : 229 % 69984 ≠ 0) (h64 : 229 % 64 ≠ 0) (h22a : 229 % 22 ≠ 1) (h22b : 229 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (229:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨586, 70, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_230 (hpos : 0 < 230) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 230)) (h69984 : 230 % 69984 ≠ 0) (h64 : 230 % 64 ≠ 0) (h22a : 230 % 22 ≠ 1) (h22b : 230 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (230:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨1696, 125, 31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_231 (hpos : 0 < 231) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 231)) (h69984 : 231 % 69984 ≠ 0) (h64 : 231 % 64 ≠ 0) (h22a : 231 % 22 ≠ 1) (h22b : 231 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (231:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨1, 6, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_232 (hpos : 0 < 232) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 232)) (h69984 : 232 % 69984 ≠ 0) (h64 : 232 % 64 ≠ 0) (h22a : 232 % 22 ≠ 1) (h22b : 232 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (232:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨5, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_233 (hpos : 0 < 233) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 233)) (h69984 : 233 % 69984 ≠ 0) (h64 : 233 % 64 ≠ 0) (h22a : 233 % 22 ≠ 1) (h22b : 233 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (233:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨8, 6, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_234 (hpos : 0 < 234) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 234)) (h69984 : 234 % 69984 ≠ 0) (h64 : 234 % 64 ≠ 0) (h22a : 234 % 22 ≠ 1) (h22b : 234 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (234:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨7, 3, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_235 (hpos : 0 < 235) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 235)) (h69984 : 235 % 69984 ≠ 0) (h64 : 235 % 64 ≠ 0) (h22a : 235 % 22 ≠ 1) (h22b : 235 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (235:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨95, 19, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_236 (hpos : 0 < 236) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 236)) (h69984 : 236 % 69984 ≠ 0) (h64 : 236 % 64 ≠ 0) (h22a : 236 % 22 ≠ 1) (h22b : 236 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (236:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨122, 24, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_237 (hpos : 0 < 237) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 237)) (h69984 : 237 % 69984 ≠ 0) (h64 : 237 % 64 ≠ 0) (h22a : 237 % 22 ≠ 1) (h22b : 237 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (237:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨12, 5, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_238 (hpos : 0 < 238) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 238)) (h69984 : 238 % 69984 ≠ 0) (h64 : 238 % 64 ≠ 0) (h22a : 238 % 22 ≠ 1) (h22b : 238 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (238:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨11, 7, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_239 (hpos : 0 < 239) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 239)) (h69984 : 239 % 69984 ≠ 0) (h64 : 239 % 64 ≠ 0) (h22a : 239 % 22 ≠ 1) (h22b : 239 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (239:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h22b
private theorem exists_240 (hpos : 0 < 240) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 240)) (h69984 : 240 % 69984 ≠ 0) (h64 : 240 % 64 ≠ 0) (h22a : 240 % 22 ≠ 1) (h22b : 240 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (240:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨29, 10, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_241 (hpos : 0 < 241) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 241)) (h69984 : 241 % 69984 ≠ 0) (h64 : 241 % 64 ≠ 0) (h22a : 241 % 22 ≠ 1) (h22b : 241 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (241:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨4, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_242 (hpos : 0 < 242) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 242)) (h69984 : 242 % 69984 ≠ 0) (h64 : 242 % 64 ≠ 0) (h22a : 242 % 22 ≠ 1) (h22b : 242 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (242:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨66, 13, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_243 (hpos : 0 < 243) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 243)) (h69984 : 243 % 69984 ≠ 0) (h64 : 243 % 64 ≠ 0) (h22a : 243 % 22 ≠ 1) (h22b : 243 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (243:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h22a
private theorem exists_244 (hpos : 0 < 244) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 244)) (h69984 : 244 % 69984 ≠ 0) (h64 : 244 % 64 ≠ 0) (h22a : 244 % 22 ≠ 1) (h22b : 244 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (244:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨10, 7, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_245 (hpos : 0 < 245) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 245)) (h69984 : 245 % 69984 ≠ 0) (h64 : 245 % 64 ≠ 0) (h22a : 245 % 22 ≠ 1) (h22b : 245 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (245:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨50, 14, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_246 (hpos : 0 < 246) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 246)) (h69984 : 246 % 69984 ≠ 0) (h64 : 246 % 64 ≠ 0) (h22a : 246 % 22 ≠ 1) (h22b : 246 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (246:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨22, 9, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_247 (hpos : 0 < 247) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 247)) (h69984 : 247 % 69984 ≠ 0) (h64 : 247 % 64 ≠ 0) (h22a : 247 % 22 ≠ 1) (h22b : 247 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (247:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨6, 3, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_248 (hpos : 0 < 248) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 248)) (h69984 : 248 % 69984 ≠ 0) (h64 : 248 % 64 ≠ 0) (h22a : 248 % 22 ≠ 1) (h22b : 248 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (248:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨3, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_249 (hpos : 0 < 249) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 249)) (h69984 : 249 % 69984 ≠ 0) (h64 : 249 % 64 ≠ 0) (h22a : 249 % 22 ≠ 1) (h22b : 249 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (249:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨120, 2, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_250 (hpos : 0 < 250) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 250)) (h69984 : 250 % 69984 ≠ 0) (h64 : 250 % 64 ≠ 0) (h22a : 250 % 22 ≠ 1) (h22b : 250 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (250:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨124, 25, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_251 (hpos : 0 < 251) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 251)) (h69984 : 251 % 69984 ≠ 0) (h64 : 251 % 64 ≠ 0) (h22a : 251 % 22 ≠ 1) (h22b : 251 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (251:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨59, 11, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_252 (hpos : 0 < 252) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 252)) (h69984 : 252 % 69984 ≠ 0) (h64 : 252 % 64 ≠ 0) (h22a : 252 % 22 ≠ 1) (h22b : 252 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (252:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨20, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_253 (hpos : 0 < 253) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 253)) (h69984 : 253 % 69984 ≠ 0) (h64 : 253 % 64 ≠ 0) (h22a : 253 % 22 ≠ 1) (h22b : 253 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (253:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨2, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_254 (hpos : 0 < 254) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 254)) (h69984 : 254 % 69984 ≠ 0) (h64 : 254 % 64 ≠ 0) (h22a : 254 % 22 ≠ 1) (h22b : 254 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (254:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨337, 47, 10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_255 (hpos : 0 < 255) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 255)) (h69984 : 255 % 69984 ≠ 0) (h64 : 255 % 64 ≠ 0) (h22a : 255 % 22 ≠ 1) (h22b : 255 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (255:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨3, 2, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_256 (hpos : 0 < 256) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 256)) (h69984 : 256 % 69984 ≠ 0) (h64 : 256 % 64 ≠ 0) (h22a : 256 % 22 ≠ 1) (h22b : 256 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (256:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h64
private theorem exists_257 (hpos : 0 < 257) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 257)) (h69984 : 257 % 69984 ≠ 0) (h64 : 257 % 64 ≠ 0) (h22a : 257 % 22 ≠ 1) (h22b : 257 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (257:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨16, 8, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_258 (hpos : 0 < 258) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 258)) (h69984 : 258 % 69984 ≠ 0) (h64 : 258 % 64 ≠ 0) (h22a : 258 % 22 ≠ 1) (h22b : 258 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (258:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨5, 3, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_259 (hpos : 0 < 259) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 259)) (h69984 : 259 % 69984 ≠ 0) (h64 : 259 % 64 ≠ 0) (h22a : 259 % 22 ≠ 1) (h22b : 259 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (259:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨10, 7, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_260 (hpos : 0 < 260) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 260)) (h69984 : 260 % 69984 ≠ 0) (h64 : 260 % 64 ≠ 0) (h22a : 260 % 22 ≠ 1) (h22b : 260 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (260:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨2, 2, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_261 (hpos : 0 < 261) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 261)) (h69984 : 261 % 69984 ≠ 0) (h64 : 261 % 64 ≠ 0) (h22a : 261 % 22 ≠ 1) (h22b : 261 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (261:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h22b
private theorem exists_262 (hpos : 0 < 262) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 262)) (h69984 : 262 % 69984 ≠ 0) (h64 : 262 % 64 ≠ 0) (h22a : 262 % 22 ≠ 1) (h22b : 262 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (262:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨44, 13, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_263 (hpos : 0 < 263) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 263)) (h69984 : 263 % 69984 ≠ 0) (h64 : 263 % 64 ≠ 0) (h22a : 263 % 22 ≠ 1) (h22b : 263 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (263:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨1, 2, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_264 (hpos : 0 < 264) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 264)) (h69984 : 264 % 69984 ≠ 0) (h64 : 264 % 64 ≠ 0) (h22a : 264 % 22 ≠ 1) (h22b : 264 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (264:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨247, 22, 15, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_265 (hpos : 0 < 265) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 265)) (h69984 : 265 % 69984 ≠ 0) (h64 : 265 % 64 ≠ 0) (h22a : 265 % 22 ≠ 1) (h22b : 265 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (265:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h22a
private theorem exists_266 (hpos : 0 < 266) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 266)) (h69984 : 266 % 69984 ≠ 0) (h64 : 266 % 64 ≠ 0) (h22a : 266 % 22 ≠ 1) (h22b : 266 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (266:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨22, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_267 (hpos : 0 < 267) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 267)) (h69984 : 267 % 69984 ≠ 0) (h64 : 267 % 64 ≠ 0) (h22a : 267 % 22 ≠ 1) (h22b : 267 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (267:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨4, 3, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_268 (hpos : 0 < 268) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 268)) (h69984 : 268 % 69984 ≠ 0) (h64 : 268 % 64 ≠ 0) (h22a : 268 % 22 ≠ 1) (h22b : 268 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (268:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨62, 16, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_269 (hpos : 0 < 269) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 269)) (h69984 : 269 % 69984 ≠ 0) (h64 : 269 % 64 ≠ 0) (h22a : 269 % 22 ≠ 1) (h22b : 269 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (269:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨18, 8, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_270 (hpos : 0 < 270) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 270)) (h69984 : 270 % 69984 ≠ 0) (h64 : 270 % 64 ≠ 0) (h22a : 270 % 22 ≠ 1) (h22b : 270 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (270:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨37, 7, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_271 (hpos : 0 < 271) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 271)) (h69984 : 271 % 69984 ≠ 0) (h64 : 271 % 64 ≠ 0) (h22a : 271 % 22 ≠ 1) (h22b : 271 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (271:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨7, 4, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_272 (hpos : 0 < 272) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 272)) (h69984 : 272 % 69984 ≠ 0) (h64 : 272 % 64 ≠ 0) (h22a : 272 % 22 ≠ 1) (h22b : 272 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (272:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨5, 6, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_273 (hpos : 0 < 273) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 273)) (h69984 : 273 % 69984 ≠ 0) (h64 : 273 % 64 ≠ 0) (h22a : 273 % 22 ≠ 1) (h22b : 273 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (273:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨32, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_274 (hpos : 0 < 274) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 274)) (h69984 : 274 % 69984 ≠ 0) (h64 : 274 % 64 ≠ 0) (h22a : 274 % 22 ≠ 1) (h22b : 274 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (274:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨3, 3, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_275 (hpos : 0 < 275) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 275)) (h69984 : 275 % 69984 ≠ 0) (h64 : 275 % 64 ≠ 0) (h22a : 275 % 22 ≠ 1) (h22b : 275 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (275:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨18, 7, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_276 (hpos : 0 < 276) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 276)) (h69984 : 276 % 69984 ≠ 0) (h64 : 276 % 64 ≠ 0) (h22a : 276 % 22 ≠ 1) (h22b : 276 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (276:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨14, 6, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_277 (hpos : 0 < 277) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 277)) (h69984 : 277 % 69984 ≠ 0) (h64 : 277 % 64 ≠ 0) (h22a : 277 % 22 ≠ 1) (h22b : 277 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (277:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨44, 13, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_278 (hpos : 0 < 278) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 278)) (h69984 : 278 % 69984 ≠ 0) (h64 : 278 % 64 ≠ 0) (h22a : 278 % 22 ≠ 1) (h22b : 278 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (278:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨9, 7, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_279 (hpos : 0 < 279) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 279)) (h69984 : 279 % 69984 ≠ 0) (h64 : 279 % 64 ≠ 0) (h22a : 279 % 22 ≠ 1) (h22b : 279 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (279:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨2, 3, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_280 (hpos : 0 < 280) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 280)) (h69984 : 280 % 69984 ≠ 0) (h64 : 280 % 64 ≠ 0) (h22a : 280 % 22 ≠ 1) (h22b : 280 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (280:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨8, 7, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_281 (hpos : 0 < 281) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 281)) (h69984 : 281 % 69984 ≠ 0) (h64 : 281 % 64 ≠ 0) (h22a : 281 % 22 ≠ 1) (h22b : 281 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (281:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨4, 6, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_282 (hpos : 0 < 282) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 282)) (h69984 : 282 % 69984 ≠ 0) (h64 : 282 % 64 ≠ 0) (h22a : 282 % 22 ≠ 1) (h22b : 282 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (282:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨1, 3, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_283 (hpos : 0 < 283) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 283)) (h69984 : 283 % 69984 ≠ 0) (h64 : 283 % 64 ≠ 0) (h22a : 283 % 22 ≠ 1) (h22b : 283 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (283:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h22b
private theorem exists_284 (hpos : 0 < 284) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 284)) (h69984 : 284 % 69984 ≠ 0) (h64 : 284 % 64 ≠ 0) (h22a : 284 % 22 ≠ 1) (h22b : 284 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (284:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨6, 4, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_285 (hpos : 0 < 285) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 285)) (h69984 : 285 % 69984 ≠ 0) (h64 : 285 % 64 ≠ 0) (h22a : 285 % 22 ≠ 1) (h22b : 285 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (285:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨38, 12, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_286 (hpos : 0 < 286) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 286)) (h69984 : 286 % 69984 ≠ 0) (h64 : 286 % 64 ≠ 0) (h22a : 286 % 22 ≠ 1) (h22b : 286 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (286:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨46, 1, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_287 (hpos : 0 < 287) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 287)) (h69984 : 287 % 69984 ≠ 0) (h64 : 287 % 64 ≠ 0) (h22a : 287 % 22 ≠ 1) (h22b : 287 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (287:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h22a
private theorem exists_288 (hpos : 0 < 288) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 288)) (h69984 : 288 % 69984 ≠ 0) (h64 : 288 % 64 ≠ 0) (h22a : 288 % 22 ≠ 1) (h22b : 288 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (288:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨3, 6, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_289 (hpos : 0 < 289) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 289)) (h69984 : 289 % 69984 ≠ 0) (h64 : 289 % 64 ≠ 0) (h22a : 289 % 22 ≠ 1) (h22b : 289 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (289:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨20, 4, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_290 (hpos : 0 < 290) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 290)) (h69984 : 290 % 69984 ≠ 0) (h64 : 290 % 64 ≠ 0) (h22a : 290 % 22 ≠ 1) (h22b : 290 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (290:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨68, 17, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_291 (hpos : 0 < 291) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 291)) (h69984 : 291 % 69984 ≠ 0) (h64 : 291 % 64 ≠ 0) (h22a : 291 % 22 ≠ 1) (h22b : 291 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (291:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨19, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_292 (hpos : 0 < 292) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 292)) (h69984 : 292 % 69984 ≠ 0) (h64 : 292 % 64 ≠ 0) (h22a : 292 % 22 ≠ 1) (h22b : 292 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (292:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨26, 7, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_293 (hpos : 0 < 293) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 293)) (h69984 : 293 % 69984 ≠ 0) (h64 : 293 % 64 ≠ 0) (h22a : 293 % 22 ≠ 1) (h22b : 293 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (293:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨2, 6, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_294 (hpos : 0 < 294) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 294)) (h69984 : 294 % 69984 ≠ 0) (h64 : 294 % 64 ≠ 0) (h22a : 294 % 22 ≠ 1) (h22b : 294 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (294:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨92, 13, 9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_295 (hpos : 0 < 295) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 295)) (h69984 : 295 % 69984 ≠ 0) (h64 : 295 % 64 ≠ 0) (h22a : 295 % 22 ≠ 1) (h22b : 295 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (295:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨5, 4, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_296 (hpos : 0 < 296) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 296)) (h69984 : 296 % 69984 ≠ 0) (h64 : 296 % 64 ≠ 0) (h22a : 296 % 22 ≠ 1) (h22b : 296 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (296:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨1, 6, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_297 (hpos : 0 < 297) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 297)) (h69984 : 297 % 69984 ≠ 0) (h64 : 297 % 64 ≠ 0) (h22a : 297 % 22 ≠ 1) (h22b : 297 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (297:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨28, 10, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_298 (hpos : 0 < 298) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 298)) (h69984 : 298 % 69984 ≠ 0) (h64 : 298 % 64 ≠ 0) (h22a : 298 % 22 ≠ 1) (h22b : 298 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (298:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨1785, 147, 10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_299 (hpos : 0 < 299) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 299)) (h69984 : 299 % 69984 ≠ 0) (h64 : 299 % 64 ≠ 0) (h22a : 299 % 22 ≠ 1) (h22b : 299 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (299:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨32, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_300 (hpos : 0 < 300) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 300)) (h69984 : 300 % 69984 ≠ 0) (h64 : 300 % 64 ≠ 0) (h22a : 300 % 22 ≠ 1) (h22b : 300 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (300:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨9, 5, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_151_175 (n : ℕ) (hlo : 151 ≤ n) (hhi : n ≤ 175) (h0 : 0 < n) (h1 : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n)) (h2 : n % 69984 ≠ 0) (h3 : n % 64 ≠ 0) (h4 : n % 22 ≠ 1) (h5 : n % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 := by
  interval_cases n
  · exact exists_151 h0 h1 h2 h3 h4 h5
  · exact exists_152 h0 h1 h2 h3 h4 h5
  · exact exists_153 h0 h1 h2 h3 h4 h5
  · exact exists_154 h0 h1 h2 h3 h4 h5
  · exact exists_155 h0 h1 h2 h3 h4 h5
  · exact exists_156 h0 h1 h2 h3 h4 h5
  · exact exists_157 h0 h1 h2 h3 h4 h5
  · exact exists_158 h0 h1 h2 h3 h4 h5
  · exact exists_159 h0 h1 h2 h3 h4 h5
  · exact exists_160 h0 h1 h2 h3 h4 h5
  · exact exists_161 h0 h1 h2 h3 h4 h5
  · exact exists_162 h0 h1 h2 h3 h4 h5
  · exact exists_163 h0 h1 h2 h3 h4 h5
  · exact exists_164 h0 h1 h2 h3 h4 h5
  · exact exists_165 h0 h1 h2 h3 h4 h5
  · exact exists_166 h0 h1 h2 h3 h4 h5
  · exact exists_167 h0 h1 h2 h3 h4 h5
  · exact exists_168 h0 h1 h2 h3 h4 h5
  · exact exists_169 h0 h1 h2 h3 h4 h5
  · exact exists_170 h0 h1 h2 h3 h4 h5
  · exact exists_171 h0 h1 h2 h3 h4 h5
  · exact exists_172 h0 h1 h2 h3 h4 h5
  · exact exists_173 h0 h1 h2 h3 h4 h5
  · exact exists_174 h0 h1 h2 h3 h4 h5
  · exact exists_175 h0 h1 h2 h3 h4 h5
private theorem block_176_200 (n : ℕ) (hlo : 176 ≤ n) (hhi : n ≤ 200) (h0 : 0 < n) (h1 : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n)) (h2 : n % 69984 ≠ 0) (h3 : n % 64 ≠ 0) (h4 : n % 22 ≠ 1) (h5 : n % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 := by
  interval_cases n
  · exact exists_176 h0 h1 h2 h3 h4 h5
  · exact exists_177 h0 h1 h2 h3 h4 h5
  · exact exists_178 h0 h1 h2 h3 h4 h5
  · exact exists_179 h0 h1 h2 h3 h4 h5
  · exact exists_180 h0 h1 h2 h3 h4 h5
  · exact exists_181 h0 h1 h2 h3 h4 h5
  · exact exists_182 h0 h1 h2 h3 h4 h5
  · exact exists_183 h0 h1 h2 h3 h4 h5
  · exact exists_184 h0 h1 h2 h3 h4 h5
  · exact exists_185 h0 h1 h2 h3 h4 h5
  · exact exists_186 h0 h1 h2 h3 h4 h5
  · exact exists_187 h0 h1 h2 h3 h4 h5
  · exact exists_188 h0 h1 h2 h3 h4 h5
  · exact exists_189 h0 h1 h2 h3 h4 h5
  · exact exists_190 h0 h1 h2 h3 h4 h5
  · exact exists_191 h0 h1 h2 h3 h4 h5
  · exact exists_192 h0 h1 h2 h3 h4 h5
  · exact exists_193 h0 h1 h2 h3 h4 h5
  · exact exists_194 h0 h1 h2 h3 h4 h5
  · exact exists_195 h0 h1 h2 h3 h4 h5
  · exact exists_196 h0 h1 h2 h3 h4 h5
  · exact exists_197 h0 h1 h2 h3 h4 h5
  · exact exists_198 h0 h1 h2 h3 h4 h5
  · exact exists_199 h0 h1 h2 h3 h4 h5
  · exact exists_200 h0 h1 h2 h3 h4 h5
private theorem block_201_225 (n : ℕ) (hlo : 201 ≤ n) (hhi : n ≤ 225) (h0 : 0 < n) (h1 : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n)) (h2 : n % 69984 ≠ 0) (h3 : n % 64 ≠ 0) (h4 : n % 22 ≠ 1) (h5 : n % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 := by
  interval_cases n
  · exact exists_201 h0 h1 h2 h3 h4 h5
  · exact exists_202 h0 h1 h2 h3 h4 h5
  · exact exists_203 h0 h1 h2 h3 h4 h5
  · exact exists_204 h0 h1 h2 h3 h4 h5
  · exact exists_205 h0 h1 h2 h3 h4 h5
  · exact exists_206 h0 h1 h2 h3 h4 h5
  · exact exists_207 h0 h1 h2 h3 h4 h5
  · exact exists_208 h0 h1 h2 h3 h4 h5
  · exact exists_209 h0 h1 h2 h3 h4 h5
  · exact exists_210 h0 h1 h2 h3 h4 h5
  · exact exists_211 h0 h1 h2 h3 h4 h5
  · exact exists_212 h0 h1 h2 h3 h4 h5
  · exact exists_213 h0 h1 h2 h3 h4 h5
  · exact exists_214 h0 h1 h2 h3 h4 h5
  · exact exists_215 h0 h1 h2 h3 h4 h5
  · exact exists_216 h0 h1 h2 h3 h4 h5
  · exact exists_217 h0 h1 h2 h3 h4 h5
  · exact exists_218 h0 h1 h2 h3 h4 h5
  · exact exists_219 h0 h1 h2 h3 h4 h5
  · exact exists_220 h0 h1 h2 h3 h4 h5
  · exact exists_221 h0 h1 h2 h3 h4 h5
  · exact exists_222 h0 h1 h2 h3 h4 h5
  · exact exists_223 h0 h1 h2 h3 h4 h5
  · exact exists_224 h0 h1 h2 h3 h4 h5
  · exact exists_225 h0 h1 h2 h3 h4 h5
private theorem block_226_250 (n : ℕ) (hlo : 226 ≤ n) (hhi : n ≤ 250) (h0 : 0 < n) (h1 : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n)) (h2 : n % 69984 ≠ 0) (h3 : n % 64 ≠ 0) (h4 : n % 22 ≠ 1) (h5 : n % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 := by
  interval_cases n
  · exact exists_226 h0 h1 h2 h3 h4 h5
  · exact exists_227 h0 h1 h2 h3 h4 h5
  · exact exists_228 h0 h1 h2 h3 h4 h5
  · exact exists_229 h0 h1 h2 h3 h4 h5
  · exact exists_230 h0 h1 h2 h3 h4 h5
  · exact exists_231 h0 h1 h2 h3 h4 h5
  · exact exists_232 h0 h1 h2 h3 h4 h5
  · exact exists_233 h0 h1 h2 h3 h4 h5
  · exact exists_234 h0 h1 h2 h3 h4 h5
  · exact exists_235 h0 h1 h2 h3 h4 h5
  · exact exists_236 h0 h1 h2 h3 h4 h5
  · exact exists_237 h0 h1 h2 h3 h4 h5
  · exact exists_238 h0 h1 h2 h3 h4 h5
  · exact exists_239 h0 h1 h2 h3 h4 h5
  · exact exists_240 h0 h1 h2 h3 h4 h5
  · exact exists_241 h0 h1 h2 h3 h4 h5
  · exact exists_242 h0 h1 h2 h3 h4 h5
  · exact exists_243 h0 h1 h2 h3 h4 h5
  · exact exists_244 h0 h1 h2 h3 h4 h5
  · exact exists_245 h0 h1 h2 h3 h4 h5
  · exact exists_246 h0 h1 h2 h3 h4 h5
  · exact exists_247 h0 h1 h2 h3 h4 h5
  · exact exists_248 h0 h1 h2 h3 h4 h5
  · exact exists_249 h0 h1 h2 h3 h4 h5
  · exact exists_250 h0 h1 h2 h3 h4 h5
private theorem block_251_275 (n : ℕ) (hlo : 251 ≤ n) (hhi : n ≤ 275) (h0 : 0 < n) (h1 : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n)) (h2 : n % 69984 ≠ 0) (h3 : n % 64 ≠ 0) (h4 : n % 22 ≠ 1) (h5 : n % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 := by
  interval_cases n
  · exact exists_251 h0 h1 h2 h3 h4 h5
  · exact exists_252 h0 h1 h2 h3 h4 h5
  · exact exists_253 h0 h1 h2 h3 h4 h5
  · exact exists_254 h0 h1 h2 h3 h4 h5
  · exact exists_255 h0 h1 h2 h3 h4 h5
  · exact exists_256 h0 h1 h2 h3 h4 h5
  · exact exists_257 h0 h1 h2 h3 h4 h5
  · exact exists_258 h0 h1 h2 h3 h4 h5
  · exact exists_259 h0 h1 h2 h3 h4 h5
  · exact exists_260 h0 h1 h2 h3 h4 h5
  · exact exists_261 h0 h1 h2 h3 h4 h5
  · exact exists_262 h0 h1 h2 h3 h4 h5
  · exact exists_263 h0 h1 h2 h3 h4 h5
  · exact exists_264 h0 h1 h2 h3 h4 h5
  · exact exists_265 h0 h1 h2 h3 h4 h5
  · exact exists_266 h0 h1 h2 h3 h4 h5
  · exact exists_267 h0 h1 h2 h3 h4 h5
  · exact exists_268 h0 h1 h2 h3 h4 h5
  · exact exists_269 h0 h1 h2 h3 h4 h5
  · exact exists_270 h0 h1 h2 h3 h4 h5
  · exact exists_271 h0 h1 h2 h3 h4 h5
  · exact exists_272 h0 h1 h2 h3 h4 h5
  · exact exists_273 h0 h1 h2 h3 h4 h5
  · exact exists_274 h0 h1 h2 h3 h4 h5
  · exact exists_275 h0 h1 h2 h3 h4 h5
private theorem block_276_300 (n : ℕ) (hlo : 276 ≤ n) (hhi : n ≤ 300) (h0 : 0 < n) (h1 : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n)) (h2 : n % 69984 ≠ 0) (h3 : n % 64 ≠ 0) (h4 : n % 22 ≠ 1) (h5 : n % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 := by
  interval_cases n
  · exact exists_276 h0 h1 h2 h3 h4 h5
  · exact exists_277 h0 h1 h2 h3 h4 h5
  · exact exists_278 h0 h1 h2 h3 h4 h5
  · exact exists_279 h0 h1 h2 h3 h4 h5
  · exact exists_280 h0 h1 h2 h3 h4 h5
  · exact exists_281 h0 h1 h2 h3 h4 h5
  · exact exists_282 h0 h1 h2 h3 h4 h5
  · exact exists_283 h0 h1 h2 h3 h4 h5
  · exact exists_284 h0 h1 h2 h3 h4 h5
  · exact exists_285 h0 h1 h2 h3 h4 h5
  · exact exists_286 h0 h1 h2 h3 h4 h5
  · exact exists_287 h0 h1 h2 h3 h4 h5
  · exact exists_288 h0 h1 h2 h3 h4 h5
  · exact exists_289 h0 h1 h2 h3 h4 h5
  · exact exists_290 h0 h1 h2 h3 h4 h5
  · exact exists_291 h0 h1 h2 h3 h4 h5
  · exact exists_292 h0 h1 h2 h3 h4 h5
  · exact exists_293 h0 h1 h2 h3 h4 h5
  · exact exists_294 h0 h1 h2 h3 h4 h5
  · exact exists_295 h0 h1 h2 h3 h4 h5
  · exact exists_296 h0 h1 h2 h3 h4 h5
  · exact exists_297 h0 h1 h2 h3 h4 h5
  · exact exists_298 h0 h1 h2 h3 h4 h5
  · exact exists_299 h0 h1 h2 h3 h4 h5
  · exact exists_300 h0 h1 h2 h3 h4 h5

private theorem of_range (n : ℕ) (hlo : 151 ≤ n) (hN : n ≤ 300) (h0 : 0 < n) (h1 : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n)) (h2 : n % 69984 ≠ 0) (h3 : n % 64 ≠ 0) (h4 : n % 22 ≠ 1) (h5 : n % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 := by
  rcases Nat.lt_or_ge n 176 with h176 | h176
  · exact block_151_175 n hlo (Nat.lt_succ_iff.mp h176) h0 h1 h2 h3 h4 h5
  rcases Nat.lt_or_ge n 201 with h201 | h201
  · exact block_176_200 n h176 (Nat.lt_succ_iff.mp h201) h0 h1 h2 h3 h4 h5
  rcases Nat.lt_or_ge n 226 with h226 | h226
  · exact block_201_225 n h201 (Nat.lt_succ_iff.mp h226) h0 h1 h2 h3 h4 h5
  rcases Nat.lt_or_ge n 251 with h251 | h251
  · exact block_226_250 n h226 (Nat.lt_succ_iff.mp h251) h0 h1 h2 h3 h4 h5
  rcases Nat.lt_or_ge n 276 with h276 | h276
  · exact block_251_275 n h251 (Nat.lt_succ_iff.mp h276) h0 h1 h2 h3 h4 h5
  exact block_276_300 n h276 hN h0 h1 h2 h3 h4 h5

def H1 : Prop := ∀ n : ℕ, 150 < n → n ≤ 300 → 0 < n → (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n) → n % 69984 ≠ 0 → n % 64 ≠ 0 → n % 22 ≠ 1 → n % 22 ≠ 19 → ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4

def H2 : Prop := ∀ n : ℕ, 300 < n → 0 < n → (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n) → n % 69984 ≠ 0 → n % 64 ≠ 0 → n % 22 ≠ 1 → n % 22 ≠ 19 → ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1 h2 h3 h4 h5
  have hl : 151 ≤ n := by omega
  exact of_range n hl hhi h0 h1 h2 h3 h4 h5

theorem main : H1 → H2 → OMA.R_oeis_a266364_R1_H1_R1.H2 := by
  intro h1 h2 n hlo a0 a1 a2 a3 a4 a5
  by_cases hle : n ≤ 300
  · exact h1 n hlo hle a0 a1 a2 a3 a4 a5
  · exact h2 n (by omega) a0 a1 a2 a3 a4 a5

end OMA.R_oeis_a266364_R1_H1_R1_H2_R1
