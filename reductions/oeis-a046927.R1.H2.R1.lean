import OMAReductions.R_oeis_a046927_R1
import Mathlib

/-
  Every odd n with 151 < n ≤ 226 is p + 2q with p, q prime and n + 2p or n + 2q prime.
  The leftover is every odd n > 226.
-/

namespace OMA.R_oeis_a046927_R1_H2_R1

private theorem exists_152 (ho : Odd 152) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 152 = p + 2 * q → ¬ Nat.Prime (152 + 2 * p) ∧ ¬ Nat.Prime (152 + 2 * q) := by
  exact absurd ho (by decide)
private theorem exists_153 (ho : Odd 153) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 153 = p + 2 * q → ¬ Nat.Prime (153 + 2 * p) ∧ ¬ Nat.Prime (153 + 2 * q) := by
  intro h
  have h := h 149 2 (by norm_num) (by norm_num) (by norm_num)
  exact h.2 (by norm_num)
private theorem exists_154 (ho : Odd 154) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 154 = p + 2 * q → ¬ Nat.Prime (154 + 2 * p) ∧ ¬ Nat.Prime (154 + 2 * q) := by
  exact absurd ho (by decide)
private theorem exists_155 (ho : Odd 155) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 155 = p + 2 * q → ¬ Nat.Prime (155 + 2 * p) ∧ ¬ Nat.Prime (155 + 2 * q) := by
  intro h
  have h := h 151 2 (by norm_num) (by norm_num) (by norm_num)
  exact h.1 (by norm_num)
private theorem exists_156 (ho : Odd 156) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 156 = p + 2 * q → ¬ Nat.Prime (156 + 2 * p) ∧ ¬ Nat.Prime (156 + 2 * q) := by
  exact absurd ho (by decide)
private theorem exists_157 (ho : Odd 157) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 157 = p + 2 * q → ¬ Nat.Prime (157 + 2 * p) ∧ ¬ Nat.Prime (157 + 2 * q) := by
  intro h
  have h := h 151 3 (by norm_num) (by norm_num) (by norm_num)
  exact h.2 (by norm_num)
private theorem exists_158 (ho : Odd 158) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 158 = p + 2 * q → ¬ Nat.Prime (158 + 2 * p) ∧ ¬ Nat.Prime (158 + 2 * q) := by
  exact absurd ho (by decide)
private theorem exists_159 (ho : Odd 159) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 159 = p + 2 * q → ¬ Nat.Prime (159 + 2 * p) ∧ ¬ Nat.Prime (159 + 2 * q) := by
  intro h
  have h := h 149 5 (by norm_num) (by norm_num) (by norm_num)
  exact h.1 (by norm_num)
private theorem exists_160 (ho : Odd 160) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 160 = p + 2 * q → ¬ Nat.Prime (160 + 2 * p) ∧ ¬ Nat.Prime (160 + 2 * q) := by
  exact absurd ho (by decide)
private theorem exists_161 (ho : Odd 161) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 161 = p + 2 * q → ¬ Nat.Prime (161 + 2 * p) ∧ ¬ Nat.Prime (161 + 2 * q) := by
  intro h
  have h := h 151 5 (by norm_num) (by norm_num) (by norm_num)
  exact h.1 (by norm_num)
private theorem exists_162 (ho : Odd 162) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 162 = p + 2 * q → ¬ Nat.Prime (162 + 2 * p) ∧ ¬ Nat.Prime (162 + 2 * q) := by
  exact absurd ho (by decide)
private theorem exists_163 (ho : Odd 163) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 163 = p + 2 * q → ¬ Nat.Prime (163 + 2 * p) ∧ ¬ Nat.Prime (163 + 2 * q) := by
  intro h
  have h := h 149 7 (by norm_num) (by norm_num) (by norm_num)
  exact h.1 (by norm_num)
private theorem exists_164 (ho : Odd 164) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 164 = p + 2 * q → ¬ Nat.Prime (164 + 2 * p) ∧ ¬ Nat.Prime (164 + 2 * q) := by
  exact absurd ho (by decide)
private theorem exists_165 (ho : Odd 165) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 165 = p + 2 * q → ¬ Nat.Prime (165 + 2 * p) ∧ ¬ Nat.Prime (165 + 2 * q) := by
  intro h
  have h := h 151 7 (by norm_num) (by norm_num) (by norm_num)
  exact h.1 (by norm_num)
private theorem exists_166 (ho : Odd 166) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 166 = p + 2 * q → ¬ Nat.Prime (166 + 2 * p) ∧ ¬ Nat.Prime (166 + 2 * q) := by
  exact absurd ho (by decide)
private theorem exists_167 (ho : Odd 167) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 167 = p + 2 * q → ¬ Nat.Prime (167 + 2 * p) ∧ ¬ Nat.Prime (167 + 2 * q) := by
  intro h
  have h := h 73 47 (by norm_num) (by norm_num) (by norm_num)
  exact h.1 (by norm_num)
private theorem exists_168 (ho : Odd 168) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 168 = p + 2 * q → ¬ Nat.Prime (168 + 2 * p) ∧ ¬ Nat.Prime (168 + 2 * q) := by
  exact absurd ho (by decide)
private theorem exists_169 (ho : Odd 169) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 169 = p + 2 * q → ¬ Nat.Prime (169 + 2 * p) ∧ ¬ Nat.Prime (169 + 2 * q) := by
  intro h
  have h := h 131 19 (by norm_num) (by norm_num) (by norm_num)
  exact h.1 (by norm_num)
private theorem exists_170 (ho : Odd 170) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 170 = p + 2 * q → ¬ Nat.Prime (170 + 2 * p) ∧ ¬ Nat.Prime (170 + 2 * q) := by
  exact absurd ho (by decide)
private theorem exists_171 (ho : Odd 171) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 171 = p + 2 * q → ¬ Nat.Prime (171 + 2 * p) ∧ ¬ Nat.Prime (171 + 2 * q) := by
  intro h
  have h := h 149 11 (by norm_num) (by norm_num) (by norm_num)
  exact h.2 (by norm_num)
private theorem exists_172 (ho : Odd 172) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 172 = p + 2 * q → ¬ Nat.Prime (172 + 2 * p) ∧ ¬ Nat.Prime (172 + 2 * q) := by
  exact absurd ho (by decide)
private theorem exists_173 (ho : Odd 173) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 173 = p + 2 * q → ¬ Nat.Prime (173 + 2 * p) ∧ ¬ Nat.Prime (173 + 2 * q) := by
  intro h
  have h := h 167 3 (by norm_num) (by norm_num) (by norm_num)
  exact h.2 (by norm_num)
private theorem exists_174 (ho : Odd 174) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 174 = p + 2 * q → ¬ Nat.Prime (174 + 2 * p) ∧ ¬ Nat.Prime (174 + 2 * q) := by
  exact absurd ho (by decide)
private theorem exists_175 (ho : Odd 175) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 175 = p + 2 * q → ¬ Nat.Prime (175 + 2 * p) ∧ ¬ Nat.Prime (175 + 2 * q) := by
  intro h
  have h := h 137 19 (by norm_num) (by norm_num) (by norm_num)
  exact h.1 (by norm_num)
private theorem exists_176 (ho : Odd 176) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 176 = p + 2 * q → ¬ Nat.Prime (176 + 2 * p) ∧ ¬ Nat.Prime (176 + 2 * q) := by
  exact absurd ho (by decide)
private theorem exists_177 (ho : Odd 177) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 177 = p + 2 * q → ¬ Nat.Prime (177 + 2 * p) ∧ ¬ Nat.Prime (177 + 2 * q) := by
  intro h
  have h := h 173 2 (by norm_num) (by norm_num) (by norm_num)
  exact h.1 (by norm_num)
private theorem exists_178 (ho : Odd 178) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 178 = p + 2 * q → ¬ Nat.Prime (178 + 2 * p) ∧ ¬ Nat.Prime (178 + 2 * q) := by
  exact absurd ho (by decide)
private theorem exists_179 (ho : Odd 179) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 179 = p + 2 * q → ¬ Nat.Prime (179 + 2 * p) ∧ ¬ Nat.Prime (179 + 2 * q) := by
  intro h
  have h := h 97 41 (by norm_num) (by norm_num) (by norm_num)
  exact h.1 (by norm_num)
private theorem exists_180 (ho : Odd 180) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 180 = p + 2 * q → ¬ Nat.Prime (180 + 2 * p) ∧ ¬ Nat.Prime (180 + 2 * q) := by
  exact absurd ho (by decide)
private theorem exists_181 (ho : Odd 181) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 181 = p + 2 * q → ¬ Nat.Prime (181 + 2 * p) ∧ ¬ Nat.Prime (181 + 2 * q) := by
  intro h
  have h := h 23 79 (by norm_num) (by norm_num) (by norm_num)
  exact h.1 (by norm_num)
private theorem exists_182 (ho : Odd 182) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 182 = p + 2 * q → ¬ Nat.Prime (182 + 2 * p) ∧ ¬ Nat.Prime (182 + 2 * q) := by
  exact absurd ho (by decide)
private theorem exists_183 (ho : Odd 183) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 183 = p + 2 * q → ¬ Nat.Prime (183 + 2 * p) ∧ ¬ Nat.Prime (183 + 2 * q) := by
  intro h
  have h := h 179 2 (by norm_num) (by norm_num) (by norm_num)
  exact h.1 (by norm_num)
private theorem exists_184 (ho : Odd 184) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 184 = p + 2 * q → ¬ Nat.Prime (184 + 2 * p) ∧ ¬ Nat.Prime (184 + 2 * q) := by
  exact absurd ho (by decide)
private theorem exists_185 (ho : Odd 185) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 185 = p + 2 * q → ¬ Nat.Prime (185 + 2 * p) ∧ ¬ Nat.Prime (185 + 2 * q) := by
  intro h
  have h := h 181 2 (by norm_num) (by norm_num) (by norm_num)
  exact h.1 (by norm_num)
private theorem exists_186 (ho : Odd 186) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 186 = p + 2 * q → ¬ Nat.Prime (186 + 2 * p) ∧ ¬ Nat.Prime (186 + 2 * q) := by
  exact absurd ho (by decide)
private theorem exists_187 (ho : Odd 187) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 187 = p + 2 * q → ¬ Nat.Prime (187 + 2 * p) ∧ ¬ Nat.Prime (187 + 2 * q) := by
  intro h
  have h := h 181 3 (by norm_num) (by norm_num) (by norm_num)
  exact h.2 (by norm_num)
private theorem exists_188 (ho : Odd 188) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 188 = p + 2 * q → ¬ Nat.Prime (188 + 2 * p) ∧ ¬ Nat.Prime (188 + 2 * q) := by
  exact absurd ho (by decide)
private theorem exists_189 (ho : Odd 189) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 189 = p + 2 * q → ¬ Nat.Prime (189 + 2 * p) ∧ ¬ Nat.Prime (189 + 2 * q) := by
  intro h
  have h := h 179 5 (by norm_num) (by norm_num) (by norm_num)
  exact h.1 (by norm_num)
private theorem exists_190 (ho : Odd 190) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 190 = p + 2 * q → ¬ Nat.Prime (190 + 2 * p) ∧ ¬ Nat.Prime (190 + 2 * q) := by
  exact absurd ho (by decide)
private theorem exists_191 (ho : Odd 191) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 191 = p + 2 * q → ¬ Nat.Prime (191 + 2 * p) ∧ ¬ Nat.Prime (191 + 2 * q) := by
  intro h
  have h := h 109 41 (by norm_num) (by norm_num) (by norm_num)
  exact h.1 (by norm_num)
private theorem exists_192 (ho : Odd 192) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 192 = p + 2 * q → ¬ Nat.Prime (192 + 2 * p) ∧ ¬ Nat.Prime (192 + 2 * q) := by
  exact absurd ho (by decide)
private theorem exists_193 (ho : Odd 193) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 193 = p + 2 * q → ¬ Nat.Prime (193 + 2 * p) ∧ ¬ Nat.Prime (193 + 2 * q) := by
  intro h
  have h := h 59 67 (by norm_num) (by norm_num) (by norm_num)
  exact h.1 (by norm_num)
private theorem exists_194 (ho : Odd 194) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 194 = p + 2 * q → ¬ Nat.Prime (194 + 2 * p) ∧ ¬ Nat.Prime (194 + 2 * q) := by
  exact absurd ho (by decide)
private theorem exists_195 (ho : Odd 195) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 195 = p + 2 * q → ¬ Nat.Prime (195 + 2 * p) ∧ ¬ Nat.Prime (195 + 2 * q) := by
  intro h
  have h := h 191 2 (by norm_num) (by norm_num) (by norm_num)
  exact h.1 (by norm_num)
private theorem exists_196 (ho : Odd 196) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 196 = p + 2 * q → ¬ Nat.Prime (196 + 2 * p) ∧ ¬ Nat.Prime (196 + 2 * q) := by
  exact absurd ho (by decide)
private theorem exists_197 (ho : Odd 197) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 197 = p + 2 * q → ¬ Nat.Prime (197 + 2 * p) ∧ ¬ Nat.Prime (197 + 2 * q) := by
  intro h
  have h := h 163 17 (by norm_num) (by norm_num) (by norm_num)
  exact h.1 (by norm_num)
private theorem exists_198 (ho : Odd 198) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 198 = p + 2 * q → ¬ Nat.Prime (198 + 2 * p) ∧ ¬ Nat.Prime (198 + 2 * q) := by
  exact absurd ho (by decide)
private theorem exists_199 (ho : Odd 199) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 199 = p + 2 * q → ¬ Nat.Prime (199 + 2 * p) ∧ ¬ Nat.Prime (199 + 2 * q) := by
  intro h
  have h := h 41 79 (by norm_num) (by norm_num) (by norm_num)
  exact h.1 (by norm_num)
private theorem exists_200 (ho : Odd 200) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 200 = p + 2 * q → ¬ Nat.Prime (200 + 2 * p) ∧ ¬ Nat.Prime (200 + 2 * q) := by
  exact absurd ho (by decide)
private theorem exists_201 (ho : Odd 201) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 201 = p + 2 * q → ¬ Nat.Prime (201 + 2 * p) ∧ ¬ Nat.Prime (201 + 2 * q) := by
  intro h
  have h := h 191 5 (by norm_num) (by norm_num) (by norm_num)
  exact h.2 (by norm_num)
private theorem exists_202 (ho : Odd 202) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 202 = p + 2 * q → ¬ Nat.Prime (202 + 2 * p) ∧ ¬ Nat.Prime (202 + 2 * q) := by
  exact absurd ho (by decide)
private theorem exists_203 (ho : Odd 203) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 203 = p + 2 * q → ¬ Nat.Prime (203 + 2 * p) ∧ ¬ Nat.Prime (203 + 2 * q) := by
  intro h
  have h := h 199 2 (by norm_num) (by norm_num) (by norm_num)
  exact h.1 (by norm_num)
private theorem exists_204 (ho : Odd 204) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 204 = p + 2 * q → ¬ Nat.Prime (204 + 2 * p) ∧ ¬ Nat.Prime (204 + 2 * q) := by
  exact absurd ho (by decide)
private theorem exists_205 (ho : Odd 205) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 205 = p + 2 * q → ¬ Nat.Prime (205 + 2 * p) ∧ ¬ Nat.Prime (205 + 2 * q) := by
  intro h
  have h := h 199 3 (by norm_num) (by norm_num) (by norm_num)
  exact h.2 (by norm_num)
private theorem exists_206 (ho : Odd 206) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 206 = p + 2 * q → ¬ Nat.Prime (206 + 2 * p) ∧ ¬ Nat.Prime (206 + 2 * q) := by
  exact absurd ho (by decide)
private theorem exists_207 (ho : Odd 207) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 207 = p + 2 * q → ¬ Nat.Prime (207 + 2 * p) ∧ ¬ Nat.Prime (207 + 2 * q) := by
  intro h
  have h := h 197 5 (by norm_num) (by norm_num) (by norm_num)
  exact h.1 (by norm_num)
private theorem exists_208 (ho : Odd 208) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 208 = p + 2 * q → ¬ Nat.Prime (208 + 2 * p) ∧ ¬ Nat.Prime (208 + 2 * q) := by
  exact absurd ho (by decide)
private theorem exists_209 (ho : Odd 209) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 209 = p + 2 * q → ¬ Nat.Prime (209 + 2 * p) ∧ ¬ Nat.Prime (209 + 2 * q) := by
  intro h
  have h := h 199 5 (by norm_num) (by norm_num) (by norm_num)
  exact h.1 (by norm_num)
private theorem exists_210 (ho : Odd 210) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 210 = p + 2 * q → ¬ Nat.Prime (210 + 2 * p) ∧ ¬ Nat.Prime (210 + 2 * q) := by
  exact absurd ho (by decide)
private theorem exists_211 (ho : Odd 211) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 211 = p + 2 * q → ¬ Nat.Prime (211 + 2 * p) ∧ ¬ Nat.Prime (211 + 2 * q) := by
  intro h
  have h := h 173 19 (by norm_num) (by norm_num) (by norm_num)
  exact h.1 (by norm_num)
private theorem exists_212 (ho : Odd 212) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 212 = p + 2 * q → ¬ Nat.Prime (212 + 2 * p) ∧ ¬ Nat.Prime (212 + 2 * q) := by
  exact absurd ho (by decide)
private theorem exists_213 (ho : Odd 213) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 213 = p + 2 * q → ¬ Nat.Prime (213 + 2 * p) ∧ ¬ Nat.Prime (213 + 2 * q) := by
  intro h
  have h := h 199 7 (by norm_num) (by norm_num) (by norm_num)
  exact h.2 (by norm_num)
private theorem exists_214 (ho : Odd 214) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 214 = p + 2 * q → ¬ Nat.Prime (214 + 2 * p) ∧ ¬ Nat.Prime (214 + 2 * q) := by
  exact absurd ho (by decide)
private theorem exists_215 (ho : Odd 215) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 215 = p + 2 * q → ¬ Nat.Prime (215 + 2 * p) ∧ ¬ Nat.Prime (215 + 2 * q) := by
  intro h
  have h := h 193 11 (by norm_num) (by norm_num) (by norm_num)
  exact h.1 (by norm_num)
private theorem exists_216 (ho : Odd 216) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 216 = p + 2 * q → ¬ Nat.Prime (216 + 2 * p) ∧ ¬ Nat.Prime (216 + 2 * q) := by
  exact absurd ho (by decide)
private theorem exists_217 (ho : Odd 217) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 217 = p + 2 * q → ¬ Nat.Prime (217 + 2 * p) ∧ ¬ Nat.Prime (217 + 2 * q) := by
  intro h
  have h := h 211 3 (by norm_num) (by norm_num) (by norm_num)
  exact h.2 (by norm_num)
private theorem exists_218 (ho : Odd 218) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 218 = p + 2 * q → ¬ Nat.Prime (218 + 2 * p) ∧ ¬ Nat.Prime (218 + 2 * q) := by
  exact absurd ho (by decide)
private theorem exists_219 (ho : Odd 219) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 219 = p + 2 * q → ¬ Nat.Prime (219 + 2 * p) ∧ ¬ Nat.Prime (219 + 2 * q) := by
  intro h
  have h := h 197 11 (by norm_num) (by norm_num) (by norm_num)
  exact h.1 (by norm_num)
private theorem exists_220 (ho : Odd 220) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 220 = p + 2 * q → ¬ Nat.Prime (220 + 2 * p) ∧ ¬ Nat.Prime (220 + 2 * q) := by
  exact absurd ho (by decide)
private theorem exists_221 (ho : Odd 221) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 221 = p + 2 * q → ¬ Nat.Prime (221 + 2 * p) ∧ ¬ Nat.Prime (221 + 2 * q) := by
  intro h
  have h := h 211 5 (by norm_num) (by norm_num) (by norm_num)
  exact h.1 (by norm_num)
private theorem exists_222 (ho : Odd 222) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 222 = p + 2 * q → ¬ Nat.Prime (222 + 2 * p) ∧ ¬ Nat.Prime (222 + 2 * q) := by
  exact absurd ho (by decide)
private theorem exists_223 (ho : Odd 223) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 223 = p + 2 * q → ¬ Nat.Prime (223 + 2 * p) ∧ ¬ Nat.Prime (223 + 2 * q) := by
  intro h
  have h := h 197 13 (by norm_num) (by norm_num) (by norm_num)
  exact h.1 (by norm_num)
private theorem exists_224 (ho : Odd 224) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 224 = p + 2 * q → ¬ Nat.Prime (224 + 2 * p) ∧ ¬ Nat.Prime (224 + 2 * q) := by
  exact absurd ho (by decide)
private theorem exists_225 (ho : Odd 225) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 225 = p + 2 * q → ¬ Nat.Prime (225 + 2 * p) ∧ ¬ Nat.Prime (225 + 2 * q) := by
  intro h
  have h := h 211 7 (by norm_num) (by norm_num) (by norm_num)
  exact h.1 (by norm_num)
private theorem exists_226 (ho : Odd 226) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 226 = p + 2 * q → ¬ Nat.Prime (226 + 2 * p) ∧ ¬ Nat.Prime (226 + 2 * q) := by
  exact absurd ho (by decide)
private theorem exists_block_152_171 (n : ℕ) (hlo : 152 ≤ n) (hhi : n ≤ 171) (ho : Odd n) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → n = p + 2 * q → ¬ Nat.Prime (n + 2 * p) ∧ ¬ Nat.Prime (n + 2 * q) := by
  interval_cases n
  · exact exists_152 ho
  · exact exists_153 ho
  · exact exists_154 ho
  · exact exists_155 ho
  · exact exists_156 ho
  · exact exists_157 ho
  · exact exists_158 ho
  · exact exists_159 ho
  · exact exists_160 ho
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
private theorem exists_block_172_191 (n : ℕ) (hlo : 172 ≤ n) (hhi : n ≤ 191) (ho : Odd n) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → n = p + 2 * q → ¬ Nat.Prime (n + 2 * p) ∧ ¬ Nat.Prime (n + 2 * q) := by
  interval_cases n
  · exact exists_172 ho
  · exact exists_173 ho
  · exact exists_174 ho
  · exact exists_175 ho
  · exact exists_176 ho
  · exact exists_177 ho
  · exact exists_178 ho
  · exact exists_179 ho
  · exact exists_180 ho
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
private theorem exists_block_192_211 (n : ℕ) (hlo : 192 ≤ n) (hhi : n ≤ 211) (ho : Odd n) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → n = p + 2 * q → ¬ Nat.Prime (n + 2 * p) ∧ ¬ Nat.Prime (n + 2 * q) := by
  interval_cases n
  · exact exists_192 ho
  · exact exists_193 ho
  · exact exists_194 ho
  · exact exists_195 ho
  · exact exists_196 ho
  · exact exists_197 ho
  · exact exists_198 ho
  · exact exists_199 ho
  · exact exists_200 ho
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
private theorem exists_block_212_226 (n : ℕ) (hlo : 212 ≤ n) (hhi : n ≤ 226) (ho : Odd n) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → n = p + 2 * q → ¬ Nat.Prime (n + 2 * p) ∧ ¬ Nat.Prime (n + 2 * q) := by
  interval_cases n
  · exact exists_212 ho
  · exact exists_213 ho
  · exact exists_214 ho
  · exact exists_215 ho
  · exact exists_216 ho
  · exact exists_217 ho
  · exact exists_218 ho
  · exact exists_219 ho
  · exact exists_220 ho
  · exact exists_221 ho
  · exact exists_222 ho
  · exact exists_223 ho
  · exact exists_224 ho
  · exact exists_225 ho
  · exact exists_226 ho

private theorem exists_of_range (n : ℕ) (hn : 151 < n) (hN : n ≤ 226) (ho : Odd n) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → n = p + 2 * q → ¬ Nat.Prime (n + 2 * p) ∧ ¬ Nat.Prime (n + 2 * q) := by
  rcases Nat.lt_or_ge n 172 with h172 | h172
  · exact exists_block_152_171 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h172) ho
  rcases Nat.lt_or_ge n 192 with h192 | h192
  · exact exists_block_172_191 n h172 (Nat.lt_succ_iff.mp h192) ho
  rcases Nat.lt_or_ge n 212 with h212 | h212
  · exact exists_block_192_211 n h192 (Nat.lt_succ_iff.mp h212) ho
  exact exists_block_212_226 n h212 hN ho

def H1 : Prop :=
  ∀ n : ℕ, 151 < n → n ≤ 226 → Odd n → ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → n = p + 2 * q → ¬ Nat.Prime (n + 2 * p) ∧ ¬ Nat.Prime (n + 2 * q)

def H2 : Prop :=
  ∀ n : ℕ, 226 < n → Odd n → ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → n = p + 2 * q → ¬ Nat.Prime (n + 2 * p) ∧ ¬ Nat.Prime (n + 2 * q)

theorem H1_holds : H1 := by
  intro n hn hN ho
  exact exists_of_range n hn hN ho

theorem main : H1 → H2 → OMA.R_oeis_a046927_R1.H2 := by
  intro h1 h2 n hn ho
  rcases Nat.lt_or_ge 226 n with h | h
  · exact h2 n h ho
  · exact h1 n hn h ho

end OMA.R_oeis_a046927_R1_H2_R1
