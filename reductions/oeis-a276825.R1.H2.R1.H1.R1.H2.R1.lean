import OMAReductions.R_oeis_a276825_R1_H2_R1_H1_R1
import Mathlib

/-! Threshold split for H2 of oeis-a276825.R1.H2.R1.H1.R1 at k = 306 (cases in [157, 306]). -/

namespace OMA.R_oeis_a276825_R1_H2_R1_H1_R1_H2_R1

private theorem exists_157 :
    ∃ x : ℕ, 0 < x ∧ x < 157 ∧ let q := 157 ^ 2 + 157 * x + x ^ 2; (157 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (157 - x) ∧ Nat.Prime q) :=
  ⟨8, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_158 :
    ∃ x : ℕ, 0 < x ∧ x < 158 ∧ let q := 158 ^ 2 + 158 * x + x ^ 2; (158 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (158 - x) ∧ Nat.Prime q) :=
  ⟨7, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_159 :
    ∃ x : ℕ, 0 < x ∧ x < 159 ∧ let q := 159 ^ 2 + 159 * x + x ^ 2; (159 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (159 - x) ∧ Nat.Prime q) :=
  ⟨2, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_160 :
    ∃ x : ℕ, 0 < x ∧ x < 160 ∧ let q := 160 ^ 2 + 160 * x + x ^ 2; (160 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (160 - x) ∧ Nat.Prime q) :=
  ⟨11, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_161 :
    ∃ x : ℕ, 0 < x ∧ x < 161 ∧ let q := 161 ^ 2 + 161 * x + x ^ 2; (161 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (161 - x) ∧ Nat.Prime q) :=
  ⟨10, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_162 :
    ∃ x : ℕ, 0 < x ∧ x < 162 ∧ let q := 162 ^ 2 + 162 * x + x ^ 2; (162 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (162 - x) ∧ Nat.Prime q) :=
  ⟨49, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_163 :
    ∃ x : ℕ, 0 < x ∧ x < 163 ∧ let q := 163 ^ 2 + 163 * x + x ^ 2; (163 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (163 - x) ∧ Nat.Prime q) :=
  ⟨6, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_164 :
    ∃ x : ℕ, 0 < x ∧ x < 164 ∧ let q := 164 ^ 2 + 164 * x + x ^ 2; (164 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (164 - x) ∧ Nat.Prime q) :=
  ⟨1, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_165 :
    ∃ x : ℕ, 0 < x ∧ x < 165 ∧ let q := 165 ^ 2 + 165 * x + x ^ 2; (165 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (165 - x) ∧ Nat.Prime q) :=
  ⟨26, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_166 :
    ∃ x : ℕ, 0 < x ∧ x < 166 ∧ let q := 166 ^ 2 + 166 * x + x ^ 2; (166 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (166 - x) ∧ Nat.Prime q) :=
  ⟨9, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_167 :
    ∃ x : ℕ, 0 < x ∧ x < 167 ∧ let q := 167 ^ 2 + 167 * x + x ^ 2; (167 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (167 - x) ∧ Nat.Prime q) :=
  ⟨4, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_168 :
    ∃ x : ℕ, 0 < x ∧ x < 168 ∧ let q := 168 ^ 2 + 168 * x + x ^ 2; (168 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (168 - x) ∧ Nat.Prime q) :=
  ⟨1, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_169 :
    ∃ x : ℕ, 0 < x ∧ x < 169 ∧ let q := 169 ^ 2 + 169 * x + x ^ 2; (169 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (169 - x) ∧ Nat.Prime q) :=
  ⟨6, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_170 :
    ∃ x : ℕ, 0 < x ∧ x < 170 ∧ let q := 170 ^ 2 + 170 * x + x ^ 2; (170 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (170 - x) ∧ Nat.Prime q) :=
  ⟨7, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_171 :
    ∃ x : ℕ, 0 < x ∧ x < 171 ∧ let q := 171 ^ 2 + 171 * x + x ^ 2; (171 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (171 - x) ∧ Nat.Prime q) :=
  ⟨22, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_172 :
    ∃ x : ℕ, 0 < x ∧ x < 172 ∧ let q := 172 ^ 2 + 172 * x + x ^ 2; (172 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (172 - x) ∧ Nat.Prime q) :=
  ⟨5, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_173 :
    ∃ x : ℕ, 0 < x ∧ x < 173 ∧ let q := 173 ^ 2 + 173 * x + x ^ 2; (173 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (173 - x) ∧ Nat.Prime q) :=
  ⟨42, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_174 :
    ∃ x : ℕ, 0 < x ∧ x < 174 ∧ let q := 174 ^ 2 + 174 * x + x ^ 2; (174 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (174 - x) ∧ Nat.Prime q) :=
  ⟨7, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_175 :
    ∃ x : ℕ, 0 < x ∧ x < 175 ∧ let q := 175 ^ 2 + 175 * x + x ^ 2; (175 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (175 - x) ∧ Nat.Prime q) :=
  ⟨8, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_176 :
    ∃ x : ℕ, 0 < x ∧ x < 176 ∧ let q := 176 ^ 2 + 176 * x + x ^ 2; (176 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (176 - x) ∧ Nat.Prime q) :=
  ⟨3, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_177 :
    ∃ x : ℕ, 0 < x ∧ x < 177 ∧ let q := 177 ^ 2 + 177 * x + x ^ 2; (177 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (177 - x) ∧ Nat.Prime q) :=
  ⟨10, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_178 :
    ∃ x : ℕ, 0 < x ∧ x < 178 ∧ let q := 178 ^ 2 + 178 * x + x ^ 2; (178 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (178 - x) ∧ Nat.Prime q) :=
  ⟨21, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_179 :
    ∃ x : ℕ, 0 < x ∧ x < 179 ∧ let q := 179 ^ 2 + 179 * x + x ^ 2; (179 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (179 - x) ∧ Nat.Prime q) :=
  ⟨6, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_180 :
    ∃ x : ℕ, 0 < x ∧ x < 180 ∧ let q := 180 ^ 2 + 180 * x + x ^ 2; (180 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (180 - x) ∧ Nat.Prime q) :=
  ⟨29, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_181 :
    ∃ x : ℕ, 0 < x ∧ x < 181 ∧ let q := 181 ^ 2 + 181 * x + x ^ 2; (181 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (181 - x) ∧ Nat.Prime q) :=
  ⟨8, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_182 :
    ∃ x : ℕ, 0 < x ∧ x < 182 ∧ let q := 182 ^ 2 + 182 * x + x ^ 2; (182 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (182 - x) ∧ Nat.Prime q) :=
  ⟨3, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_183 :
    ∃ x : ℕ, 0 < x ∧ x < 183 ∧ let q := 183 ^ 2 + 183 * x + x ^ 2; (183 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (183 - x) ∧ Nat.Prime q) :=
  ⟨10, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_184 :
    ∃ x : ℕ, 0 < x ∧ x < 184 ∧ let q := 184 ^ 2 + 184 * x + x ^ 2; (184 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (184 - x) ∧ Nat.Prime q) :=
  ⟨17, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_185 :
    ∃ x : ℕ, 0 < x ∧ x < 185 ∧ let q := 185 ^ 2 + 185 * x + x ^ 2; (185 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (185 - x) ∧ Nat.Prime q) :=
  ⟨4, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_186 :
    ∃ x : ℕ, 0 < x ∧ x < 186 ∧ let q := 186 ^ 2 + 186 * x + x ^ 2; (186 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (186 - x) ∧ Nat.Prime q) :=
  ⟨35, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_187 :
    ∃ x : ℕ, 0 < x ∧ x < 187 ∧ let q := 187 ^ 2 + 187 * x + x ^ 2; (187 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (187 - x) ∧ Nat.Prime q) :=
  ⟨8, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_188 :
    ∃ x : ℕ, 0 < x ∧ x < 188 ∧ let q := 188 ^ 2 + 188 * x + x ^ 2; (188 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (188 - x) ∧ Nat.Prime q) :=
  ⟨7, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_189 :
    ∃ x : ℕ, 0 < x ∧ x < 189 ∧ let q := 189 ^ 2 + 189 * x + x ^ 2; (189 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (189 - x) ∧ Nat.Prime q) :=
  ⟨32, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_190 :
    ∃ x : ℕ, 0 < x ∧ x < 190 ∧ let q := 190 ^ 2 + 190 * x + x ^ 2; (190 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (190 - x) ∧ Nat.Prime q) :=
  ⟨17, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_191 :
    ∃ x : ℕ, 0 < x ∧ x < 191 ∧ let q := 191 ^ 2 + 191 * x + x ^ 2; (191 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (191 - x) ∧ Nat.Prime q) :=
  ⟨12, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_192 :
    ∃ x : ℕ, 0 < x ∧ x < 192 ∧ let q := 192 ^ 2 + 192 * x + x ^ 2; (192 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (192 - x) ∧ Nat.Prime q) :=
  ⟨1, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_193 :
    ∃ x : ℕ, 0 < x ∧ x < 193 ∧ let q := 193 ^ 2 + 193 * x + x ^ 2; (193 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (193 - x) ∧ Nat.Prime q) :=
  ⟨12, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_194 :
    ∃ x : ℕ, 0 < x ∧ x < 194 ∧ let q := 194 ^ 2 + 194 * x + x ^ 2; (194 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (194 - x) ∧ Nat.Prime q) :=
  ⟨1, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_195 :
    ∃ x : ℕ, 0 < x ∧ x < 195 ∧ let q := 195 ^ 2 + 195 * x + x ^ 2; (195 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (195 - x) ∧ Nat.Prime q) :=
  ⟨4, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_196 :
    ∃ x : ℕ, 0 < x ∧ x < 196 ∧ let q := 196 ^ 2 + 196 * x + x ^ 2; (196 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (196 - x) ∧ Nat.Prime q) :=
  ⟨39, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_197 :
    ∃ x : ℕ, 0 < x ∧ x < 197 ∧ let q := 197 ^ 2 + 197 * x + x ^ 2; (197 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (197 - x) ∧ Nat.Prime q) :=
  ⟨34, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_198 :
    ∃ x : ℕ, 0 < x ∧ x < 198 ∧ let q := 198 ^ 2 + 198 * x + x ^ 2; (198 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (198 - x) ∧ Nat.Prime q) :=
  ⟨7, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_199 :
    ∃ x : ℕ, 0 < x ∧ x < 199 ∧ let q := 199 ^ 2 + 199 * x + x ^ 2; (199 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (199 - x) ∧ Nat.Prime q) :=
  ⟨8, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_200 :
    ∃ x : ℕ, 0 < x ∧ x < 200 ∧ let q := 200 ^ 2 + 200 * x + x ^ 2; (200 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (200 - x) ∧ Nat.Prime q) :=
  ⟨3, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_201 :
    ∃ x : ℕ, 0 < x ∧ x < 201 ∧ let q := 201 ^ 2 + 201 * x + x ^ 2; (201 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (201 - x) ∧ Nat.Prime q) :=
  ⟨4, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_202 :
    ∃ x : ℕ, 0 < x ∧ x < 202 ∧ let q := 202 ^ 2 + 202 * x + x ^ 2; (202 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (202 - x) ∧ Nat.Prime q) :=
  ⟨9, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_203 :
    ∃ x : ℕ, 0 < x ∧ x < 203 ∧ let q := 203 ^ 2 + 203 * x + x ^ 2; (203 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (203 - x) ∧ Nat.Prime q) :=
  ⟨6, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_204 :
    ∃ x : ℕ, 0 < x ∧ x < 204 ∧ let q := 204 ^ 2 + 204 * x + x ^ 2; (204 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (204 - x) ∧ Nat.Prime q) :=
  ⟨7, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_205 :
    ∃ x : ℕ, 0 < x ∧ x < 205 ∧ let q := 205 ^ 2 + 205 * x + x ^ 2; (205 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (205 - x) ∧ Nat.Prime q) :=
  ⟨6, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_206 :
    ∃ x : ℕ, 0 < x ∧ x < 206 ∧ let q := 206 ^ 2 + 206 * x + x ^ 2; (206 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (206 - x) ∧ Nat.Prime q) :=
  ⟨9, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_207 :
    ∃ x : ℕ, 0 < x ∧ x < 207 ∧ let q := 207 ^ 2 + 207 * x + x ^ 2; (207 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (207 - x) ∧ Nat.Prime q) :=
  ⟨14, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_208 :
    ∃ x : ℕ, 0 < x ∧ x < 208 ∧ let q := 208 ^ 2 + 208 * x + x ^ 2; (208 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (208 - x) ∧ Nat.Prime q) :=
  ⟨11, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_209 :
    ∃ x : ℕ, 0 < x ∧ x < 209 ∧ let q := 209 ^ 2 + 209 * x + x ^ 2; (209 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (209 - x) ∧ Nat.Prime q) :=
  ⟨36, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_210 :
    ∃ x : ℕ, 0 < x ∧ x < 210 ∧ let q := 210 ^ 2 + 210 * x + x ^ 2; (210 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (210 - x) ∧ Nat.Prime q) :=
  ⟨29, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_211 :
    ∃ x : ℕ, 0 < x ∧ x < 211 ∧ let q := 211 ^ 2 + 211 * x + x ^ 2; (211 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (211 - x) ∧ Nat.Prime q) :=
  ⟨54, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_212 :
    ∃ x : ℕ, 0 < x ∧ x < 212 ∧ let q := 212 ^ 2 + 212 * x + x ^ 2; (212 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (212 - x) ∧ Nat.Prime q) :=
  ⟨13, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_213 :
    ∃ x : ℕ, 0 < x ∧ x < 213 ∧ let q := 213 ^ 2 + 213 * x + x ^ 2; (213 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (213 - x) ∧ Nat.Prime q) :=
  ⟨16, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_214 :
    ∃ x : ℕ, 0 < x ∧ x < 214 ∧ let q := 214 ^ 2 + 214 * x + x ^ 2; (214 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (214 - x) ∧ Nat.Prime q) :=
  ⟨3, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_215 :
    ∃ x : ℕ, 0 < x ∧ x < 215 ∧ let q := 215 ^ 2 + 215 * x + x ^ 2; (215 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (215 - x) ∧ Nat.Prime q) :=
  ⟨16, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_216 :
    ∃ x : ℕ, 0 < x ∧ x < 216 ∧ let q := 216 ^ 2 + 216 * x + x ^ 2; (216 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (216 - x) ∧ Nat.Prime q) :=
  ⟨23, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_217 :
    ∃ x : ℕ, 0 < x ∧ x < 217 ∧ let q := 217 ^ 2 + 217 * x + x ^ 2; (217 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (217 - x) ∧ Nat.Prime q) :=
  ⟨20, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_218 :
    ∃ x : ℕ, 0 < x ∧ x < 218 ∧ let q := 218 ^ 2 + 218 * x + x ^ 2; (218 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (218 - x) ∧ Nat.Prime q) :=
  ⟨19, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_219 :
    ∃ x : ℕ, 0 < x ∧ x < 219 ∧ let q := 219 ^ 2 + 219 * x + x ^ 2; (219 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (219 - x) ∧ Nat.Prime q) :=
  ⟨26, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_220 :
    ∃ x : ℕ, 0 < x ∧ x < 220 ∧ let q := 220 ^ 2 + 220 * x + x ^ 2; (220 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (220 - x) ∧ Nat.Prime q) :=
  ⟨9, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_221 :
    ∃ x : ℕ, 0 < x ∧ x < 221 ∧ let q := 221 ^ 2 + 221 * x + x ^ 2; (221 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (221 - x) ∧ Nat.Prime q) :=
  ⟨10, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_222 :
    ∃ x : ℕ, 0 < x ∧ x < 222 ∧ let q := 222 ^ 2 + 222 * x + x ^ 2; (222 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (222 - x) ∧ Nat.Prime q) :=
  ⟨23, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_223 :
    ∃ x : ℕ, 0 < x ∧ x < 223 ∧ let q := 223 ^ 2 + 223 * x + x ^ 2; (223 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (223 - x) ∧ Nat.Prime q) :=
  ⟨42, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_224 :
    ∃ x : ℕ, 0 < x ∧ x < 224 ∧ let q := 224 ^ 2 + 224 * x + x ^ 2; (224 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (224 - x) ∧ Nat.Prime q) :=
  ⟨25, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_225 :
    ∃ x : ℕ, 0 < x ∧ x < 225 ∧ let q := 225 ^ 2 + 225 * x + x ^ 2; (225 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (225 - x) ∧ Nat.Prime q) :=
  ⟨28, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_226 :
    ∃ x : ℕ, 0 < x ∧ x < 226 ∧ let q := 226 ^ 2 + 226 * x + x ^ 2; (226 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (226 - x) ∧ Nat.Prime q) :=
  ⟨47, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_227 :
    ∃ x : ℕ, 0 < x ∧ x < 227 ∧ let q := 227 ^ 2 + 227 * x + x ^ 2; (227 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (227 - x) ∧ Nat.Prime q) :=
  ⟨4, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_228 :
    ∃ x : ℕ, 0 < x ∧ x < 228 ∧ let q := 228 ^ 2 + 228 * x + x ^ 2; (228 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (228 - x) ∧ Nat.Prime q) :=
  ⟨5, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_229 :
    ∃ x : ℕ, 0 < x ∧ x < 229 ∧ let q := 229 ^ 2 + 229 * x + x ^ 2; (229 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (229 - x) ∧ Nat.Prime q) :=
  ⟨2, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_230 :
    ∃ x : ℕ, 0 < x ∧ x < 230 ∧ let q := 230 ^ 2 + 230 * x + x ^ 2; (230 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (230 - x) ∧ Nat.Prime q) :=
  ⟨7, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_231 :
    ∃ x : ℕ, 0 < x ∧ x < 231 ∧ let q := 231 ^ 2 + 231 * x + x ^ 2; (231 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (231 - x) ∧ Nat.Prime q) :=
  ⟨50, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_232 :
    ∃ x : ℕ, 0 < x ∧ x < 232 ∧ let q := 232 ^ 2 + 232 * x + x ^ 2; (232 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (232 - x) ∧ Nat.Prime q) :=
  ⟨5, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_233 :
    ∃ x : ℕ, 0 < x ∧ x < 233 ∧ let q := 233 ^ 2 + 233 * x + x ^ 2; (233 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (233 - x) ∧ Nat.Prime q) :=
  ⟨34, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_234 :
    ∃ x : ℕ, 0 < x ∧ x < 234 ∧ let q := 234 ^ 2 + 234 * x + x ^ 2; (234 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (234 - x) ∧ Nat.Prime q) :=
  ⟨7, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_235 :
    ∃ x : ℕ, 0 < x ∧ x < 235 ∧ let q := 235 ^ 2 + 235 * x + x ^ 2; (235 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (235 - x) ∧ Nat.Prime q) :=
  ⟨6, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_236 :
    ∃ x : ℕ, 0 < x ∧ x < 236 ∧ let q := 236 ^ 2 + 236 * x + x ^ 2; (236 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (236 - x) ∧ Nat.Prime q) :=
  ⟨7, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_237 :
    ∃ x : ℕ, 0 < x ∧ x < 237 ∧ let q := 237 ^ 2 + 237 * x + x ^ 2; (237 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (237 - x) ∧ Nat.Prime q) :=
  ⟨8, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_238 :
    ∃ x : ℕ, 0 < x ∧ x < 238 ∧ let q := 238 ^ 2 + 238 * x + x ^ 2; (238 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (238 - x) ∧ Nat.Prime q) :=
  ⟨5, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_239 :
    ∃ x : ℕ, 0 < x ∧ x < 239 ∧ let q := 239 ^ 2 + 239 * x + x ^ 2; (239 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (239 - x) ∧ Nat.Prime q) :=
  ⟨10, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_240 :
    ∃ x : ℕ, 0 < x ∧ x < 240 ∧ let q := 240 ^ 2 + 240 * x + x ^ 2; (240 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (240 - x) ∧ Nat.Prime q) :=
  ⟨13, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_241 :
    ∃ x : ℕ, 0 < x ∧ x < 241 ∧ let q := 241 ^ 2 + 241 * x + x ^ 2; (241 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (241 - x) ∧ Nat.Prime q) :=
  ⟨2, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_242 :
    ∃ x : ℕ, 0 < x ∧ x < 242 ∧ let q := 242 ^ 2 + 242 * x + x ^ 2; (242 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (242 - x) ∧ Nat.Prime q) :=
  ⟨13, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_243 :
    ∃ x : ℕ, 0 < x ∧ x < 243 ∧ let q := 243 ^ 2 + 243 * x + x ^ 2; (243 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (243 - x) ∧ Nat.Prime q) :=
  ⟨2, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_244 :
    ∃ x : ℕ, 0 < x ∧ x < 244 ∧ let q := 244 ^ 2 + 244 * x + x ^ 2; (244 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (244 - x) ∧ Nat.Prime q) :=
  ⟨15, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_245 :
    ∃ x : ℕ, 0 < x ∧ x < 245 ∧ let q := 245 ^ 2 + 245 * x + x ^ 2; (245 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (245 - x) ∧ Nat.Prime q) :=
  ⟨22, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_246 :
    ∃ x : ℕ, 0 < x ∧ x < 246 ∧ let q := 246 ^ 2 + 246 * x + x ^ 2; (246 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (246 - x) ∧ Nat.Prime q) :=
  ⟨19, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_247 :
    ∃ x : ℕ, 0 < x ∧ x < 247 ∧ let q := 247 ^ 2 + 247 * x + x ^ 2; (247 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (247 - x) ∧ Nat.Prime q) :=
  ⟨14, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_248 :
    ∃ x : ℕ, 0 < x ∧ x < 248 ∧ let q := 248 ^ 2 + 248 * x + x ^ 2; (248 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (248 - x) ∧ Nat.Prime q) :=
  ⟨15, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_249 :
    ∃ x : ℕ, 0 < x ∧ x < 249 ∧ let q := 249 ^ 2 + 249 * x + x ^ 2; (249 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (249 - x) ∧ Nat.Prime q) :=
  ⟨10, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_250 :
    ∃ x : ℕ, 0 < x ∧ x < 250 ∧ let q := 250 ^ 2 + 250 * x + x ^ 2; (250 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (250 - x) ∧ Nat.Prime q) :=
  ⟨11, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_251 :
    ∃ x : ℕ, 0 < x ∧ x < 251 ∧ let q := 251 ^ 2 + 251 * x + x ^ 2; (251 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (251 - x) ∧ Nat.Prime q) :=
  ⟨18, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_252 :
    ∃ x : ℕ, 0 < x ∧ x < 252 ∧ let q := 252 ^ 2 + 252 * x + x ^ 2; (252 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (252 - x) ∧ Nat.Prime q) :=
  ⟨13, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_253 :
    ∃ x : ℕ, 0 < x ∧ x < 253 ∧ let q := 253 ^ 2 + 253 * x + x ^ 2; (253 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (253 - x) ∧ Nat.Prime q) :=
  ⟨12, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_254 :
    ∃ x : ℕ, 0 < x ∧ x < 254 ∧ let q := 254 ^ 2 + 254 * x + x ^ 2; (254 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (254 - x) ∧ Nat.Prime q) :=
  ⟨3, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_255 :
    ∃ x : ℕ, 0 < x ∧ x < 255 ∧ let q := 255 ^ 2 + 255 * x + x ^ 2; (255 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (255 - x) ∧ Nat.Prime q) :=
  ⟨14, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_256 :
    ∃ x : ℕ, 0 < x ∧ x < 256 ∧ let q := 256 ^ 2 + 256 * x + x ^ 2; (256 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (256 - x) ∧ Nat.Prime q) :=
  ⟨5, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_257 :
    ∃ x : ℕ, 0 < x ∧ x < 257 ∧ let q := 257 ^ 2 + 257 * x + x ^ 2; (257 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (257 - x) ∧ Nat.Prime q) :=
  ⟨18, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_258 :
    ∃ x : ℕ, 0 < x ∧ x < 258 ∧ let q := 258 ^ 2 + 258 * x + x ^ 2; (258 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (258 - x) ∧ Nat.Prime q) :=
  ⟨29, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_259 :
    ∃ x : ℕ, 0 < x ∧ x < 259 ∧ let q := 259 ^ 2 + 259 * x + x ^ 2; (259 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (259 - x) ∧ Nat.Prime q) :=
  ⟨20, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_260 :
    ∃ x : ℕ, 0 < x ∧ x < 260 ∧ let q := 260 ^ 2 + 260 * x + x ^ 2; (260 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (260 - x) ∧ Nat.Prime q) :=
  ⟨3, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_261 :
    ∃ x : ℕ, 0 < x ∧ x < 261 ∧ let q := 261 ^ 2 + 261 * x + x ^ 2; (261 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (261 - x) ∧ Nat.Prime q) :=
  ⟨28, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_262 :
    ∃ x : ℕ, 0 < x ∧ x < 262 ∧ let q := 262 ^ 2 + 262 * x + x ^ 2; (262 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (262 - x) ∧ Nat.Prime q) :=
  ⟨11, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_263 :
    ∃ x : ℕ, 0 < x ∧ x < 263 ∧ let q := 263 ^ 2 + 263 * x + x ^ 2; (263 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (263 - x) ∧ Nat.Prime q) :=
  ⟨6, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_264 :
    ∃ x : ℕ, 0 < x ∧ x < 264 ∧ let q := 264 ^ 2 + 264 * x + x ^ 2; (264 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (264 - x) ∧ Nat.Prime q) :=
  ⟨7, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_265 :
    ∃ x : ℕ, 0 < x ∧ x < 265 ∧ let q := 265 ^ 2 + 265 * x + x ^ 2; (265 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (265 - x) ∧ Nat.Prime q) :=
  ⟨14, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_266 :
    ∃ x : ℕ, 0 < x ∧ x < 266 ∧ let q := 266 ^ 2 + 266 * x + x ^ 2; (266 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (266 - x) ∧ Nat.Prime q) :=
  ⟨3, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_267 :
    ∃ x : ℕ, 0 < x ∧ x < 267 ∧ let q := 267 ^ 2 + 267 * x + x ^ 2; (267 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (267 - x) ∧ Nat.Prime q) :=
  ⟨28, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_268 :
    ∃ x : ℕ, 0 < x ∧ x < 268 ∧ let q := 268 ^ 2 + 268 * x + x ^ 2; (268 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (268 - x) ∧ Nat.Prime q) :=
  ⟨5, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_269 :
    ∃ x : ℕ, 0 < x ∧ x < 269 ∧ let q := 269 ^ 2 + 269 * x + x ^ 2; (269 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (269 - x) ∧ Nat.Prime q) :=
  ⟨18, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_270 :
    ∃ x : ℕ, 0 < x ∧ x < 270 ∧ let q := 270 ^ 2 + 270 * x + x ^ 2; (270 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (270 - x) ∧ Nat.Prime q) :=
  ⟨13, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_271 :
    ∃ x : ℕ, 0 < x ∧ x < 271 ∧ let q := 271 ^ 2 + 271 * x + x ^ 2; (271 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (271 - x) ∧ Nat.Prime q) :=
  ⟨14, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_272 :
    ∃ x : ℕ, 0 < x ∧ x < 272 ∧ let q := 272 ^ 2 + 272 * x + x ^ 2; (272 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (272 - x) ∧ Nat.Prime q) :=
  ⟨1, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_273 :
    ∃ x : ℕ, 0 < x ∧ x < 273 ∧ let q := 273 ^ 2 + 273 * x + x ^ 2; (273 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (273 - x) ∧ Nat.Prime q) :=
  ⟨2, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_274 :
    ∃ x : ℕ, 0 < x ∧ x < 274 ∧ let q := 274 ^ 2 + 274 * x + x ^ 2; (274 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (274 - x) ∧ Nat.Prime q) :=
  ⟨5, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_275 :
    ∃ x : ℕ, 0 < x ∧ x < 275 ∧ let q := 275 ^ 2 + 275 * x + x ^ 2; (275 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (275 - x) ∧ Nat.Prime q) :=
  ⟨34, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_276 :
    ∃ x : ℕ, 0 < x ∧ x < 276 ∧ let q := 276 ^ 2 + 276 * x + x ^ 2; (276 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (276 - x) ∧ Nat.Prime q) :=
  ⟨7, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_277 :
    ∃ x : ℕ, 0 < x ∧ x < 277 ∧ let q := 277 ^ 2 + 277 * x + x ^ 2; (277 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (277 - x) ∧ Nat.Prime q) :=
  ⟨6, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_278 :
    ∃ x : ℕ, 0 < x ∧ x < 278 ∧ let q := 278 ^ 2 + 278 * x + x ^ 2; (278 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (278 - x) ∧ Nat.Prime q) :=
  ⟨1, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_279 :
    ∃ x : ℕ, 0 < x ∧ x < 279 ∧ let q := 279 ^ 2 + 279 * x + x ^ 2; (279 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (279 - x) ∧ Nat.Prime q) :=
  ⟨16, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_280 :
    ∃ x : ℕ, 0 < x ∧ x < 280 ∧ let q := 280 ^ 2 + 280 * x + x ^ 2; (280 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (280 - x) ∧ Nat.Prime q) :=
  ⟨9, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_281 :
    ∃ x : ℕ, 0 < x ∧ x < 281 ∧ let q := 281 ^ 2 + 281 * x + x ^ 2; (281 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (281 - x) ∧ Nat.Prime q) :=
  ⟨40, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_282 :
    ∃ x : ℕ, 0 < x ∧ x < 282 ∧ let q := 282 ^ 2 + 282 * x + x ^ 2; (282 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (282 - x) ∧ Nat.Prime q) :=
  ⟨19, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_283 :
    ∃ x : ℕ, 0 < x ∧ x < 283 ∧ let q := 283 ^ 2 + 283 * x + x ^ 2; (283 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (283 - x) ∧ Nat.Prime q) :=
  ⟨14, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_284 :
    ∃ x : ℕ, 0 < x ∧ x < 284 ∧ let q := 284 ^ 2 + 284 * x + x ^ 2; (284 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (284 - x) ∧ Nat.Prime q) :=
  ⟨3, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_285 :
    ∃ x : ℕ, 0 < x ∧ x < 285 ∧ let q := 285 ^ 2 + 285 * x + x ^ 2; (285 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (285 - x) ∧ Nat.Prime q) :=
  ⟨2, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_286 :
    ∃ x : ℕ, 0 < x ∧ x < 286 ∧ let q := 286 ^ 2 + 286 * x + x ^ 2; (286 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (286 - x) ∧ Nat.Prime q) :=
  ⟨15, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_287 :
    ∃ x : ℕ, 0 < x ∧ x < 287 ∧ let q := 287 ^ 2 + 287 * x + x ^ 2; (287 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (287 - x) ∧ Nat.Prime q) :=
  ⟨6, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_288 :
    ∃ x : ℕ, 0 < x ∧ x < 288 ∧ let q := 288 ^ 2 + 288 * x + x ^ 2; (288 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (288 - x) ∧ Nat.Prime q) :=
  ⟨7, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_289 :
    ∃ x : ℕ, 0 < x ∧ x < 289 ∧ let q := 289 ^ 2 + 289 * x + x ^ 2; (289 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (289 - x) ∧ Nat.Prime q) :=
  ⟨12, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_290 :
    ∃ x : ℕ, 0 < x ∧ x < 290 ∧ let q := 290 ^ 2 + 290 * x + x ^ 2; (290 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (290 - x) ∧ Nat.Prime q) :=
  ⟨7, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_291 :
    ∃ x : ℕ, 0 < x ∧ x < 291 ∧ let q := 291 ^ 2 + 291 * x + x ^ 2; (291 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (291 - x) ∧ Nat.Prime q) :=
  ⟨10, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_292 :
    ∃ x : ℕ, 0 < x ∧ x < 292 ∧ let q := 292 ^ 2 + 292 * x + x ^ 2; (292 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (292 - x) ∧ Nat.Prime q) :=
  ⟨9, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_293 :
    ∃ x : ℕ, 0 < x ∧ x < 293 ∧ let q := 293 ^ 2 + 293 * x + x ^ 2; (293 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (293 - x) ∧ Nat.Prime q) :=
  ⟨16, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_294 :
    ∃ x : ℕ, 0 < x ∧ x < 294 ∧ let q := 294 ^ 2 + 294 * x + x ^ 2; (294 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (294 - x) ∧ Nat.Prime q) :=
  ⟨43, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_295 :
    ∃ x : ℕ, 0 < x ∧ x < 295 ∧ let q := 295 ^ 2 + 295 * x + x ^ 2; (295 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (295 - x) ∧ Nat.Prime q) :=
  ⟨12, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_296 :
    ∃ x : ℕ, 0 < x ∧ x < 296 ∧ let q := 296 ^ 2 + 296 * x + x ^ 2; (296 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (296 - x) ∧ Nat.Prime q) :=
  ⟨3, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_297 :
    ∃ x : ℕ, 0 < x ∧ x < 297 ∧ let q := 297 ^ 2 + 297 * x + x ^ 2; (297 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (297 - x) ∧ Nat.Prime q) :=
  ⟨4, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_298 :
    ∃ x : ℕ, 0 < x ∧ x < 298 ∧ let q := 298 ^ 2 + 298 * x + x ^ 2; (298 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (298 - x) ∧ Nat.Prime q) :=
  ⟨27, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_299 :
    ∃ x : ℕ, 0 < x ∧ x < 299 ∧ let q := 299 ^ 2 + 299 * x + x ^ 2; (299 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (299 - x) ∧ Nat.Prime q) :=
  ⟨16, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_300 :
    ∃ x : ℕ, 0 < x ∧ x < 300 ∧ let q := 300 ^ 2 + 300 * x + x ^ 2; (300 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (300 - x) ∧ Nat.Prime q) :=
  ⟨23, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_301 :
    ∃ x : ℕ, 0 < x ∧ x < 301 ∧ let q := 301 ^ 2 + 301 * x + x ^ 2; (301 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (301 - x) ∧ Nat.Prime q) :=
  ⟨20, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_302 :
    ∃ x : ℕ, 0 < x ∧ x < 302 ∧ let q := 302 ^ 2 + 302 * x + x ^ 2; (302 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (302 - x) ∧ Nat.Prime q) :=
  ⟨19, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_303 :
    ∃ x : ℕ, 0 < x ∧ x < 303 ∧ let q := 303 ^ 2 + 303 * x + x ^ 2; (303 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (303 - x) ∧ Nat.Prime q) :=
  ⟨20, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_304 :
    ∃ x : ℕ, 0 < x ∧ x < 304 ∧ let q := 304 ^ 2 + 304 * x + x ^ 2; (304 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (304 - x) ∧ Nat.Prime q) :=
  ⟨11, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_305 :
    ∃ x : ℕ, 0 < x ∧ x < 305 ∧ let q := 305 ^ 2 + 305 * x + x ^ 2; (305 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (305 - x) ∧ Nat.Prime q) :=
  ⟨34, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_306 :
    ∃ x : ℕ, 0 < x ∧ x < 306 ∧ let q := 306 ^ 2 + 306 * x + x ^ 2; (306 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (306 - x) ∧ Nat.Prime q) :=
  ⟨23, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩

private theorem block_157_181 (k : ℕ) (hlo : 157 ≤ k) (hhi : k ≤ 181) :
    ∃ x : ℕ, 0 < x ∧ x < k ∧ let q := k ^ 2 + k * x + x ^ 2; (k - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (k - x) ∧ Nat.Prime q) := by
  interval_cases k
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
  · exact exists_176
  · exact exists_177
  · exact exists_178
  · exact exists_179
  · exact exists_180
  · exact exists_181
private theorem block_182_206 (k : ℕ) (hlo : 182 ≤ k) (hhi : k ≤ 206) :
    ∃ x : ℕ, 0 < x ∧ x < k ∧ let q := k ^ 2 + k * x + x ^ 2; (k - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (k - x) ∧ Nat.Prime q) := by
  interval_cases k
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
  · exact exists_201
  · exact exists_202
  · exact exists_203
  · exact exists_204
  · exact exists_205
  · exact exists_206
private theorem block_207_231 (k : ℕ) (hlo : 207 ≤ k) (hhi : k ≤ 231) :
    ∃ x : ℕ, 0 < x ∧ x < k ∧ let q := k ^ 2 + k * x + x ^ 2; (k - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (k - x) ∧ Nat.Prime q) := by
  interval_cases k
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
  · exact exists_226
  · exact exists_227
  · exact exists_228
  · exact exists_229
  · exact exists_230
  · exact exists_231
private theorem block_232_256 (k : ℕ) (hlo : 232 ≤ k) (hhi : k ≤ 256) :
    ∃ x : ℕ, 0 < x ∧ x < k ∧ let q := k ^ 2 + k * x + x ^ 2; (k - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (k - x) ∧ Nat.Prime q) := by
  interval_cases k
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
  · exact exists_251
  · exact exists_252
  · exact exists_253
  · exact exists_254
  · exact exists_255
  · exact exists_256
private theorem block_257_281 (k : ℕ) (hlo : 257 ≤ k) (hhi : k ≤ 281) :
    ∃ x : ℕ, 0 < x ∧ x < k ∧ let q := k ^ 2 + k * x + x ^ 2; (k - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (k - x) ∧ Nat.Prime q) := by
  interval_cases k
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
  · exact exists_276
  · exact exists_277
  · exact exists_278
  · exact exists_279
  · exact exists_280
  · exact exists_281
private theorem block_282_306 (k : ℕ) (hlo : 282 ≤ k) (hhi : k ≤ 306) :
    ∃ x : ℕ, 0 < x ∧ x < k ∧ let q := k ^ 2 + k * x + x ^ 2; (k - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (k - x) ∧ Nat.Prime q) := by
  interval_cases k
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
  · exact exists_301
  · exact exists_302
  · exact exists_303
  · exact exists_304
  · exact exists_305
  · exact exists_306

private theorem of_range (k : ℕ) (hlo : 157 ≤ k) (hN : k ≤ 306) :
    ∃ x : ℕ, 0 < x ∧ x < k ∧ let q := k ^ 2 + k * x + x ^ 2; (k - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (k - x) ∧ Nat.Prime q) := by
  rcases Nat.lt_or_ge k 182 with h182 | h182
  · exact block_157_181 k hlo (Nat.lt_succ_iff.mp h182)
  rcases Nat.lt_or_ge k 207 with h207 | h207
  · exact block_182_206 k h182 (Nat.lt_succ_iff.mp h207)
  rcases Nat.lt_or_ge k 232 with h232 | h232
  · exact block_207_231 k h207 (Nat.lt_succ_iff.mp h232)
  rcases Nat.lt_or_ge k 257 with h257 | h257
  · exact block_232_256 k h232 (Nat.lt_succ_iff.mp h257)
  rcases Nat.lt_or_ge k 282 with h282 | h282
  · exact block_257_281 k h257 (Nat.lt_succ_iff.mp h282)
  exact block_282_306 k h282 hN

def H1 : Prop := ∀ k : ℕ, 156 < k → k ≤ 306 → ∃ x : ℕ, 0 < x ∧ x < k ∧ let q := k ^ 2 + k * x + x ^ 2; (k - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (k - x) ∧ Nat.Prime q)

def H2 : Prop := ∀ k : ℕ, 306 < k → ∃ x : ℕ, 0 < x ∧ x < k ∧ let q := k ^ 2 + k * x + x ^ 2; (k - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (k - x) ∧ Nat.Prime q)

theorem H1_holds : H1 := by
  intro k hlo hhi
  have hl : 157 ≤ k := by omega
  exact of_range k hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a276825_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 306
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_oeis_a276825_R1_H2_R1_H1_R1_H2_R1
