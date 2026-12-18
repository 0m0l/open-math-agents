import OMAReductions.R_oeis_a397526_R1
import Mathlib

/-
  Every n with 200 < n ≤ 350 and 0 < n has primes p, q with 6n = p + q and with
  2p+1 and 4q+1 also prime. The leftover is the same claim for every n > 350.
-/

namespace OMA.R_oeis_a397526_R1_H2_R1

private theorem prime_5 : Nat.Prime 5 := by norm_num
private theorem prime_11 : Nat.Prime 11 := by norm_num
private theorem prime_23 : Nat.Prime 23 := by norm_num
private theorem prime_29 : Nat.Prime 29 := by norm_num
private theorem prime_41 : Nat.Prime 41 := by norm_num
private theorem prime_47 : Nat.Prime 47 := by norm_num
private theorem prime_53 : Nat.Prime 53 := by norm_num
private theorem prime_59 : Nat.Prime 59 := by norm_num
private theorem prime_83 : Nat.Prime 83 := by norm_num
private theorem prime_89 : Nat.Prime 89 := by norm_num
private theorem prime_107 : Nat.Prime 107 := by norm_num
private theorem prime_113 : Nat.Prime 113 := by norm_num
private theorem prime_131 : Nat.Prime 131 := by norm_num
private theorem prime_167 : Nat.Prime 167 := by norm_num
private theorem prime_173 : Nat.Prime 173 := by norm_num
private theorem prime_179 : Nat.Prime 179 := by norm_num
private theorem prime_191 : Nat.Prime 191 := by norm_num
private theorem prime_227 : Nat.Prime 227 := by norm_num
private theorem prime_233 : Nat.Prime 233 := by norm_num
private theorem prime_251 : Nat.Prime 251 := by norm_num
private theorem prime_263 : Nat.Prime 263 := by norm_num
private theorem prime_281 : Nat.Prime 281 := by norm_num
private theorem prime_293 : Nat.Prime 293 := by norm_num
private theorem prime_347 : Nat.Prime 347 := by norm_num
private theorem prime_359 : Nat.Prime 359 := by norm_num
private theorem prime_383 : Nat.Prime 383 := by norm_num
private theorem prime_431 : Nat.Prime 431 := by norm_num
private theorem prime_467 : Nat.Prime 467 := by norm_num
private theorem prime_491 : Nat.Prime 491 := by norm_num
private theorem prime_503 : Nat.Prime 503 := by norm_num
private theorem prime_563 : Nat.Prime 563 := by norm_num
private theorem prime_587 : Nat.Prime 587 := by norm_num
private theorem prime_641 : Nat.Prime 641 := by norm_num
private theorem prime_719 : Nat.Prime 719 := by norm_num
private theorem prime_863 : Nat.Prime 863 := by norm_num
private theorem prime_983 : Nat.Prime 983 := by norm_num
private theorem prime_997 : Nat.Prime 997 := by norm_num
private theorem prime_1033 : Nat.Prime 1033 := by norm_num
private theorem prime_1039 : Nat.Prime 1039 := by norm_num
private theorem prime_1087 : Nat.Prime 1087 := by norm_num
private theorem prime_1093 : Nat.Prime 1093 := by norm_num
private theorem prime_1123 : Nat.Prime 1123 := by norm_num
private theorem prime_1129 : Nat.Prime 1129 := by norm_num
private theorem prime_1283 : Nat.Prime 1283 := by norm_num
private theorem prime_1297 : Nat.Prime 1297 := by norm_num
private theorem prime_1327 : Nat.Prime 1327 := by norm_num
private theorem prime_1423 : Nat.Prime 1423 := by norm_num
private theorem prime_1429 : Nat.Prime 1429 := by norm_num
private theorem prime_1453 : Nat.Prime 1453 := by norm_num
private theorem prime_1543 : Nat.Prime 1543 := by norm_num
private theorem prime_1549 : Nat.Prime 1549 := by norm_num
private theorem prime_1567 : Nat.Prime 1567 := by norm_num
private theorem prime_1579 : Nat.Prime 1579 := by norm_num
private theorem prime_1597 : Nat.Prime 1597 := by norm_num
private theorem prime_1663 : Nat.Prime 1663 := by norm_num
private theorem prime_1753 : Nat.Prime 1753 := by norm_num
private theorem prime_1777 : Nat.Prime 1777 := by norm_num
private theorem prime_1879 : Nat.Prime 1879 := by norm_num
private theorem prime_1987 : Nat.Prime 1987 := by norm_num
private theorem prime_2017 : Nat.Prime 2017 := by norm_num
private theorem prime_2029 : Nat.Prime 2029 := by norm_num
private theorem prime_3989 : Nat.Prime 3989 := by norm_num
private theorem prime_4133 : Nat.Prime 4133 := by norm_num
private theorem prime_4157 : Nat.Prime 4157 := by norm_num
private theorem prime_4349 : Nat.Prime 4349 := by norm_num
private theorem prime_4373 : Nat.Prime 4373 := by norm_num
private theorem prime_4493 : Nat.Prime 4493 := by norm_num
private theorem prime_4517 : Nat.Prime 4517 := by norm_num
private theorem prime_5189 : Nat.Prime 5189 := by norm_num
private theorem prime_5309 : Nat.Prime 5309 := by norm_num
private theorem prime_5693 : Nat.Prime 5693 := by norm_num
private theorem prime_5717 : Nat.Prime 5717 := by norm_num
private theorem prime_5813 : Nat.Prime 5813 := by norm_num
private theorem prime_6173 : Nat.Prime 6173 := by norm_num
private theorem prime_6197 : Nat.Prime 6197 := by norm_num
private theorem prime_6269 : Nat.Prime 6269 := by norm_num
private theorem prime_6317 : Nat.Prime 6317 := by norm_num
private theorem prime_6389 : Nat.Prime 6389 := by norm_num
private theorem prime_6653 : Nat.Prime 6653 := by norm_num
private theorem prime_7013 : Nat.Prime 7013 := by norm_num
private theorem prime_7109 : Nat.Prime 7109 := by norm_num
private theorem prime_7517 : Nat.Prime 7517 := by norm_num
private theorem prime_7949 : Nat.Prime 7949 := by norm_num
private theorem prime_8069 : Nat.Prime 8069 := by norm_num
private theorem prime_8117 : Nat.Prime 8117 := by norm_num

private theorem exists_201 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 201 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨83, 1123, prime_83, prime_1123, by decide, prime_167, prime_4493⟩
private theorem exists_202 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 202 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨83, 1129, prime_83, prime_1129, by decide, prime_167, prime_4517⟩
private theorem exists_203 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 203 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨89, 1129, prime_89, prime_1129, by decide, prime_179, prime_4517⟩
private theorem exists_204 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 204 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨131, 1093, prime_131, prime_1093, by decide, prime_263, prime_4373⟩
private theorem exists_205 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 205 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨191, 1039, prime_191, prime_1039, by decide, prime_383, prime_4157⟩
private theorem exists_206 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 206 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨113, 1123, prime_113, prime_1123, by decide, prime_227, prime_4493⟩
private theorem exists_207 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 207 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨113, 1129, prime_113, prime_1129, by decide, prime_227, prime_4517⟩
private theorem exists_208 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 208 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨251, 997, prime_251, prime_997, by decide, prime_503, prime_3989⟩
private theorem exists_209 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 209 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨131, 1123, prime_131, prime_1123, by decide, prime_263, prime_4493⟩
private theorem exists_210 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 210 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨131, 1129, prime_131, prime_1129, by decide, prime_263, prime_4517⟩
private theorem exists_211 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 211 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨173, 1093, prime_173, prime_1093, by decide, prime_347, prime_4373⟩
private theorem exists_212 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 212 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨179, 1093, prime_179, prime_1093, by decide, prime_359, prime_4373⟩
private theorem exists_213 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 213 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨191, 1087, prime_191, prime_1087, by decide, prime_383, prime_4349⟩
private theorem exists_214 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 214 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨191, 1093, prime_191, prime_1093, by decide, prime_383, prime_4373⟩
private theorem exists_215 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 215 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨251, 1039, prime_251, prime_1039, by decide, prime_503, prime_4157⟩
private theorem exists_216 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 216 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨173, 1123, prime_173, prime_1123, by decide, prime_347, prime_4493⟩
private theorem exists_217 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 217 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨5, 1297, prime_5, prime_1297, by decide, prime_11, prime_5189⟩
private theorem exists_218 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 218 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨11, 1297, prime_11, prime_1297, by decide, prime_23, prime_5189⟩
private theorem exists_219 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 219 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨191, 1123, prime_191, prime_1123, by decide, prime_383, prime_4493⟩
private theorem exists_220 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 220 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨23, 1297, prime_23, prime_1297, by decide, prime_47, prime_5189⟩
private theorem exists_221 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 221 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨29, 1297, prime_29, prime_1297, by decide, prime_59, prime_5189⟩
private theorem exists_222 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 222 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨5, 1327, prime_5, prime_1327, by decide, prime_11, prime_5309⟩
private theorem exists_223 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 223 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨11, 1327, prime_11, prime_1327, by decide, prime_23, prime_5309⟩
private theorem exists_224 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 224 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨251, 1093, prime_251, prime_1093, by decide, prime_503, prime_4373⟩
private theorem exists_225 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 225 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨23, 1327, prime_23, prime_1327, by decide, prime_47, prime_5309⟩
private theorem exists_226 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 226 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨29, 1327, prime_29, prime_1327, by decide, prime_59, prime_5309⟩
private theorem exists_227 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 227 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨233, 1129, prime_233, prime_1129, by decide, prime_467, prime_4517⟩
private theorem exists_228 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 228 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨41, 1327, prime_41, prime_1327, by decide, prime_83, prime_5309⟩
private theorem exists_229 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 229 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨251, 1123, prime_251, prime_1123, by decide, prime_503, prime_4493⟩
private theorem exists_230 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 230 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨53, 1327, prime_53, prime_1327, by decide, prime_107, prime_5309⟩
private theorem exists_231 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 231 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨89, 1297, prime_89, prime_1297, by decide, prime_179, prime_5189⟩
private theorem exists_232 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 232 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨359, 1033, prime_359, prime_1033, by decide, prime_719, prime_4133⟩
private theorem exists_233 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 233 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨359, 1039, prime_359, prime_1039, by decide, prime_719, prime_4157⟩
private theorem exists_234 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 234 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨281, 1123, prime_281, prime_1123, by decide, prime_563, prime_4493⟩
private theorem exists_235 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 235 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨83, 1327, prime_83, prime_1327, by decide, prime_167, prime_5309⟩
private theorem exists_236 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 236 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨89, 1327, prime_89, prime_1327, by decide, prime_179, prime_5309⟩
private theorem exists_237 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 237 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨293, 1129, prime_293, prime_1129, by decide, prime_587, prime_4517⟩
private theorem exists_238 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 238 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨5, 1423, prime_5, prime_1423, by decide, prime_11, prime_5693⟩
private theorem exists_239 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 239 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨5, 1429, prime_5, prime_1429, by decide, prime_11, prime_5717⟩
private theorem exists_240 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 240 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨11, 1429, prime_11, prime_1429, by decide, prime_23, prime_5717⟩
private theorem exists_241 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 241 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨23, 1423, prime_23, prime_1423, by decide, prime_47, prime_5693⟩
private theorem exists_242 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 242 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨23, 1429, prime_23, prime_1429, by decide, prime_47, prime_5717⟩
private theorem exists_243 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 243 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨5, 1453, prime_5, prime_1453, by decide, prime_11, prime_5813⟩
private theorem exists_244 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 244 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨11, 1453, prime_11, prime_1453, by decide, prime_23, prime_5813⟩
private theorem exists_245 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 245 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨41, 1429, prime_41, prime_1429, by decide, prime_83, prime_5717⟩
private theorem exists_246 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 246 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨23, 1453, prime_23, prime_1453, by decide, prime_47, prime_5813⟩
private theorem exists_247 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 247 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨29, 1453, prime_29, prime_1453, by decide, prime_59, prime_5813⟩
private theorem exists_248 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 248 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨191, 1297, prime_191, prime_1297, by decide, prime_383, prime_5189⟩
private theorem exists_249 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 249 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨41, 1453, prime_41, prime_1453, by decide, prime_83, prime_5813⟩
private theorem exists_250 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 250 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨173, 1327, prime_173, prime_1327, by decide, prime_347, prime_5309⟩
private theorem exists_251 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 251 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨53, 1453, prime_53, prime_1453, by decide, prime_107, prime_5813⟩
private theorem exists_252 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 252 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨83, 1429, prime_83, prime_1429, by decide, prime_167, prime_5717⟩
private theorem exists_253 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 253 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨89, 1429, prime_89, prime_1429, by decide, prime_179, prime_5717⟩
private theorem exists_254 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 254 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨431, 1093, prime_431, prime_1093, by decide, prime_863, prime_4373⟩
private theorem exists_255 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 255 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨233, 1297, prime_233, prime_1297, by decide, prime_467, prime_5189⟩
private theorem exists_256 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 256 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨83, 1453, prime_83, prime_1453, by decide, prime_167, prime_5813⟩
private theorem exists_257 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 257 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨89, 1453, prime_89, prime_1453, by decide, prime_179, prime_5813⟩
private theorem exists_258 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 258 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨5, 1543, prime_5, prime_1543, by decide, prime_11, prime_6173⟩
private theorem exists_259 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 259 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨5, 1549, prime_5, prime_1549, by decide, prime_11, prime_6197⟩
private theorem exists_260 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 260 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨11, 1549, prime_11, prime_1549, by decide, prime_23, prime_6197⟩
private theorem exists_261 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 261 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨23, 1543, prime_23, prime_1543, by decide, prime_47, prime_6173⟩
private theorem exists_262 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 262 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨5, 1567, prime_5, prime_1567, by decide, prime_11, prime_6269⟩
private theorem exists_263 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 263 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨11, 1567, prime_11, prime_1567, by decide, prime_23, prime_6269⟩
private theorem exists_264 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 264 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨5, 1579, prime_5, prime_1579, by decide, prime_11, prime_6317⟩
private theorem exists_265 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 265 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨11, 1579, prime_11, prime_1579, by decide, prime_23, prime_6317⟩
private theorem exists_266 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 266 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨29, 1567, prime_29, prime_1567, by decide, prime_59, prime_6269⟩
private theorem exists_267 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 267 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨5, 1597, prime_5, prime_1597, by decide, prime_11, prime_6389⟩
private theorem exists_268 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 268 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨11, 1597, prime_11, prime_1597, by decide, prime_23, prime_6389⟩
private theorem exists_269 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 269 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨191, 1423, prime_191, prime_1423, by decide, prime_383, prime_5693⟩
private theorem exists_270 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 270 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨23, 1597, prime_23, prime_1597, by decide, prime_47, prime_6389⟩
private theorem exists_271 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 271 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨29, 1597, prime_29, prime_1597, by decide, prime_59, prime_6389⟩
private theorem exists_272 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 272 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨53, 1579, prime_53, prime_1579, by decide, prime_107, prime_6317⟩
private theorem exists_273 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 273 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨41, 1597, prime_41, prime_1597, by decide, prime_83, prime_6389⟩
private theorem exists_274 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 274 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨191, 1453, prime_191, prime_1453, by decide, prime_383, prime_5813⟩
private theorem exists_275 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 275 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨53, 1597, prime_53, prime_1597, by decide, prime_107, prime_6389⟩
private theorem exists_276 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 276 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨89, 1567, prime_89, prime_1567, by decide, prime_179, prime_6269⟩
private theorem exists_277 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 277 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨83, 1579, prime_83, prime_1579, by decide, prime_167, prime_6317⟩
private theorem exists_278 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 278 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨5, 1663, prime_5, prime_1663, by decide, prime_11, prime_6653⟩
private theorem exists_279 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 279 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨11, 1663, prime_11, prime_1663, by decide, prime_23, prime_6653⟩
private theorem exists_280 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 280 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨83, 1597, prime_83, prime_1597, by decide, prime_167, prime_6389⟩
private theorem exists_281 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 281 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨23, 1663, prime_23, prime_1663, by decide, prime_47, prime_6653⟩
private theorem exists_282 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 282 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨29, 1663, prime_29, prime_1663, by decide, prime_59, prime_6653⟩
private theorem exists_283 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 283 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨131, 1567, prime_131, prime_1567, by decide, prime_263, prime_6269⟩
private theorem exists_284 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 284 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨41, 1663, prime_41, prime_1663, by decide, prime_83, prime_6653⟩
private theorem exists_285 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 285 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨113, 1597, prime_113, prime_1597, by decide, prime_227, prime_6389⟩
private theorem exists_286 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 286 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨53, 1663, prime_53, prime_1663, by decide, prime_107, prime_6653⟩
private theorem exists_287 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 287 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨173, 1549, prime_173, prime_1549, by decide, prime_347, prime_6197⟩
private theorem exists_288 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 288 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨131, 1597, prime_131, prime_1597, by decide, prime_263, prime_6389⟩
private theorem exists_289 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 289 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨191, 1543, prime_191, prime_1543, by decide, prime_383, prime_6173⟩
private theorem exists_290 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 290 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨173, 1567, prime_173, prime_1567, by decide, prime_347, prime_6269⟩
private theorem exists_291 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 291 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨83, 1663, prime_83, prime_1663, by decide, prime_167, prime_6653⟩
private theorem exists_292 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 292 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨89, 1663, prime_89, prime_1663, by decide, prime_179, prime_6653⟩
private theorem exists_293 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 293 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨5, 1753, prime_5, prime_1753, by decide, prime_11, prime_7013⟩
private theorem exists_294 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 294 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨11, 1753, prime_11, prime_1753, by decide, prime_23, prime_7013⟩
private theorem exists_295 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 295 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨173, 1597, prime_173, prime_1597, by decide, prime_347, prime_6389⟩
private theorem exists_296 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 296 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨23, 1753, prime_23, prime_1753, by decide, prime_47, prime_7013⟩
private theorem exists_297 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 297 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨5, 1777, prime_5, prime_1777, by decide, prime_11, prime_7109⟩
private theorem exists_298 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 298 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨11, 1777, prime_11, prime_1777, by decide, prime_23, prime_7109⟩
private theorem exists_299 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 299 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨41, 1753, prime_41, prime_1753, by decide, prime_83, prime_7013⟩
private theorem exists_300 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 300 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨23, 1777, prime_23, prime_1777, by decide, prime_47, prime_7109⟩
private theorem exists_301 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 301 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨29, 1777, prime_29, prime_1777, by decide, prime_59, prime_7109⟩
private theorem exists_302 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 302 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨233, 1579, prime_233, prime_1579, by decide, prime_467, prime_6317⟩
private theorem exists_303 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 303 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨41, 1777, prime_41, prime_1777, by decide, prime_83, prime_7109⟩
private theorem exists_304 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 304 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨281, 1543, prime_281, prime_1543, by decide, prime_563, prime_6173⟩
private theorem exists_305 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 305 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨53, 1777, prime_53, prime_1777, by decide, prime_107, prime_7109⟩
private theorem exists_306 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 306 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨83, 1753, prime_83, prime_1753, by decide, prime_167, prime_7013⟩
private theorem exists_307 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 307 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨89, 1753, prime_89, prime_1753, by decide, prime_179, prime_7013⟩
private theorem exists_308 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 308 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨251, 1597, prime_251, prime_1597, by decide, prime_503, prime_6389⟩
private theorem exists_309 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 309 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨191, 1663, prime_191, prime_1663, by decide, prime_383, prime_6653⟩
private theorem exists_310 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 310 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨83, 1777, prime_83, prime_1777, by decide, prime_167, prime_7109⟩
private theorem exists_311 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 311 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨89, 1777, prime_89, prime_1777, by decide, prime_179, prime_7109⟩
private theorem exists_312 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 312 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨293, 1579, prime_293, prime_1579, by decide, prime_587, prime_6317⟩
private theorem exists_313 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 313 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨281, 1597, prime_281, prime_1597, by decide, prime_563, prime_6389⟩
private theorem exists_314 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 314 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨5, 1879, prime_5, prime_1879, by decide, prime_11, prime_7517⟩
private theorem exists_315 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 315 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨11, 1879, prime_11, prime_1879, by decide, prime_23, prime_7517⟩
private theorem exists_316 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 316 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨233, 1663, prime_233, prime_1663, by decide, prime_467, prime_6653⟩
private theorem exists_317 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 317 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨23, 1879, prime_23, prime_1879, by decide, prime_47, prime_7517⟩
private theorem exists_318 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 318 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨29, 1879, prime_29, prime_1879, by decide, prime_59, prime_7517⟩
private theorem exists_319 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 319 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨251, 1663, prime_251, prime_1663, by decide, prime_503, prime_6653⟩
private theorem exists_320 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 320 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨41, 1879, prime_41, prime_1879, by decide, prime_83, prime_7517⟩
private theorem exists_321 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 321 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨173, 1753, prime_173, prime_1753, by decide, prime_347, prime_7013⟩
private theorem exists_322 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 322 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨53, 1879, prime_53, prime_1879, by decide, prime_107, prime_7517⟩
private theorem exists_323 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 323 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨359, 1579, prime_359, prime_1579, by decide, prime_719, prime_6317⟩
private theorem exists_324 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 324 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨191, 1753, prime_191, prime_1753, by decide, prime_383, prime_7013⟩
private theorem exists_325 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 325 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨173, 1777, prime_173, prime_1777, by decide, prime_347, prime_7109⟩
private theorem exists_326 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 326 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨179, 1777, prime_179, prime_1777, by decide, prime_359, prime_7109⟩
private theorem exists_327 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 327 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨83, 1879, prime_83, prime_1879, by decide, prime_167, prime_7517⟩
private theorem exists_328 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 328 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨89, 1879, prime_89, prime_1879, by decide, prime_179, prime_7517⟩
private theorem exists_329 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 329 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨431, 1543, prime_431, prime_1543, by decide, prime_863, prime_6173⟩
private theorem exists_330 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 330 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨431, 1549, prime_431, prime_1549, by decide, prime_863, prime_6197⟩
private theorem exists_331 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 331 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨233, 1753, prime_233, prime_1753, by decide, prime_467, prime_7013⟩
private theorem exists_332 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 332 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨5, 1987, prime_5, prime_1987, by decide, prime_11, prime_7949⟩
private theorem exists_333 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 333 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨11, 1987, prime_11, prime_1987, by decide, prime_23, prime_7949⟩
private theorem exists_334 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 334 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨251, 1753, prime_251, prime_1753, by decide, prime_503, prime_7013⟩
private theorem exists_335 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 335 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨23, 1987, prime_23, prime_1987, by decide, prime_47, prime_7949⟩
private theorem exists_336 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 336 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨29, 1987, prime_29, prime_1987, by decide, prime_59, prime_7949⟩
private theorem exists_337 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 337 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨5, 2017, prime_5, prime_2017, by decide, prime_11, prime_8069⟩
private theorem exists_338 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 338 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨11, 2017, prime_11, prime_2017, by decide, prime_23, prime_8069⟩
private theorem exists_339 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 339 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨5, 2029, prime_5, prime_2029, by decide, prime_11, prime_8117⟩
private theorem exists_340 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 340 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨11, 2029, prime_11, prime_2029, by decide, prime_23, prime_8117⟩
private theorem exists_341 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 341 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨29, 2017, prime_29, prime_2017, by decide, prime_59, prime_8069⟩
private theorem exists_342 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 342 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨23, 2029, prime_23, prime_2029, by decide, prime_47, prime_8117⟩
private theorem exists_343 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 343 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨29, 2029, prime_29, prime_2029, by decide, prime_59, prime_8117⟩
private theorem exists_344 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 344 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨641, 1423, prime_641, prime_1423, by decide, prime_1283, prime_5693⟩
private theorem exists_345 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 345 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨41, 2029, prime_41, prime_2029, by decide, prime_83, prime_8117⟩
private theorem exists_346 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 346 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨89, 1987, prime_89, prime_1987, by decide, prime_179, prime_7949⟩
private theorem exists_347 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 347 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨53, 2029, prime_53, prime_2029, by decide, prime_107, prime_8117⟩
private theorem exists_348 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 348 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨491, 1597, prime_491, prime_1597, by decide, prime_983, prime_6389⟩
private theorem exists_349 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 349 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨431, 1663, prime_431, prime_1663, by decide, prime_863, prime_6653⟩
private theorem exists_350 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * 350 = p + q ∧
      Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  refine ⟨83, 2017, prime_83, prime_2017, by decide, prime_167, prime_8069⟩

private theorem exists_block_201_220 (n : ℕ) (hlo : 201 ≤ n) (hhi : n ≤ 220) (hn0 : 0 < n) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * n = p + q ∧ Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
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
private theorem exists_block_221_240 (n : ℕ) (hlo : 221 ≤ n) (hhi : n ≤ 240) (hn0 : 0 < n) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * n = p + q ∧ Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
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
private theorem exists_block_241_260 (n : ℕ) (hlo : 241 ≤ n) (hhi : n ≤ 260) (hn0 : 0 < n) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * n = p + q ∧ Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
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
private theorem exists_block_261_280 (n : ℕ) (hlo : 261 ≤ n) (hhi : n ≤ 280) (hn0 : 0 < n) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * n = p + q ∧ Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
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
private theorem exists_block_281_300 (n : ℕ) (hlo : 281 ≤ n) (hhi : n ≤ 300) (hn0 : 0 < n) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * n = p + q ∧ Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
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
private theorem exists_block_301_320 (n : ℕ) (hlo : 301 ≤ n) (hhi : n ≤ 320) (hn0 : 0 < n) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * n = p + q ∧ Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  interval_cases n
  · exact exists_301
  · exact exists_302
  · exact exists_303
  · exact exists_304
  · exact exists_305
  · exact exists_306
  · exact exists_307
  · exact exists_308
  · exact exists_309
  · exact exists_310
  · exact exists_311
  · exact exists_312
  · exact exists_313
  · exact exists_314
  · exact exists_315
  · exact exists_316
  · exact exists_317
  · exact exists_318
  · exact exists_319
  · exact exists_320
private theorem exists_block_321_340 (n : ℕ) (hlo : 321 ≤ n) (hhi : n ≤ 340) (hn0 : 0 < n) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * n = p + q ∧ Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  interval_cases n
  · exact exists_321
  · exact exists_322
  · exact exists_323
  · exact exists_324
  · exact exists_325
  · exact exists_326
  · exact exists_327
  · exact exists_328
  · exact exists_329
  · exact exists_330
  · exact exists_331
  · exact exists_332
  · exact exists_333
  · exact exists_334
  · exact exists_335
  · exact exists_336
  · exact exists_337
  · exact exists_338
  · exact exists_339
  · exact exists_340
private theorem exists_block_341_350 (n : ℕ) (hlo : 341 ≤ n) (hhi : n ≤ 350) (hn0 : 0 < n) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * n = p + q ∧ Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  interval_cases n
  · exact exists_341
  · exact exists_342
  · exact exists_343
  · exact exists_344
  · exact exists_345
  · exact exists_346
  · exact exists_347
  · exact exists_348
  · exact exists_349
  · exact exists_350

private theorem exists_of_range (n : ℕ) (hn : 200 < n) (hN : n ≤ 350) (hn0 : 0 < n) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * n = p + q ∧ Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
  have hlo : 201 ≤ n := Nat.succ_le_of_lt hn
  have hhi : n ≤ 350 := hN
  rcases Nat.lt_or_ge n 221 with hcut221 | hcut221
  · exact exists_block_201_220 n hlo (Nat.lt_succ_iff.mp hcut221) hn0
  rcases Nat.lt_or_ge n 241 with hcut241 | hcut241
  · exact exists_block_221_240 n hcut221 (Nat.lt_succ_iff.mp hcut241) hn0
  rcases Nat.lt_or_ge n 261 with hcut261 | hcut261
  · exact exists_block_241_260 n hcut241 (Nat.lt_succ_iff.mp hcut261) hn0
  rcases Nat.lt_or_ge n 281 with hcut281 | hcut281
  · exact exists_block_261_280 n hcut261 (Nat.lt_succ_iff.mp hcut281) hn0
  rcases Nat.lt_or_ge n 301 with hcut301 | hcut301
  · exact exists_block_281_300 n hcut281 (Nat.lt_succ_iff.mp hcut301) hn0
  rcases Nat.lt_or_ge n 321 with hcut321 | hcut321
  · exact exists_block_301_320 n hcut301 (Nat.lt_succ_iff.mp hcut321) hn0
  rcases Nat.lt_or_ge n 341 with hcut341 | hcut341
  · exact exists_block_321_340 n hcut321 (Nat.lt_succ_iff.mp hcut341) hn0
  exact exists_block_341_350 n hcut341 hhi hn0

def H1 : Prop :=
  ∀ n : ℕ, 200 < n → n ≤ 350 → 0 < n →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * n = p + q ∧ Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1)

def H2 : Prop :=
  ∀ n : ℕ, 350 < n → 0 < n →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * n = p + q ∧ Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1)

theorem H1_holds : H1 := by
  intro n hn hN hn0
  exact exists_of_range n hn hN hn0

theorem main : H1 → H2 → OMA.R_oeis_a397526_R1.H2 := by
  intro h1 h2 n hn hn0
  rcases Nat.lt_or_ge 350 n with h | h
  · exact h2 n h hn0
  · exact h1 n hn h hn0

end OMA.R_oeis_a397526_R1_H2_R1

