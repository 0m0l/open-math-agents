import OMAReductions.R_oeis_a306227_R1
import Mathlib

/-
  Every n with 200 < n ≤ 350 is w+x^4 plus two triangular numbers with w ≤ 1,
  w ≤ x and y < z. The leftover is the same claim for every n > 350.
-/

namespace OMA.R_oeis_a306227_R1_H2_R1

private theorem exists_201 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 201 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 1, 4, 19, by decide, by decide, by decide, by decide⟩
private theorem exists_202 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 202 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 0, 11, 16, by decide, by decide, by decide, by decide⟩
private theorem exists_203 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 203 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 1, 11, 16, by decide, by decide, by decide, by decide⟩
private theorem exists_204 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 204 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 3, 9, 12, by decide, by decide, by decide, by decide⟩
private theorem exists_205 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 205 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 0, 5, 19, by decide, by decide, by decide, by decide⟩
private theorem exists_206 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 206 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 1, 5, 19, by decide, by decide, by decide, by decide⟩
private theorem exists_207 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 207 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 0, 8, 18, by decide, by decide, by decide, by decide⟩
private theorem exists_208 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 208 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 0, 10, 17, by decide, by decide, by decide, by decide⟩
private theorem exists_209 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 209 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 1, 10, 17, by decide, by decide, by decide, by decide⟩
private theorem exists_210 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 210 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 0, 0, 20, by decide, by decide, by decide, by decide⟩
private theorem exists_211 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 211 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 0, 13, 15, by decide, by decide, by decide, by decide⟩
private theorem exists_212 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 212 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 1, 13, 15, by decide, by decide, by decide, by decide⟩
private theorem exists_213 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 213 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 0, 2, 20, by decide, by decide, by decide, by decide⟩
private theorem exists_214 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 214 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 0, 12, 16, by decide, by decide, by decide, by decide⟩
private theorem exists_215 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 215 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 1, 12, 16, by decide, by decide, by decide, by decide⟩
private theorem exists_216 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 216 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 0, 9, 18, by decide, by decide, by decide, by decide⟩
private theorem exists_217 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 217 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 1, 9, 18, by decide, by decide, by decide, by decide⟩
private theorem exists_218 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 218 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 0, 7, 19, by decide, by decide, by decide, by decide⟩
private theorem exists_219 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 219 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 0, 11, 17, by decide, by decide, by decide, by decide⟩
private theorem exists_220 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 220 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 0, 4, 20, by decide, by decide, by decide, by decide⟩
private theorem exists_221 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 221 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 1, 4, 20, by decide, by decide, by decide, by decide⟩
private theorem exists_222 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 222 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 3, 8, 14, by decide, by decide, by decide, by decide⟩
private theorem exists_223 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 223 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 2, 8, 18, by decide, by decide, by decide, by decide⟩
private theorem exists_224 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 224 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 2, 10, 17, by decide, by decide, by decide, by decide⟩
private theorem exists_225 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 225 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 0, 14, 15, by decide, by decide, by decide, by decide⟩
private theorem exists_226 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 226 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 0, 10, 18, by decide, by decide, by decide, by decide⟩
private theorem exists_227 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 227 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 0, 13, 16, by decide, by decide, by decide, by decide⟩
private theorem exists_228 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 228 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 1, 13, 16, by decide, by decide, by decide, by decide⟩
private theorem exists_229 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 229 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 2, 2, 20, by decide, by decide, by decide, by decide⟩
private theorem exists_230 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 230 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 2, 12, 16, by decide, by decide, by decide, by decide⟩
private theorem exists_231 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 231 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 0, 12, 17, by decide, by decide, by decide, by decide⟩
private theorem exists_232 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 232 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 0, 1, 21, by decide, by decide, by decide, by decide⟩
private theorem exists_233 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 233 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 1, 1, 21, by decide, by decide, by decide, by decide⟩
private theorem exists_234 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 234 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 0, 2, 21, by decide, by decide, by decide, by decide⟩
private theorem exists_235 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 235 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 0, 9, 19, by decide, by decide, by decide, by decide⟩
private theorem exists_236 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 236 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 1, 9, 19, by decide, by decide, by decide, by decide⟩
private theorem exists_237 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 237 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 0, 11, 18, by decide, by decide, by decide, by decide⟩
private theorem exists_238 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 238 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 0, 7, 20, by decide, by decide, by decide, by decide⟩
private theorem exists_239 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 239 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 1, 7, 20, by decide, by decide, by decide, by decide⟩
private theorem exists_240 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 240 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 3, 3, 17, by decide, by decide, by decide, by decide⟩
private theorem exists_241 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 241 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 0, 14, 16, by decide, by decide, by decide, by decide⟩
private theorem exists_242 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 242 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 1, 14, 16, by decide, by decide, by decide, by decide⟩
private theorem exists_243 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 243 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 2, 13, 16, by decide, by decide, by decide, by decide⟩
private theorem exists_244 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 244 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 0, 13, 17, by decide, by decide, by decide, by decide⟩
private theorem exists_245 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 245 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 0, 10, 19, by decide, by decide, by decide, by decide⟩
private theorem exists_246 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 246 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 0, 8, 20, by decide, by decide, by decide, by decide⟩
private theorem exists_247 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 247 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 1, 8, 20, by decide, by decide, by decide, by decide⟩
private theorem exists_248 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 248 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 2, 1, 21, by decide, by decide, by decide, by decide⟩
private theorem exists_249 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 249 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 0, 12, 18, by decide, by decide, by decide, by decide⟩
private theorem exists_250 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 250 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 1, 12, 18, by decide, by decide, by decide, by decide⟩
private theorem exists_251 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 251 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 2, 9, 19, by decide, by decide, by decide, by decide⟩
private theorem exists_252 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 252 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 0, 6, 21, by decide, by decide, by decide, by decide⟩
private theorem exists_253 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 253 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 0, 0, 22, by decide, by decide, by decide, by decide⟩
private theorem exists_254 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 254 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 0, 1, 22, by decide, by decide, by decide, by decide⟩
private theorem exists_255 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 255 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 0, 9, 20, by decide, by decide, by decide, by decide⟩
private theorem exists_256 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 256 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 0, 15, 16, by decide, by decide, by decide, by decide⟩
private theorem exists_257 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 257 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 1, 15, 16, by decide, by decide, by decide, by decide⟩
private theorem exists_258 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 258 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 0, 14, 17, by decide, by decide, by decide, by decide⟩
private theorem exists_259 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 259 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 0, 7, 21, by decide, by decide, by decide, by decide⟩
private theorem exists_260 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 260 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 1, 7, 21, by decide, by decide, by decide, by decide⟩
private theorem exists_261 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 261 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 2, 10, 19, by decide, by decide, by decide, by decide⟩
private theorem exists_262 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 262 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 0, 13, 18, by decide, by decide, by decide, by decide⟩
private theorem exists_263 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 263 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 0, 4, 22, by decide, by decide, by decide, by decide⟩
private theorem exists_264 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 264 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 1, 4, 22, by decide, by decide, by decide, by decide⟩
private theorem exists_265 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 265 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 0, 10, 20, by decide, by decide, by decide, by decide⟩
private theorem exists_266 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 266 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 1, 10, 20, by decide, by decide, by decide, by decide⟩
private theorem exists_267 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 267 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 0, 8, 21, by decide, by decide, by decide, by decide⟩
private theorem exists_268 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 268 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 0, 12, 19, by decide, by decide, by decide, by decide⟩
private theorem exists_269 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 269 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 1, 12, 19, by decide, by decide, by decide, by decide⟩
private theorem exists_270 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 270 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 2, 1, 22, by decide, by decide, by decide, by decide⟩
private theorem exists_271 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 271 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 2, 9, 20, by decide, by decide, by decide, by decide⟩
private theorem exists_272 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 272 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 2, 15, 16, by decide, by decide, by decide, by decide⟩
private theorem exists_273 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 273 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 0, 15, 17, by decide, by decide, by decide, by decide⟩
private theorem exists_274 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 274 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 0, 6, 22, by decide, by decide, by decide, by decide⟩
private theorem exists_275 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 275 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 1, 6, 22, by decide, by decide, by decide, by decide⟩
private theorem exists_276 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 276 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 0, 14, 18, by decide, by decide, by decide, by decide⟩
private theorem exists_277 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 277 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 0, 1, 23, by decide, by decide, by decide, by decide⟩
private theorem exists_278 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 278 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 1, 1, 23, by decide, by decide, by decide, by decide⟩
private theorem exists_279 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 279 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 0, 2, 23, by decide, by decide, by decide, by decide⟩
private theorem exists_280 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 280 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 1, 2, 23, by decide, by decide, by decide, by decide⟩
private theorem exists_281 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 281 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 0, 13, 19, by decide, by decide, by decide, by decide⟩
private theorem exists_282 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 282 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 0, 3, 23, by decide, by decide, by decide, by decide⟩
private theorem exists_283 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 283 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 1, 3, 23, by decide, by decide, by decide, by decide⟩
private theorem exists_284 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 284 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 2, 12, 19, by decide, by decide, by decide, by decide⟩
private theorem exists_285 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 285 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 4, 1, 7, by decide, by decide, by decide, by decide⟩
private theorem exists_286 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 286 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 0, 10, 21, by decide, by decide, by decide, by decide⟩
private theorem exists_287 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 287 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 1, 10, 21, by decide, by decide, by decide, by decide⟩
private theorem exists_288 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 288 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 0, 12, 20, by decide, by decide, by decide, by decide⟩
private theorem exists_289 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 289 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 0, 16, 17, by decide, by decide, by decide, by decide⟩
private theorem exists_290 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 290 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 1, 16, 17, by decide, by decide, by decide, by decide⟩
private theorem exists_291 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 291 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 0, 15, 18, by decide, by decide, by decide, by decide⟩
private theorem exists_292 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 292 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 1, 15, 18, by decide, by decide, by decide, by decide⟩
private theorem exists_293 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 293 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 2, 1, 23, by decide, by decide, by decide, by decide⟩
private theorem exists_294 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 294 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 3, 2, 20, by decide, by decide, by decide, by decide⟩
private theorem exists_295 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 295 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 0, 14, 19, by decide, by decide, by decide, by decide⟩
private theorem exists_296 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 296 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 1, 14, 19, by decide, by decide, by decide, by decide⟩
private theorem exists_297 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 297 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 0, 11, 21, by decide, by decide, by decide, by decide⟩
private theorem exists_298 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 298 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 0, 9, 22, by decide, by decide, by decide, by decide⟩
private theorem exists_299 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 299 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 1, 9, 22, by decide, by decide, by decide, by decide⟩
private theorem exists_300 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 300 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 0, 0, 24, by decide, by decide, by decide, by decide⟩
private theorem exists_301 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 301 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 0, 13, 20, by decide, by decide, by decide, by decide⟩
private theorem exists_302 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 302 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 1, 13, 20, by decide, by decide, by decide, by decide⟩
private theorem exists_303 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 303 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 0, 2, 24, by decide, by decide, by decide, by decide⟩
private theorem exists_304 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 304 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 0, 7, 23, by decide, by decide, by decide, by decide⟩
private theorem exists_305 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 305 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 1, 7, 23, by decide, by decide, by decide, by decide⟩
private theorem exists_306 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 306 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 0, 3, 24, by decide, by decide, by decide, by decide⟩
private theorem exists_307 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 307 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 0, 16, 18, by decide, by decide, by decide, by decide⟩
private theorem exists_308 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 308 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 0, 10, 22, by decide, by decide, by decide, by decide⟩
private theorem exists_309 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 309 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 0, 12, 21, by decide, by decide, by decide, by decide⟩
private theorem exists_310 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 310 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 0, 15, 19, by decide, by decide, by decide, by decide⟩
private theorem exists_311 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 311 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 1, 15, 19, by decide, by decide, by decide, by decide⟩
private theorem exists_312 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 312 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 0, 8, 23, by decide, by decide, by decide, by decide⟩
private theorem exists_313 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 313 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 1, 8, 23, by decide, by decide, by decide, by decide⟩
private theorem exists_314 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 314 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 2, 9, 22, by decide, by decide, by decide, by decide⟩
private theorem exists_315 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 315 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 0, 14, 20, by decide, by decide, by decide, by decide⟩
private theorem exists_316 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 316 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 1, 14, 20, by decide, by decide, by decide, by decide⟩
private theorem exists_317 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 317 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 2, 13, 20, by decide, by decide, by decide, by decide⟩
private theorem exists_318 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 318 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 3, 11, 18, by decide, by decide, by decide, by decide⟩
private theorem exists_319 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 319 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 0, 11, 22, by decide, by decide, by decide, by decide⟩
private theorem exists_320 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 320 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 1, 11, 22, by decide, by decide, by decide, by decide⟩
private theorem exists_321 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 321 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 0, 9, 23, by decide, by decide, by decide, by decide⟩
private theorem exists_322 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 322 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 0, 13, 21, by decide, by decide, by decide, by decide⟩
private theorem exists_323 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 323 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 1, 13, 21, by decide, by decide, by decide, by decide⟩
private theorem exists_324 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 324 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 0, 17, 18, by decide, by decide, by decide, by decide⟩
private theorem exists_325 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 325 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 0, 0, 25, by decide, by decide, by decide, by decide⟩
private theorem exists_326 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 326 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 0, 16, 19, by decide, by decide, by decide, by decide⟩
private theorem exists_327 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 327 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 1, 16, 19, by decide, by decide, by decide, by decide⟩
private theorem exists_328 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 328 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 0, 7, 24, by decide, by decide, by decide, by decide⟩
private theorem exists_329 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 329 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 1, 7, 24, by decide, by decide, by decide, by decide⟩
private theorem exists_330 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 330 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 0, 15, 20, by decide, by decide, by decide, by decide⟩
private theorem exists_331 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 331 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 0, 12, 22, by decide, by decide, by decide, by decide⟩
private theorem exists_332 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 332 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 1, 12, 22, by decide, by decide, by decide, by decide⟩
private theorem exists_333 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 333 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 3, 6, 21, by decide, by decide, by decide, by decide⟩
private theorem exists_334 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 334 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 3, 0, 22, by decide, by decide, by decide, by decide⟩
private theorem exists_335 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 335 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 0, 4, 25, by decide, by decide, by decide, by decide⟩
private theorem exists_336 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 336 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 0, 14, 21, by decide, by decide, by decide, by decide⟩
private theorem exists_337 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 337 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 1, 14, 21, by decide, by decide, by decide, by decide⟩
private theorem exists_338 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 338 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 2, 13, 21, by decide, by decide, by decide, by decide⟩
private theorem exists_339 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 339 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 3, 14, 17, by decide, by decide, by decide, by decide⟩
private theorem exists_340 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 340 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 0, 5, 25, by decide, by decide, by decide, by decide⟩
private theorem exists_341 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 341 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 1, 5, 25, by decide, by decide, by decide, by decide⟩
private theorem exists_342 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 342 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 0, 11, 23, by decide, by decide, by decide, by decide⟩
private theorem exists_343 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 343 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 0, 17, 19, by decide, by decide, by decide, by decide⟩
private theorem exists_344 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 344 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 0, 13, 22, by decide, by decide, by decide, by decide⟩
private theorem exists_345 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 345 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 0, 9, 24, by decide, by decide, by decide, by decide⟩
private theorem exists_346 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 346 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 0, 16, 20, by decide, by decide, by decide, by decide⟩
private theorem exists_347 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 347 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 1, 16, 20, by decide, by decide, by decide, by decide⟩
private theorem exists_348 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 348 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 3, 8, 21, by decide, by decide, by decide, by decide⟩
private theorem exists_349 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 349 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 3, 12, 19, by decide, by decide, by decide, by decide⟩
private theorem exists_350 :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ 350 = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  refine ⟨0, 4, 7, 11, by decide, by decide, by decide, by decide⟩

private theorem exists_block_201_220 (n : ℕ) (hlo : 201 ≤ n) (hhi : n ≤ 220) (hpos : 0 < n) :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ n = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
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
private theorem exists_block_221_240 (n : ℕ) (hlo : 221 ≤ n) (hhi : n ≤ 240) (hpos : 0 < n) :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ n = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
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
private theorem exists_block_241_260 (n : ℕ) (hlo : 241 ≤ n) (hhi : n ≤ 260) (hpos : 0 < n) :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ n = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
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
private theorem exists_block_261_280 (n : ℕ) (hlo : 261 ≤ n) (hhi : n ≤ 280) (hpos : 0 < n) :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ n = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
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
private theorem exists_block_281_300 (n : ℕ) (hlo : 281 ≤ n) (hhi : n ≤ 300) (hpos : 0 < n) :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ n = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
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
private theorem exists_block_301_320 (n : ℕ) (hlo : 301 ≤ n) (hhi : n ≤ 320) (hpos : 0 < n) :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ n = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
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
private theorem exists_block_321_340 (n : ℕ) (hlo : 321 ≤ n) (hhi : n ≤ 340) (hpos : 0 < n) :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ n = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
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
private theorem exists_block_341_350 (n : ℕ) (hlo : 341 ≤ n) (hhi : n ≤ 350) (hpos : 0 < n) :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ n = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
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

private theorem exists_of_range (n : ℕ) (hn : 200 < n) (hN : n ≤ 350) (hpos : 0 < n) :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ n = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by
  have hlo : 201 ≤ n := Nat.succ_le_of_lt hn
  have hhi : n ≤ 350 := hN
  rcases Nat.lt_or_ge n 221 with hcut221 | hcut221
  · exact exists_block_201_220 n hlo (Nat.lt_succ_iff.mp hcut221) hpos
  rcases Nat.lt_or_ge n 241 with hcut241 | hcut241
  · exact exists_block_221_240 n hcut221 (Nat.lt_succ_iff.mp hcut241) hpos
  rcases Nat.lt_or_ge n 261 with hcut261 | hcut261
  · exact exists_block_241_260 n hcut241 (Nat.lt_succ_iff.mp hcut261) hpos
  rcases Nat.lt_or_ge n 281 with hcut281 | hcut281
  · exact exists_block_261_280 n hcut261 (Nat.lt_succ_iff.mp hcut281) hpos
  rcases Nat.lt_or_ge n 301 with hcut301 | hcut301
  · exact exists_block_281_300 n hcut281 (Nat.lt_succ_iff.mp hcut301) hpos
  rcases Nat.lt_or_ge n 321 with hcut321 | hcut321
  · exact exists_block_301_320 n hcut301 (Nat.lt_succ_iff.mp hcut321) hpos
  rcases Nat.lt_or_ge n 341 with hcut341 | hcut341
  · exact exists_block_321_340 n hcut321 (Nat.lt_succ_iff.mp hcut341) hpos
  exact exists_block_341_350 n hcut341 hhi hpos

def H1 : Prop :=
  ∀ n : ℕ, 200 < n → n ≤ 350 → 0 < n →
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ n = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2

def H2 : Prop :=
  ∀ n : ℕ, 350 < n → 0 < n →
    ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧ n = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2

theorem H1_holds : H1 := by
  intro n hn hN hpos
  exact exists_of_range n hn hN hpos

theorem main : H1 → H2 → OMA.R_oeis_a306227_R1.H2 := by
  intro h1 h2 n hn hpos
  rcases Nat.lt_or_ge 350 n with h | h
  · exact h2 n h hpos
  · exact h1 n hn h hpos

end OMA.R_oeis_a306227_R1_H2_R1

