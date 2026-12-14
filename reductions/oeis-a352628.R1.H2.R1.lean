import OMAReductions.R_oeis_a352628_R1
import Mathlib

/-
  Every n with 200 < n ≤ 350 is a^2+2b^2+c^4+2d^4+3c^2d^2. The leftover is the
  same claim for every n > 350.
-/

namespace OMA.R_oeis_a352628_R1_H2_R1

private theorem exists_201 :
    ∃ a b c d : ℕ, 201 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨1, 10, 0, 0, by decide⟩
private theorem exists_202 :
    ∃ a b c d : ℕ, 202 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨0, 10, 0, 1, by decide⟩
private theorem exists_203 :
    ∃ a b c d : ℕ, 203 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨1, 10, 0, 1, by decide⟩
private theorem exists_204 :
    ∃ a b c d : ℕ, 204 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨2, 10, 0, 0, by decide⟩
private theorem exists_205 :
    ∃ a b c d : ℕ, 205 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨5, 3, 0, 3, by decide⟩
private theorem exists_206 :
    ∃ a b c d : ℕ, 206 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨2, 10, 0, 1, by decide⟩
private theorem exists_207 :
    ∃ a b c d : ℕ, 207 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨1, 10, 1, 1, by decide⟩
private theorem exists_208 :
    ∃ a b c d : ℕ, 208 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨12, 4, 0, 2, by decide⟩
private theorem exists_209 :
    ∃ a b c d : ℕ, 209 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨3, 10, 0, 0, by decide⟩
private theorem exists_210 :
    ∃ a b c d : ℕ, 210 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨4, 9, 0, 2, by decide⟩
private theorem exists_211 :
    ∃ a b c d : ℕ, 211 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨7, 9, 0, 0, by decide⟩
private theorem exists_212 :
    ∃ a b c d : ℕ, 212 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨0, 5, 0, 3, by decide⟩
private theorem exists_213 :
    ∃ a b c d : ℕ, 213 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨7, 9, 0, 1, by decide⟩
private theorem exists_214 :
    ∃ a b c d : ℕ, 214 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨14, 3, 0, 0, by decide⟩
private theorem exists_215 :
    ∃ a b c d : ℕ, 215 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨14, 3, 1, 0, by decide⟩
private theorem exists_216 :
    ∃ a b c d : ℕ, 216 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨4, 10, 0, 0, by decide⟩
private theorem exists_217 :
    ∃ a b c d : ℕ, 217 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨4, 10, 1, 0, by decide⟩
private theorem exists_218 :
    ∃ a b c d : ℕ, 218 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨4, 10, 0, 1, by decide⟩
private theorem exists_219 :
    ∃ a b c d : ℕ, 219 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨11, 7, 0, 0, by decide⟩
private theorem exists_220 :
    ∃ a b c d : ℕ, 220 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨11, 7, 1, 0, by decide⟩
private theorem exists_221 :
    ∃ a b c d : ℕ, 221 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨11, 7, 0, 1, by decide⟩
private theorem exists_222 :
    ∃ a b c d : ℕ, 222 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨4, 10, 1, 1, by decide⟩
private theorem exists_223 :
    ∃ a b c d : ℕ, 223 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨4, 9, 1, 2, by decide⟩
private theorem exists_224 :
    ∃ a b c d : ℕ, 224 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨8, 8, 0, 2, by decide⟩
private theorem exists_225 :
    ∃ a b c d : ℕ, 225 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨5, 10, 0, 0, by decide⟩
private theorem exists_226 :
    ∃ a b c d : ℕ, 226 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨8, 9, 0, 0, by decide⟩
private theorem exists_227 :
    ∃ a b c d : ℕ, 227 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨15, 1, 0, 0, by decide⟩
private theorem exists_228 :
    ∃ a b c d : ℕ, 228 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨10, 8, 0, 0, by decide⟩
private theorem exists_229 :
    ∃ a b c d : ℕ, 229 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨15, 1, 0, 1, by decide⟩
private theorem exists_230 :
    ∃ a b c d : ℕ, 230 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨10, 8, 0, 1, by decide⟩
private theorem exists_231 :
    ∃ a b c d : ℕ, 231 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨5, 10, 1, 1, by decide⟩
private theorem exists_232 :
    ∃ a b c d : ℕ, 232 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨0, 10, 0, 2, by decide⟩
private theorem exists_233 :
    ∃ a b c d : ℕ, 233 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨15, 2, 0, 0, by decide⟩
private theorem exists_234 :
    ∃ a b c d : ℕ, 234 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨0, 6, 0, 3, by decide⟩
private theorem exists_235 :
    ∃ a b c d : ℕ, 235 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨15, 2, 0, 1, by decide⟩
private theorem exists_236 :
    ∃ a b c d : ℕ, 236 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨6, 10, 0, 0, by decide⟩
private theorem exists_237 :
    ∃ a b c d : ℕ, 237 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨5, 5, 0, 3, by decide⟩
private theorem exists_238 :
    ∃ a b c d : ℕ, 238 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨6, 10, 0, 1, by decide⟩
private theorem exists_239 :
    ∃ a b c d : ℕ, 239 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨15, 2, 1, 1, by decide⟩
private theorem exists_240 :
    ∃ a b c d : ℕ, 240 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨0, 5, 1, 3, by decide⟩
private theorem exists_241 :
    ∃ a b c d : ℕ, 241 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨13, 6, 0, 0, by decide⟩
private theorem exists_242 :
    ∃ a b c d : ℕ, 242 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨0, 11, 0, 0, by decide⟩
private theorem exists_243 :
    ∃ a b c d : ℕ, 243 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨1, 11, 0, 0, by decide⟩
private theorem exists_244 :
    ∃ a b c d : ℕ, 244 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨0, 11, 0, 1, by decide⟩
private theorem exists_245 :
    ∃ a b c d : ℕ, 245 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨1, 11, 0, 1, by decide⟩
private theorem exists_246 :
    ∃ a b c d : ℕ, 246 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨2, 11, 0, 0, by decide⟩
private theorem exists_247 :
    ∃ a b c d : ℕ, 247 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨2, 11, 1, 0, by decide⟩
private theorem exists_248 :
    ∃ a b c d : ℕ, 248 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨2, 11, 0, 1, by decide⟩
private theorem exists_249 :
    ∃ a b c d : ℕ, 249 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨7, 10, 0, 0, by decide⟩
private theorem exists_250 :
    ∃ a b c d : ℕ, 250 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨4, 6, 0, 3, by decide⟩
private theorem exists_251 :
    ∃ a b c d : ℕ, 251 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨3, 11, 0, 0, by decide⟩
private theorem exists_252 :
    ∃ a b c d : ℕ, 252 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨3, 11, 1, 0, by decide⟩
private theorem exists_253 :
    ∃ a b c d : ℕ, 253 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨3, 11, 0, 1, by decide⟩
private theorem exists_254 :
    ∃ a b c d : ℕ, 254 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨3, 10, 1, 2, by decide⟩
private theorem exists_255 :
    ∃ a b c d : ℕ, 255 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨7, 10, 1, 1, by decide⟩
private theorem exists_256 :
    ∃ a b c d : ℕ, 256 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨16, 0, 0, 0, by decide⟩
private theorem exists_257 :
    ∃ a b c d : ℕ, 257 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨15, 4, 0, 0, by decide⟩
private theorem exists_258 :
    ∃ a b c d : ℕ, 258 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨4, 11, 0, 0, by decide⟩
private theorem exists_259 :
    ∃ a b c d : ℕ, 259 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨15, 4, 0, 1, by decide⟩
private theorem exists_260 :
    ∃ a b c d : ℕ, 260 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨4, 11, 0, 1, by decide⟩
private theorem exists_261 :
    ∃ a b c d : ℕ, 261 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨1, 7, 0, 3, by decide⟩
private theorem exists_262 :
    ∃ a b c d : ℕ, 262 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨10, 9, 0, 0, by decide⟩
private theorem exists_263 :
    ∃ a b c d : ℕ, 263 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨10, 9, 1, 0, by decide⟩
private theorem exists_264 :
    ∃ a b c d : ℕ, 264 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨8, 10, 0, 0, by decide⟩
private theorem exists_265 :
    ∃ a b c d : ℕ, 265 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨15, 2, 0, 2, by decide⟩
private theorem exists_266 :
    ∃ a b c d : ℕ, 266 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨8, 10, 0, 1, by decide⟩
private theorem exists_267 :
    ∃ a b c d : ℕ, 267 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨5, 11, 0, 0, by decide⟩
private theorem exists_268 :
    ∃ a b c d : ℕ, 268 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨14, 6, 0, 0, by decide⟩
private theorem exists_269 :
    ∃ a b c d : ℕ, 269 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨5, 11, 0, 1, by decide⟩
private theorem exists_270 :
    ∃ a b c d : ℕ, 270 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨14, 6, 0, 1, by decide⟩
private theorem exists_271 :
    ∃ a b c d : ℕ, 271 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨8, 9, 1, 2, by decide⟩
private theorem exists_272 :
    ∃ a b c d : ℕ, 272 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨12, 8, 0, 0, by decide⟩
private theorem exists_273 :
    ∃ a b c d : ℕ, 273 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨13, 6, 0, 2, by decide⟩
private theorem exists_274 :
    ∃ a b c d : ℕ, 274 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨16, 3, 0, 0, by decide⟩
private theorem exists_275 :
    ∃ a b c d : ℕ, 275 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨15, 5, 0, 0, by decide⟩
private theorem exists_276 :
    ∃ a b c d : ℕ, 276 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨16, 3, 0, 1, by decide⟩
private theorem exists_277 :
    ∃ a b c d : ℕ, 277 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨15, 5, 0, 1, by decide⟩
private theorem exists_278 :
    ∃ a b c d : ℕ, 278 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨6, 11, 0, 0, by decide⟩
private theorem exists_279 :
    ∃ a b c d : ℕ, 279 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨6, 11, 1, 0, by decide⟩
private theorem exists_280 :
    ∃ a b c d : ℕ, 280 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨6, 11, 0, 1, by decide⟩
private theorem exists_281 :
    ∃ a b c d : ℕ, 281 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨9, 10, 0, 0, by decide⟩
private theorem exists_282 :
    ∃ a b c d : ℕ, 282 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨9, 10, 1, 0, by decide⟩
private theorem exists_283 :
    ∃ a b c d : ℕ, 283 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨11, 9, 0, 0, by decide⟩
private theorem exists_284 :
    ∃ a b c d : ℕ, 284 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨11, 9, 1, 0, by decide⟩
private theorem exists_285 :
    ∃ a b c d : ℕ, 285 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨11, 9, 0, 1, by decide⟩
private theorem exists_286 :
    ∃ a b c d : ℕ, 286 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨13, 6, 1, 2, by decide⟩
private theorem exists_287 :
    ∃ a b c d : ℕ, 287 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨9, 10, 1, 1, by decide⟩
private theorem exists_288 :
    ∃ a b c d : ℕ, 288 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨0, 12, 0, 0, by decide⟩
private theorem exists_289 :
    ∃ a b c d : ℕ, 289 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨1, 12, 0, 0, by decide⟩
private theorem exists_290 :
    ∃ a b c d : ℕ, 290 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨0, 12, 0, 1, by decide⟩
private theorem exists_291 :
    ∃ a b c d : ℕ, 291 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨7, 11, 0, 0, by decide⟩
private theorem exists_292 :
    ∃ a b c d : ℕ, 292 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨2, 12, 0, 0, by decide⟩
private theorem exists_293 :
    ∃ a b c d : ℕ, 293 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨7, 11, 0, 1, by decide⟩
private theorem exists_294 :
    ∃ a b c d : ℕ, 294 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨14, 7, 0, 0, by decide⟩
private theorem exists_295 :
    ∃ a b c d : ℕ, 295 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨14, 7, 1, 0, by decide⟩
private theorem exists_296 :
    ∃ a b c d : ℕ, 296 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨14, 7, 0, 1, by decide⟩
private theorem exists_297 :
    ∃ a b c d : ℕ, 297 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨3, 12, 0, 0, by decide⟩
private theorem exists_298 :
    ∃ a b c d : ℕ, 298 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨8, 6, 0, 3, by decide⟩
private theorem exists_299 :
    ∃ a b c d : ℕ, 299 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨3, 12, 0, 1, by decide⟩
private theorem exists_300 :
    ∃ a b c d : ℕ, 300 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨10, 10, 0, 0, by decide⟩
private theorem exists_301 :
    ∃ a b c d : ℕ, 301 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨11, 3, 0, 3, by decide⟩
private theorem exists_302 :
    ∃ a b c d : ℕ, 302 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨10, 10, 0, 1, by decide⟩
private theorem exists_303 :
    ∃ a b c d : ℕ, 303 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨3, 12, 1, 1, by decide⟩
private theorem exists_304 :
    ∃ a b c d : ℕ, 304 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨4, 12, 0, 0, by decide⟩
private theorem exists_305 :
    ∃ a b c d : ℕ, 305 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨4, 12, 1, 0, by decide⟩
private theorem exists_306 :
    ∃ a b c d : ℕ, 306 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨8, 11, 0, 0, by decide⟩
private theorem exists_307 :
    ∃ a b c d : ℕ, 307 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨17, 3, 0, 0, by decide⟩
private theorem exists_308 :
    ∃ a b c d : ℕ, 308 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨8, 11, 0, 1, by decide⟩
private theorem exists_309 :
    ∃ a b c d : ℕ, 309 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨17, 3, 0, 1, by decide⟩
private theorem exists_310 :
    ∃ a b c d : ℕ, 310 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨6, 11, 0, 2, by decide⟩
private theorem exists_311 :
    ∃ a b c d : ℕ, 311 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨7, 6, 1, 3, by decide⟩
private theorem exists_312 :
    ∃ a b c d : ℕ, 312 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨10, 5, 0, 3, by decide⟩
private theorem exists_313 :
    ∃ a b c d : ℕ, 313 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨5, 12, 0, 0, by decide⟩
private theorem exists_314 :
    ∃ a b c d : ℕ, 314 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨12, 2, 0, 3, by decide⟩
private theorem exists_315 :
    ∃ a b c d : ℕ, 315 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨5, 12, 0, 1, by decide⟩
private theorem exists_316 :
    ∃ a b c d : ℕ, 316 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨10, 10, 2, 0, by decide⟩
private theorem exists_317 :
    ∃ a b c d : ℕ, 317 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨12, 8, 1, 2, by decide⟩
private theorem exists_318 :
    ∃ a b c d : ℕ, 318 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨0, 8, 1, 3, by decide⟩
private theorem exists_319 :
    ∃ a b c d : ℕ, 319 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨5, 12, 1, 1, by decide⟩
private theorem exists_320 :
    ∃ a b c d : ℕ, 320 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨0, 12, 0, 2, by decide⟩
private theorem exists_321 :
    ∃ a b c d : ℕ, 321 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨11, 10, 0, 0, by decide⟩
private theorem exists_322 :
    ∃ a b c d : ℕ, 322 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨11, 10, 1, 0, by decide⟩
private theorem exists_323 :
    ∃ a b c d : ℕ, 323 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨9, 11, 0, 0, by decide⟩
private theorem exists_324 :
    ∃ a b c d : ℕ, 324 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨6, 12, 0, 0, by decide⟩
private theorem exists_325 :
    ∃ a b c d : ℕ, 325 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨9, 11, 0, 1, by decide⟩
private theorem exists_326 :
    ∃ a b c d : ℕ, 326 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨18, 1, 0, 0, by decide⟩
private theorem exists_327 :
    ∃ a b c d : ℕ, 327 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨18, 1, 1, 0, by decide⟩
private theorem exists_328 :
    ∃ a b c d : ℕ, 328 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨16, 6, 0, 0, by decide⟩
private theorem exists_329 :
    ∃ a b c d : ℕ, 329 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨3, 12, 0, 2, by decide⟩
private theorem exists_330 :
    ∃ a b c d : ℕ, 330 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨16, 6, 0, 1, by decide⟩
private theorem exists_331 :
    ∃ a b c d : ℕ, 331 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨13, 9, 0, 0, by decide⟩
private theorem exists_332 :
    ∃ a b c d : ℕ, 332 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨18, 2, 0, 0, by decide⟩
private theorem exists_333 :
    ∃ a b c d : ℕ, 333 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨13, 9, 0, 1, by decide⟩
private theorem exists_334 :
    ∃ a b c d : ℕ, 334 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨18, 2, 0, 1, by decide⟩
private theorem exists_335 :
    ∃ a b c d : ℕ, 335 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨7, 0, 2, 3, by decide⟩
private theorem exists_336 :
    ∃ a b c d : ℕ, 336 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨4, 12, 0, 2, by decide⟩
private theorem exists_337 :
    ∃ a b c d : ℕ, 337 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨7, 12, 0, 0, by decide⟩
private theorem exists_338 :
    ∃ a b c d : ℕ, 338 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨0, 13, 0, 0, by decide⟩
private theorem exists_339 :
    ∃ a b c d : ℕ, 339 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨1, 13, 0, 0, by decide⟩
private theorem exists_340 :
    ∃ a b c d : ℕ, 340 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨0, 13, 0, 1, by decide⟩
private theorem exists_341 :
    ∃ a b c d : ℕ, 341 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨1, 13, 0, 1, by decide⟩
private theorem exists_342 :
    ∃ a b c d : ℕ, 342 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨2, 13, 0, 0, by decide⟩
private theorem exists_343 :
    ∃ a b c d : ℕ, 343 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨2, 13, 1, 0, by decide⟩
private theorem exists_344 :
    ∃ a b c d : ℕ, 344 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨12, 10, 0, 0, by decide⟩
private theorem exists_345 :
    ∃ a b c d : ℕ, 345 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨5, 12, 0, 2, by decide⟩
private theorem exists_346 :
    ∃ a b c d : ℕ, 346 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨12, 10, 0, 1, by decide⟩
private theorem exists_347 :
    ∃ a b c d : ℕ, 347 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨3, 13, 0, 0, by decide⟩
private theorem exists_348 :
    ∃ a b c d : ℕ, 348 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨3, 13, 1, 0, by decide⟩
private theorem exists_349 :
    ∃ a b c d : ℕ, 349 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨3, 13, 0, 1, by decide⟩
private theorem exists_350 :
    ∃ a b c d : ℕ, 350 = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  refine ⟨12, 10, 1, 1, by decide⟩

private theorem exists_block_201_220 (n : ℕ) (hlo : 201 ≤ n) (hhi : n ≤ 220) :
    ∃ a b c d : ℕ, n = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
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
    ∃ a b c d : ℕ, n = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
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
    ∃ a b c d : ℕ, n = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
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
    ∃ a b c d : ℕ, n = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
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
    ∃ a b c d : ℕ, n = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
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
private theorem exists_block_301_320 (n : ℕ) (hlo : 301 ≤ n) (hhi : n ≤ 320) :
    ∃ a b c d : ℕ, n = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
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
private theorem exists_block_321_340 (n : ℕ) (hlo : 321 ≤ n) (hhi : n ≤ 340) :
    ∃ a b c d : ℕ, n = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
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
private theorem exists_block_341_350 (n : ℕ) (hlo : 341 ≤ n) (hhi : n ≤ 350) :
    ∃ a b c d : ℕ, n = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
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

private theorem exists_of_range (n : ℕ) (hn : 200 < n) (hN : n ≤ 350) :
    ∃ a b c d : ℕ, n = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  have hlo : 201 ≤ n := Nat.succ_le_of_lt hn
  have hhi : n ≤ 350 := hN
  rcases Nat.lt_or_ge n 221 with hcut221 | hcut221
  · exact exists_block_201_220 n hlo (Nat.lt_succ_iff.mp hcut221)
  rcases Nat.lt_or_ge n 241 with hcut241 | hcut241
  · exact exists_block_221_240 n hcut221 (Nat.lt_succ_iff.mp hcut241)
  rcases Nat.lt_or_ge n 261 with hcut261 | hcut261
  · exact exists_block_241_260 n hcut241 (Nat.lt_succ_iff.mp hcut261)
  rcases Nat.lt_or_ge n 281 with hcut281 | hcut281
  · exact exists_block_261_280 n hcut261 (Nat.lt_succ_iff.mp hcut281)
  rcases Nat.lt_or_ge n 301 with hcut301 | hcut301
  · exact exists_block_281_300 n hcut281 (Nat.lt_succ_iff.mp hcut301)
  rcases Nat.lt_or_ge n 321 with hcut321 | hcut321
  · exact exists_block_301_320 n hcut301 (Nat.lt_succ_iff.mp hcut321)
  rcases Nat.lt_or_ge n 341 with hcut341 | hcut341
  · exact exists_block_321_340 n hcut321 (Nat.lt_succ_iff.mp hcut341)
  exact exists_block_341_350 n hcut341 hhi

def H1 : Prop :=
  ∀ n : ℕ, 200 < n → n ≤ 350 →
    ∃ a b c d : ℕ, n = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2

def H2 : Prop :=
  ∀ n : ℕ, 350 < n →
    ∃ a b c d : ℕ, n = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a352628_R1.H2 := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 350 n with h | h
  · exact h2 n h
  · exact h1 n hn h

end OMA.R_oeis_a352628_R1_H2_R1

