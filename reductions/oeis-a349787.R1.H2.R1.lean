import OMAReductions.R_oeis_a349787_R1
import Mathlib

/-
  Every n with 250 < n ≤ 400 is an explicit sum x ^ 2 + y ^ k + 2 ^ a + 2 ^ b
  with y ≤ x, b ≤ a and k ∈ {2, 3}. The leftover is the same claim for every n > 400.
-/

namespace OMA.R_oeis_a349787_R1_H2_R1

private theorem exists_251 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 251 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨11, 0, 7, 1, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_252 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 252 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨10, 4, 7, 3, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_253 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 253 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨6, 5, 7, 6, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_254 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 254 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨10, 5, 7, 0, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_255 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 255 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨10, 5, 7, 1, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_256 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 256 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨0, 0, 7, 7, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_257 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 257 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨0, 0, 8, 0, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_258 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 258 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨0, 0, 8, 1, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_259 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 259 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨1, 0, 8, 1, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_260 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 260 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨0, 0, 8, 2, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_261 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 261 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨1, 0, 8, 2, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_262 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 262 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨1, 1, 8, 2, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_263 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 263 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨2, 1, 8, 1, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_264 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 264 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨0, 0, 8, 3, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_265 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 265 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨1, 0, 8, 3, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_266 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 266 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨1, 1, 8, 3, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_267 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 267 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨3, 0, 8, 1, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_268 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 268 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨2, 0, 8, 3, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_269 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 269 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨2, 1, 8, 3, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_270 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 270 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨3, 1, 8, 2, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_271 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 271 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨3, 2, 8, 1, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_272 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 272 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨0, 0, 8, 4, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_273 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 273 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨1, 0, 8, 4, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_274 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 274 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨1, 1, 8, 4, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_275 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 275 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨3, 3, 8, 0, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_276 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 276 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨2, 0, 8, 4, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_277 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 277 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨2, 1, 8, 4, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_278 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 278 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨3, 3, 8, 2, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_279 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 279 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨10, 7, 7, 1, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_280 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 280 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨2, 2, 8, 4, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_281 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 281 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨3, 0, 8, 4, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_282 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 282 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨3, 1, 8, 4, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_283 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 283 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨4, 3, 8, 1, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_284 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 284 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨4, 2, 8, 3, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_285 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 285 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨3, 2, 8, 4, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_286 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 286 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨5, 1, 8, 2, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_287 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 287 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨5, 2, 8, 1, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_288 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 288 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨0, 0, 8, 5, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_289 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 289 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨1, 0, 8, 5, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_290 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 290 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨1, 1, 8, 5, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_291 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 291 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨5, 3, 8, 0, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_292 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 292 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨2, 0, 8, 5, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_293 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 293 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨2, 1, 8, 5, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_294 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 294 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨5, 3, 8, 2, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_295 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 295 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨6, 1, 8, 1, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_296 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 296 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨2, 2, 8, 5, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_297 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 297 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨3, 0, 8, 5, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_298 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 298 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨3, 1, 8, 5, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_299 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 299 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨5, 4, 8, 1, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_300 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 300 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨6, 0, 8, 3, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_301 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 301 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨3, 2, 8, 5, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_302 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 302 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨6, 3, 8, 0, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_303 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 303 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨6, 3, 8, 1, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_304 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 304 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨4, 0, 8, 5, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_305 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 305 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨4, 1, 8, 5, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_306 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 306 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨3, 3, 8, 5, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_307 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 307 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨5, 5, 8, 0, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_308 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 308 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨4, 2, 8, 5, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_309 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 309 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨6, 1, 8, 4, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_310 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 310 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨5, 5, 8, 2, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_311 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 311 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨7, 2, 8, 1, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_312 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 312 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨6, 2, 8, 4, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_313 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 313 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨4, 3, 8, 5, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_314 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 314 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨5, 1, 8, 5, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_315 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 315 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨7, 3, 8, 0, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_316 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 316 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨6, 4, 8, 3, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_317 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 317 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨5, 2, 8, 5, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_318 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 318 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨6, 5, 8, 0, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_319 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 319 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨6, 5, 8, 1, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_320 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 320 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨0, 0, 8, 6, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_321 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 321 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨1, 0, 8, 6, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_322 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 322 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨1, 1, 8, 6, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_323 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 323 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨7, 4, 8, 1, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_324 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 324 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨2, 0, 8, 6, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_325 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 325 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨2, 1, 8, 6, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_326 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 326 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨8, 2, 8, 1, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_327 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 327 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨14, 1, 7, 1, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_328 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 328 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨2, 2, 8, 6, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_329 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 329 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨3, 0, 8, 6, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_330 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 330 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨3, 1, 8, 6, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_331 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 331 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨7, 5, 8, 0, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_332 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 332 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨6, 6, 8, 2, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_333 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 333 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨3, 2, 8, 6, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_334 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 334 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨7, 5, 8, 2, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_335 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 335 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨13, 6, 7, 1, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_336 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 336 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨4, 0, 8, 6, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_337 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 337 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨4, 1, 8, 6, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_338 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 338 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨3, 3, 8, 6, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_339 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 339 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨9, 0, 8, 1, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_340 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 340 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨4, 2, 8, 6, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_341 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 341 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨7, 2, 8, 5, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_342 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 342 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨7, 6, 8, 0, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_343 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 343 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨7, 6, 8, 1, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_344 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 344 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨6, 6, 8, 4, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_345 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 345 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨4, 3, 8, 6, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_346 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 346 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨5, 1, 8, 6, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_347 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 347 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨8, 5, 8, 1, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_348 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 348 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨9, 3, 8, 1, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_349 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 349 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨5, 2, 8, 6, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_350 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 350 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨9, 3, 8, 2, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_351 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 351 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨11, 10, 7, 1, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_352 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 352 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨4, 4, 8, 6, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_353 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 353 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨7, 4, 8, 5, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_354 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 354 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨5, 3, 8, 6, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_355 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 355 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨7, 7, 8, 0, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_356 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 356 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨6, 0, 8, 6, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_357 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 357 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨6, 1, 8, 6, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_358 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 358 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨7, 7, 8, 2, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_359 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 359 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨10, 1, 8, 1, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_360 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 360 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨6, 2, 8, 6, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_361 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 361 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨5, 4, 8, 6, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_362 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 362 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨7, 5, 8, 5, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_363 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 363 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨9, 5, 8, 0, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_364 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 364 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨8, 6, 8, 3, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_365 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 365 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨6, 3, 8, 6, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_366 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 366 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨9, 5, 8, 2, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_367 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 367 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨10, 3, 8, 1, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_368 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 368 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨8, 4, 8, 5, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_369 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 369 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨7, 0, 8, 6, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_370 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 370 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨5, 5, 8, 6, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_371 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 371 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨8, 7, 8, 1, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_372 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 372 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨6, 4, 8, 6, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_373 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 373 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨7, 2, 8, 6, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_374 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 374 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨9, 6, 8, 0, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_375 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 375 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨9, 6, 8, 1, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_376 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 376 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨10, 2, 8, 4, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_377 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 377 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨8, 5, 8, 5, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_378 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 378 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨7, 3, 8, 6, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_379 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 379 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨11, 0, 8, 1, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_380 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 380 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨10, 4, 8, 3, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_381 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 381 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨6, 5, 8, 6, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_382 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 382 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨10, 5, 8, 0, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_383 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 383 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨10, 5, 8, 1, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_384 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 384 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨0, 0, 8, 7, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_385 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 385 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨1, 0, 8, 7, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_386 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 386 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨1, 1, 8, 7, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_387 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 387 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨9, 7, 8, 0, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_388 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 388 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨2, 0, 8, 7, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_389 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 389 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨2, 1, 8, 7, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_390 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 390 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨9, 7, 8, 2, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_391 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 391 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨15, 6, 7, 1, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_392 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 392 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨2, 2, 8, 7, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_393 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 393 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨3, 0, 8, 7, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_394 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 394 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨3, 1, 8, 7, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_395 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 395 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨11, 4, 8, 1, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_396 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 396 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨10, 6, 8, 2, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_397 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 397 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨3, 2, 8, 7, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_398 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 398 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨13, 10, 7, 0, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_399 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 399 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨13, 10, 7, 1, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_400 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 400 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨4, 0, 8, 7, 2, by decide, by decide, Or.inl rfl, by decide⟩

private theorem exists_block_251_270 (n : ℕ) (hlo : 251 ≤ n) (hhi : n ≤ 270) :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ n = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b := by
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
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ n = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b := by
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
private theorem exists_block_291_310 (n : ℕ) (hlo : 291 ≤ n) (hhi : n ≤ 310) :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ n = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b := by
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
private theorem exists_block_311_330 (n : ℕ) (hlo : 311 ≤ n) (hhi : n ≤ 330) :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ n = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b := by
  interval_cases n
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
private theorem exists_block_331_350 (n : ℕ) (hlo : 331 ≤ n) (hhi : n ≤ 350) :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ n = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b := by
  interval_cases n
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
private theorem exists_block_351_370 (n : ℕ) (hlo : 351 ≤ n) (hhi : n ≤ 370) :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ n = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b := by
  interval_cases n
  · exact exists_351
  · exact exists_352
  · exact exists_353
  · exact exists_354
  · exact exists_355
  · exact exists_356
  · exact exists_357
  · exact exists_358
  · exact exists_359
  · exact exists_360
  · exact exists_361
  · exact exists_362
  · exact exists_363
  · exact exists_364
  · exact exists_365
  · exact exists_366
  · exact exists_367
  · exact exists_368
  · exact exists_369
  · exact exists_370
private theorem exists_block_371_390 (n : ℕ) (hlo : 371 ≤ n) (hhi : n ≤ 390) :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ n = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b := by
  interval_cases n
  · exact exists_371
  · exact exists_372
  · exact exists_373
  · exact exists_374
  · exact exists_375
  · exact exists_376
  · exact exists_377
  · exact exists_378
  · exact exists_379
  · exact exists_380
  · exact exists_381
  · exact exists_382
  · exact exists_383
  · exact exists_384
  · exact exists_385
  · exact exists_386
  · exact exists_387
  · exact exists_388
  · exact exists_389
  · exact exists_390
private theorem exists_block_391_400 (n : ℕ) (hlo : 391 ≤ n) (hhi : n ≤ 400) :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ n = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b := by
  interval_cases n
  · exact exists_391
  · exact exists_392
  · exact exists_393
  · exact exists_394
  · exact exists_395
  · exact exists_396
  · exact exists_397
  · exact exists_398
  · exact exists_399
  · exact exists_400

private theorem exists_of_range (n : ℕ) (hn : 250 < n) (hN : n ≤ 400) :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ n = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b := by
  have hlo : 251 ≤ n := Nat.succ_le_of_lt hn
  have hhi : n ≤ 400 := hN
  rcases Nat.lt_or_ge n 271 with hcut271 | hcut271
  · exact exists_block_251_270 n hlo (Nat.lt_succ_iff.mp hcut271)
  rcases Nat.lt_or_ge n 291 with hcut291 | hcut291
  · exact exists_block_271_290 n hcut271 (Nat.lt_succ_iff.mp hcut291)
  rcases Nat.lt_or_ge n 311 with hcut311 | hcut311
  · exact exists_block_291_310 n hcut291 (Nat.lt_succ_iff.mp hcut311)
  rcases Nat.lt_or_ge n 331 with hcut331 | hcut331
  · exact exists_block_311_330 n hcut311 (Nat.lt_succ_iff.mp hcut331)
  rcases Nat.lt_or_ge n 351 with hcut351 | hcut351
  · exact exists_block_331_350 n hcut331 (Nat.lt_succ_iff.mp hcut351)
  rcases Nat.lt_or_ge n 371 with hcut371 | hcut371
  · exact exists_block_351_370 n hcut351 (Nat.lt_succ_iff.mp hcut371)
  rcases Nat.lt_or_ge n 391 with hcut391 | hcut391
  · exact exists_block_371_390 n hcut371 (Nat.lt_succ_iff.mp hcut391)
  exact exists_block_391_400 n hcut391 hhi

def H1 : Prop :=
  ∀ n : ℕ, 250 < n → n ≤ 400 →
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ n = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b

def H2 : Prop :=
  ∀ n : ℕ, 400 < n →
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ n = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a349787_R1.H2 := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 400 n with h | h
  · exact h2 n h
  · exact h1 n hn h

end OMA.R_oeis_a349787_R1_H2_R1
