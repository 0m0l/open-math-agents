import OMAReductions.R_oeis_a273432_R1_H4_R1
import Mathlib

/-
  Explicit witnesses for 256 ≤ b ≤ 405, for a = 0, 1, 2, of H1 of oeis-a273432.R1.H4.R1.
  The leftover is the same statement for b > 405.
-/

namespace OMA.R_oeis_a273432_R1_H4_R1_H1_R1

private theorem ex_0_256 (hlo : 256 ≤ 256) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 256 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 24, 42, by decide, by decide, by decide⟩
private theorem ex_0_257 (hlo : 256 ≤ 257) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 257 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨16, 38, 36, by decide, by decide, by decide⟩
private theorem ex_0_258 (hlo : 256 ≤ 258) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 258 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 24, 42, by decide, by decide, by decide⟩
private theorem ex_0_259 (hlo : 256 ≤ 259) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 259 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨13, 15, 44, by decide, by decide, by decide⟩
private theorem ex_0_260 (hlo : 256 ≤ 260) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 260 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨7, 25, 42, by decide, by decide, by decide⟩
private theorem ex_0_261 (hlo : 256 ≤ 261) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 261 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨16, 30, 40, by decide, by decide, by decide⟩
private theorem ex_0_262 (hlo : 256 ≤ 262) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 262 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 18, 44, by decide, by decide, by decide⟩
private theorem ex_0_263 (hlo : 256 ≤ 263) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 263 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨13, 17, 44, by decide, by decide, by decide⟩
private theorem ex_0_264 (hlo : 256 ≤ 264) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 264 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 1, 46, by decide, by decide, by decide⟩
private theorem ex_0_265 (hlo : 256 ≤ 265) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 265 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 4, 46, by decide, by decide, by decide⟩
private theorem ex_0_266 (hlo : 256 ≤ 266) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 266 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨22, 24, 42, by decide, by decide, by decide⟩
private theorem ex_0_267 (hlo : 256 ≤ 267) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 267 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 7, 46, by decide, by decide, by decide⟩
private theorem ex_0_268 (hlo : 256 ≤ 268) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 268 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨7, 7, 46, by decide, by decide, by decide⟩
private theorem ex_0_269 (hlo : 256 ≤ 269) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 269 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 9, 46, by decide, by decide, by decide⟩
private theorem ex_0_270 (hlo : 256 ≤ 270) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 270 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨7, 9, 46, by decide, by decide, by decide⟩
private theorem ex_0_271 (hlo : 256 ≤ 271) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 271 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 28, 42, by decide, by decide, by decide⟩
private theorem ex_0_272 (hlo : 256 ≤ 272) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 272 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 22, 44, by decide, by decide, by decide⟩
private theorem ex_0_273 (hlo : 256 ≤ 273) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 273 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 12, 46, by decide, by decide, by decide⟩
private theorem ex_0_274 (hlo : 256 ≤ 274) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 274 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨19, 41, 36, by decide, by decide, by decide⟩
private theorem ex_0_275 (hlo : 256 ≤ 275) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 275 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 12, 46, by decide, by decide, by decide⟩
private theorem ex_0_276 (hlo : 256 ≤ 276) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 276 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨13, 29, 42, by decide, by decide, by decide⟩
private theorem ex_0_277 (hlo : 256 ≤ 277) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 277 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨16, 22, 44, by decide, by decide, by decide⟩
private theorem ex_0_278 (hlo : 256 ≤ 278) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 278 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨13, 13, 46, by decide, by decide, by decide⟩
private theorem ex_0_279 (hlo : 256 ≤ 279) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 279 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨7, 15, 46, by decide, by decide, by decide⟩
private theorem ex_0_280 (hlo : 256 ≤ 280) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 280 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 16, 46, by decide, by decide, by decide⟩
private theorem ex_0_281 (hlo : 256 ≤ 281) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 281 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨7, 31, 42, by decide, by decide, by decide⟩
private theorem ex_0_282 (hlo : 256 ≤ 282) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 282 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 16, 46, by decide, by decide, by decide⟩
private theorem ex_0_283 (hlo : 256 ≤ 283) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 283 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨7, 17, 46, by decide, by decide, by decide⟩
private theorem ex_0_284 (hlo : 256 ≤ 284) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 284 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨13, 25, 44, by decide, by decide, by decide⟩
private theorem ex_0_285 (hlo : 256 ≤ 285) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 285 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨34, 36, 38, by decide, by decide, by decide⟩
private theorem ex_0_286 (hlo : 256 ≤ 286) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 286 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 32, 42, by decide, by decide, by decide⟩
private theorem ex_0_287 (hlo : 256 ≤ 287) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 287 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 27, 44, by decide, by decide, by decide⟩
private theorem ex_0_288 (hlo : 256 ≤ 288) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 288 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 3, 48, by decide, by decide, by decide⟩
private theorem ex_0_289 (hlo : 256 ≤ 289) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 289 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 5, 48, by decide, by decide, by decide⟩
private theorem ex_0_290 (hlo : 256 ≤ 290) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 290 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 6, 48, by decide, by decide, by decide⟩
private theorem ex_0_291 (hlo : 256 ≤ 291) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 291 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 20, 46, by decide, by decide, by decide⟩
private theorem ex_0_292 (hlo : 256 ≤ 292) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 292 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨55, 55, 18, by decide, by decide, by decide⟩
private theorem ex_0_293 (hlo : 256 ≤ 293) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 293 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨25, 31, 42, by decide, by decide, by decide⟩
private theorem ex_0_294 (hlo : 256 ≤ 294) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 294 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 10, 48, by decide, by decide, by decide⟩
private theorem ex_0_295 (hlo : 256 ≤ 295) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 295 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 11, 48, by decide, by decide, by decide⟩
private theorem ex_0_296 (hlo : 256 ≤ 296) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 296 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨7, 11, 48, by decide, by decide, by decide⟩
private theorem ex_0_297 (hlo : 256 ≤ 297) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 297 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 23, 46, by decide, by decide, by decide⟩
private theorem ex_0_298 (hlo : 256 ≤ 298) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 298 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 13, 48, by decide, by decide, by decide⟩
private theorem ex_0_299 (hlo : 256 ≤ 299) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 299 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨7, 13, 48, by decide, by decide, by decide⟩
private theorem ex_0_300 (hlo : 256 ≤ 300) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 300 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 14, 48, by decide, by decide, by decide⟩
private theorem ex_0_301 (hlo : 256 ≤ 301) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 301 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨25, 33, 42, by decide, by decide, by decide⟩
private theorem ex_0_302 (hlo : 256 ≤ 302) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 302 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 24, 46, by decide, by decide, by decide⟩
private theorem ex_0_303 (hlo : 256 ≤ 303) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 303 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 25, 46, by decide, by decide, by decide⟩
private theorem ex_0_304 (hlo : 256 ≤ 304) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 304 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨7, 25, 46, by decide, by decide, by decide⟩
private theorem ex_0_305 (hlo : 256 ≤ 305) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 305 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨13, 15, 48, by decide, by decide, by decide⟩
private theorem ex_0_306 (hlo : 256 ≤ 306) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 306 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨28, 38, 40, by decide, by decide, by decide⟩
private theorem ex_0_307 (hlo : 256 ≤ 307) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 307 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨25, 29, 44, by decide, by decide, by decide⟩
private theorem ex_0_308 (hlo : 256 ≤ 308) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 308 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 18, 48, by decide, by decide, by decide⟩
private theorem ex_0_309 (hlo : 256 ≤ 309) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 309 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨13, 17, 48, by decide, by decide, by decide⟩
private theorem ex_0_310 (hlo : 256 ≤ 310) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 310 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 19, 48, by decide, by decide, by decide⟩
private theorem ex_0_311 (hlo : 256 ≤ 311) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 311 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨7, 19, 48, by decide, by decide, by decide⟩
private theorem ex_0_312 (hlo : 256 ≤ 312) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 312 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 1, 50, by decide, by decide, by decide⟩
private theorem ex_0_313 (hlo : 256 ≤ 313) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 313 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 4, 50, by decide, by decide, by decide⟩
private theorem ex_0_314 (hlo : 256 ≤ 314) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 314 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨28, 30, 44, by decide, by decide, by decide⟩
private theorem ex_0_315 (hlo : 256 ≤ 315) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 315 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 7, 50, by decide, by decide, by decide⟩
private theorem ex_0_316 (hlo : 256 ≤ 316) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 316 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨7, 7, 50, by decide, by decide, by decide⟩
private theorem ex_0_317 (hlo : 256 ≤ 317) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 317 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 9, 50, by decide, by decide, by decide⟩
private theorem ex_0_318 (hlo : 256 ≤ 318) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 318 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨7, 9, 50, by decide, by decide, by decide⟩
private theorem ex_0_319 (hlo : 256 ≤ 319) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 319 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨16, 34, 44, by decide, by decide, by decide⟩
private theorem ex_0_320 (hlo : 256 ≤ 320) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 320 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨13, 29, 46, by decide, by decide, by decide⟩
private theorem ex_0_321 (hlo : 256 ≤ 321) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 321 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 12, 50, by decide, by decide, by decide⟩
private theorem ex_0_322 (hlo : 256 ≤ 322) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 322 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 40, 42, by decide, by decide, by decide⟩
private theorem ex_0_323 (hlo : 256 ≤ 323) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 323 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 12, 50, by decide, by decide, by decide⟩
private theorem ex_0_324 (hlo : 256 ≤ 324) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 324 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨13, 23, 48, by decide, by decide, by decide⟩
private theorem ex_0_325 (hlo : 256 ≤ 325) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 325 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨7, 31, 46, by decide, by decide, by decide⟩
private theorem ex_0_326 (hlo : 256 ≤ 326) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 326 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨13, 13, 50, by decide, by decide, by decide⟩
private theorem ex_0_327 (hlo : 256 ≤ 327) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 327 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨7, 15, 50, by decide, by decide, by decide⟩
private theorem ex_0_328 (hlo : 256 ≤ 328) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 328 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 16, 50, by decide, by decide, by decide⟩
private theorem ex_0_329 (hlo : 256 ≤ 329) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 329 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨37, 57, 28, by decide, by decide, by decide⟩
private theorem ex_0_330 (hlo : 256 ≤ 330) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 330 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 16, 50, by decide, by decide, by decide⟩
private theorem ex_0_331 (hlo : 256 ≤ 331) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 331 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨7, 17, 50, by decide, by decide, by decide⟩
private theorem ex_0_332 (hlo : 256 ≤ 332) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 332 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 33, 46, by decide, by decide, by decide⟩
private theorem ex_0_333 (hlo : 256 ≤ 333) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 333 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 27, 48, by decide, by decide, by decide⟩
private theorem ex_0_334 (hlo : 256 ≤ 334) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 334 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨19, 25, 48, by decide, by decide, by decide⟩
private theorem ex_0_335 (hlo : 256 ≤ 335) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 335 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨16, 26, 48, by decide, by decide, by decide⟩
private theorem ex_0_336 (hlo : 256 ≤ 336) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 336 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨52, 54, 28, by decide, by decide, by decide⟩
private theorem ex_0_337 (hlo : 256 ≤ 337) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 337 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 20, 50, by decide, by decide, by decide⟩
private theorem ex_0_338 (hlo : 256 ≤ 338) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 338 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 3, 52, by decide, by decide, by decide⟩
private theorem ex_0_339 (hlo : 256 ≤ 339) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 339 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 5, 52, by decide, by decide, by decide⟩
private theorem ex_0_340 (hlo : 256 ≤ 340) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 340 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 6, 52, by decide, by decide, by decide⟩
private theorem ex_0_341 (hlo : 256 ≤ 341) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 341 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨7, 29, 48, by decide, by decide, by decide⟩
private theorem ex_0_342 (hlo : 256 ≤ 342) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 342 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨19, 19, 50, by decide, by decide, by decide⟩
private theorem ex_0_343 (hlo : 256 ≤ 343) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 343 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨13, 21, 50, by decide, by decide, by decide⟩
private theorem ex_0_344 (hlo : 256 ≤ 344) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 344 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 10, 52, by decide, by decide, by decide⟩
private theorem ex_0_345 (hlo : 256 ≤ 345) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 345 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 11, 52, by decide, by decide, by decide⟩
private theorem ex_0_346 (hlo : 256 ≤ 346) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 346 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨7, 11, 52, by decide, by decide, by decide⟩
private theorem ex_0_347 (hlo : 256 ≤ 347) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 347 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨19, 21, 50, by decide, by decide, by decide⟩
private theorem ex_0_348 (hlo : 256 ≤ 348) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 348 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 13, 52, by decide, by decide, by decide⟩
private theorem ex_0_349 (hlo : 256 ≤ 349) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 349 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨7, 13, 52, by decide, by decide, by decide⟩
private theorem ex_0_350 (hlo : 256 ≤ 350) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 350 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 14, 52, by decide, by decide, by decide⟩
private theorem ex_0_351 (hlo : 256 ≤ 351) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 351 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 25, 50, by decide, by decide, by decide⟩
private theorem ex_0_352 (hlo : 256 ≤ 352) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 352 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨7, 25, 50, by decide, by decide, by decide⟩
private theorem ex_0_353 (hlo : 256 ≤ 353) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 353 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨25, 29, 48, by decide, by decide, by decide⟩
private theorem ex_0_354 (hlo : 256 ≤ 354) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 354 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨19, 41, 44, by decide, by decide, by decide⟩
private theorem ex_0_355 (hlo : 256 ≤ 355) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 355 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨13, 15, 52, by decide, by decide, by decide⟩
private theorem ex_0_356 (hlo : 256 ≤ 356) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 356 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 50, 40, by decide, by decide, by decide⟩
private theorem ex_0_357 (hlo : 256 ≤ 357) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 357 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨19, 37, 46, by decide, by decide, by decide⟩
private theorem ex_0_358 (hlo : 256 ≤ 358) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 358 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 18, 52, by decide, by decide, by decide⟩
private theorem ex_0_359 (hlo : 256 ≤ 359) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 359 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨13, 17, 52, by decide, by decide, by decide⟩
private theorem ex_0_360 (hlo : 256 ≤ 360) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 360 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 19, 52, by decide, by decide, by decide⟩
private theorem ex_0_361 (hlo : 256 ≤ 361) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 361 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨7, 19, 52, by decide, by decide, by decide⟩
private theorem ex_0_362 (hlo : 256 ≤ 362) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 362 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 51, 40, by decide, by decide, by decide⟩
private theorem ex_0_363 (hlo : 256 ≤ 363) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 363 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨16, 18, 52, by decide, by decide, by decide⟩
private theorem ex_0_364 (hlo : 256 ≤ 364) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 364 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 1, 54, by decide, by decide, by decide⟩
private theorem ex_0_365 (hlo : 256 ≤ 365) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 365 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 4, 54, by decide, by decide, by decide⟩
private theorem ex_0_366 (hlo : 256 ≤ 366) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 366 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨7, 21, 52, by decide, by decide, by decide⟩
private theorem ex_0_367 (hlo : 256 ≤ 367) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 367 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 7, 54, by decide, by decide, by decide⟩
private theorem ex_0_368 (hlo : 256 ≤ 368) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 368 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨7, 7, 54, by decide, by decide, by decide⟩
private theorem ex_0_369 (hlo : 256 ≤ 369) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 369 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 9, 54, by decide, by decide, by decide⟩
private theorem ex_0_370 (hlo : 256 ≤ 370) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 370 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨7, 9, 54, by decide, by decide, by decide⟩
private theorem ex_0_371 (hlo : 256 ≤ 371) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 371 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨22, 28, 50, by decide, by decide, by decide⟩
private theorem ex_0_372 (hlo : 256 ≤ 372) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 372 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨19, 29, 50, by decide, by decide, by decide⟩
private theorem ex_0_373 (hlo : 256 ≤ 373) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 373 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 12, 54, by decide, by decide, by decide⟩
private theorem ex_0_374 (hlo : 256 ≤ 374) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 374 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨13, 23, 52, by decide, by decide, by decide⟩
private theorem ex_0_375 (hlo : 256 ≤ 375) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 375 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 12, 54, by decide, by decide, by decide⟩
private theorem ex_0_376 (hlo : 256 ≤ 376) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 376 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 32, 50, by decide, by decide, by decide⟩
private theorem ex_0_377 (hlo : 256 ≤ 377) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 377 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨25, 35, 48, by decide, by decide, by decide⟩
private theorem ex_0_378 (hlo : 256 ≤ 378) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 378 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨13, 13, 54, by decide, by decide, by decide⟩
private theorem ex_0_379 (hlo : 256 ≤ 379) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 379 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨7, 15, 54, by decide, by decide, by decide⟩
private theorem ex_0_380 (hlo : 256 ≤ 380) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 380 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 16, 54, by decide, by decide, by decide⟩
private theorem ex_0_381 (hlo : 256 ≤ 381) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 381 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨7, 33, 50, by decide, by decide, by decide⟩
private theorem ex_0_382 (hlo : 256 ≤ 382) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 382 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 16, 54, by decide, by decide, by decide⟩
private theorem ex_0_383 (hlo : 256 ≤ 383) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 383 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨7, 17, 54, by decide, by decide, by decide⟩
private theorem ex_0_384 (hlo : 256 ≤ 384) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 384 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨19, 25, 52, by decide, by decide, by decide⟩
private theorem ex_0_385 (hlo : 256 ≤ 385) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 385 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨16, 26, 52, by decide, by decide, by decide⟩
private theorem ex_0_386 (hlo : 256 ≤ 386) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 386 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨22, 32, 50, by decide, by decide, by decide⟩
private theorem ex_0_387 (hlo : 256 ≤ 387) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 387 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨19, 43, 46, by decide, by decide, by decide⟩
private theorem ex_0_388 (hlo : 256 ≤ 388) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 388 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨34, 40, 46, by decide, by decide, by decide⟩
private theorem ex_0_389 (hlo : 256 ≤ 389) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 389 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 20, 54, by decide, by decide, by decide⟩
private theorem ex_0_390 (hlo : 256 ≤ 390) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 390 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨13, 19, 54, by decide, by decide, by decide⟩
private theorem ex_0_391 (hlo : 256 ≤ 391) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 391 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 20, 54, by decide, by decide, by decide⟩
private theorem ex_0_392 (hlo : 256 ≤ 392) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 392 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 3, 56, by decide, by decide, by decide⟩
private theorem ex_0_393 (hlo : 256 ≤ 393) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 393 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 5, 56, by decide, by decide, by decide⟩
private theorem ex_0_394 (hlo : 256 ≤ 394) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 394 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 6, 56, by decide, by decide, by decide⟩
private theorem ex_0_395 (hlo : 256 ≤ 395) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 395 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨13, 21, 54, by decide, by decide, by decide⟩
private theorem ex_0_396 (hlo : 256 ≤ 396) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 396 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨25, 27, 52, by decide, by decide, by decide⟩
private theorem ex_0_397 (hlo : 256 ≤ 397) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 397 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 23, 54, by decide, by decide, by decide⟩
private theorem ex_0_398 (hlo : 256 ≤ 398) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 398 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 10, 56, by decide, by decide, by decide⟩
private theorem ex_0_399 (hlo : 256 ≤ 399) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 399 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 11, 56, by decide, by decide, by decide⟩
private theorem ex_0_400 (hlo : 256 ≤ 400) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 400 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨7, 11, 56, by decide, by decide, by decide⟩
private theorem ex_0_401 (hlo : 256 ≤ 401) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 401 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨13, 31, 52, by decide, by decide, by decide⟩
private theorem ex_0_402 (hlo : 256 ≤ 402) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 402 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 13, 56, by decide, by decide, by decide⟩
private theorem ex_0_403 (hlo : 256 ≤ 403) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 403 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨7, 13, 56, by decide, by decide, by decide⟩
private theorem ex_0_404 (hlo : 256 ≤ 404) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 404 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 14, 56, by decide, by decide, by decide⟩
private theorem ex_0_405 (hlo : 256 ≤ 405) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 405 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨19, 31, 52, by decide, by decide, by decide⟩
private theorem blk_0_256_275 (b : ℕ) (hlo : 256 ≤ b) (hhi : b ≤ 275) (hge : 256 ≤ b) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * b + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := by
  interval_cases b
  · exact ex_0_256 hge
  · exact ex_0_257 hge
  · exact ex_0_258 hge
  · exact ex_0_259 hge
  · exact ex_0_260 hge
  · exact ex_0_261 hge
  · exact ex_0_262 hge
  · exact ex_0_263 hge
  · exact ex_0_264 hge
  · exact ex_0_265 hge
  · exact ex_0_266 hge
  · exact ex_0_267 hge
  · exact ex_0_268 hge
  · exact ex_0_269 hge
  · exact ex_0_270 hge
  · exact ex_0_271 hge
  · exact ex_0_272 hge
  · exact ex_0_273 hge
  · exact ex_0_274 hge
  · exact ex_0_275 hge
private theorem blk_0_276_295 (b : ℕ) (hlo : 276 ≤ b) (hhi : b ≤ 295) (hge : 256 ≤ b) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * b + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := by
  interval_cases b
  · exact ex_0_276 hge
  · exact ex_0_277 hge
  · exact ex_0_278 hge
  · exact ex_0_279 hge
  · exact ex_0_280 hge
  · exact ex_0_281 hge
  · exact ex_0_282 hge
  · exact ex_0_283 hge
  · exact ex_0_284 hge
  · exact ex_0_285 hge
  · exact ex_0_286 hge
  · exact ex_0_287 hge
  · exact ex_0_288 hge
  · exact ex_0_289 hge
  · exact ex_0_290 hge
  · exact ex_0_291 hge
  · exact ex_0_292 hge
  · exact ex_0_293 hge
  · exact ex_0_294 hge
  · exact ex_0_295 hge
private theorem blk_0_296_315 (b : ℕ) (hlo : 296 ≤ b) (hhi : b ≤ 315) (hge : 256 ≤ b) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * b + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := by
  interval_cases b
  · exact ex_0_296 hge
  · exact ex_0_297 hge
  · exact ex_0_298 hge
  · exact ex_0_299 hge
  · exact ex_0_300 hge
  · exact ex_0_301 hge
  · exact ex_0_302 hge
  · exact ex_0_303 hge
  · exact ex_0_304 hge
  · exact ex_0_305 hge
  · exact ex_0_306 hge
  · exact ex_0_307 hge
  · exact ex_0_308 hge
  · exact ex_0_309 hge
  · exact ex_0_310 hge
  · exact ex_0_311 hge
  · exact ex_0_312 hge
  · exact ex_0_313 hge
  · exact ex_0_314 hge
  · exact ex_0_315 hge
private theorem blk_0_316_335 (b : ℕ) (hlo : 316 ≤ b) (hhi : b ≤ 335) (hge : 256 ≤ b) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * b + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := by
  interval_cases b
  · exact ex_0_316 hge
  · exact ex_0_317 hge
  · exact ex_0_318 hge
  · exact ex_0_319 hge
  · exact ex_0_320 hge
  · exact ex_0_321 hge
  · exact ex_0_322 hge
  · exact ex_0_323 hge
  · exact ex_0_324 hge
  · exact ex_0_325 hge
  · exact ex_0_326 hge
  · exact ex_0_327 hge
  · exact ex_0_328 hge
  · exact ex_0_329 hge
  · exact ex_0_330 hge
  · exact ex_0_331 hge
  · exact ex_0_332 hge
  · exact ex_0_333 hge
  · exact ex_0_334 hge
  · exact ex_0_335 hge
private theorem blk_0_336_355 (b : ℕ) (hlo : 336 ≤ b) (hhi : b ≤ 355) (hge : 256 ≤ b) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * b + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := by
  interval_cases b
  · exact ex_0_336 hge
  · exact ex_0_337 hge
  · exact ex_0_338 hge
  · exact ex_0_339 hge
  · exact ex_0_340 hge
  · exact ex_0_341 hge
  · exact ex_0_342 hge
  · exact ex_0_343 hge
  · exact ex_0_344 hge
  · exact ex_0_345 hge
  · exact ex_0_346 hge
  · exact ex_0_347 hge
  · exact ex_0_348 hge
  · exact ex_0_349 hge
  · exact ex_0_350 hge
  · exact ex_0_351 hge
  · exact ex_0_352 hge
  · exact ex_0_353 hge
  · exact ex_0_354 hge
  · exact ex_0_355 hge
private theorem blk_0_356_375 (b : ℕ) (hlo : 356 ≤ b) (hhi : b ≤ 375) (hge : 256 ≤ b) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * b + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := by
  interval_cases b
  · exact ex_0_356 hge
  · exact ex_0_357 hge
  · exact ex_0_358 hge
  · exact ex_0_359 hge
  · exact ex_0_360 hge
  · exact ex_0_361 hge
  · exact ex_0_362 hge
  · exact ex_0_363 hge
  · exact ex_0_364 hge
  · exact ex_0_365 hge
  · exact ex_0_366 hge
  · exact ex_0_367 hge
  · exact ex_0_368 hge
  · exact ex_0_369 hge
  · exact ex_0_370 hge
  · exact ex_0_371 hge
  · exact ex_0_372 hge
  · exact ex_0_373 hge
  · exact ex_0_374 hge
  · exact ex_0_375 hge
private theorem blk_0_376_395 (b : ℕ) (hlo : 376 ≤ b) (hhi : b ≤ 395) (hge : 256 ≤ b) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * b + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := by
  interval_cases b
  · exact ex_0_376 hge
  · exact ex_0_377 hge
  · exact ex_0_378 hge
  · exact ex_0_379 hge
  · exact ex_0_380 hge
  · exact ex_0_381 hge
  · exact ex_0_382 hge
  · exact ex_0_383 hge
  · exact ex_0_384 hge
  · exact ex_0_385 hge
  · exact ex_0_386 hge
  · exact ex_0_387 hge
  · exact ex_0_388 hge
  · exact ex_0_389 hge
  · exact ex_0_390 hge
  · exact ex_0_391 hge
  · exact ex_0_392 hge
  · exact ex_0_393 hge
  · exact ex_0_394 hge
  · exact ex_0_395 hge
private theorem blk_0_396_405 (b : ℕ) (hlo : 396 ≤ b) (hhi : b ≤ 405) (hge : 256 ≤ b) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * b + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := by
  interval_cases b
  · exact ex_0_396 hge
  · exact ex_0_397 hge
  · exact ex_0_398 hge
  · exact ex_0_399 hge
  · exact ex_0_400 hge
  · exact ex_0_401 hge
  · exact ex_0_402 hge
  · exact ex_0_403 hge
  · exact ex_0_404 hge
  · exact ex_0_405 hge
private theorem rng_0 (b : ℕ) (hlo : 256 ≤ b) (hN : b ≤ 405) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * b + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := by
  rcases Nat.lt_or_ge b 276 with h276 | h276
  · exact blk_0_256_275 b hlo (Nat.lt_succ_iff.mp h276) hlo
  rcases Nat.lt_or_ge b 296 with h296 | h296
  · exact blk_0_276_295 b h276 (Nat.lt_succ_iff.mp h296) hlo
  rcases Nat.lt_or_ge b 316 with h316 | h316
  · exact blk_0_296_315 b h296 (Nat.lt_succ_iff.mp h316) hlo
  rcases Nat.lt_or_ge b 336 with h336 | h336
  · exact blk_0_316_335 b h316 (Nat.lt_succ_iff.mp h336) hlo
  rcases Nat.lt_or_ge b 356 with h356 | h356
  · exact blk_0_336_355 b h336 (Nat.lt_succ_iff.mp h356) hlo
  rcases Nat.lt_or_ge b 376 with h376 | h376
  · exact blk_0_356_375 b h356 (Nat.lt_succ_iff.mp h376) hlo
  rcases Nat.lt_or_ge b 396 with h396 | h396
  · exact blk_0_376_395 b h376 (Nat.lt_succ_iff.mp h396) hlo
  exact blk_0_396_405 b h396 hN hlo

private theorem ex_1_256 (hlo : 256 ≤ 256) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 256 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 24, 89, by decide, by decide, by decide⟩
private theorem ex_1_257 (hlo : 256 ≤ 257) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 257 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨22, 22, 89, by decide, by decide, by decide⟩
private theorem ex_1_258 (hlo : 256 ≤ 258) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 258 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 26, 89, by decide, by decide, by decide⟩
private theorem ex_1_259 (hlo : 256 ≤ 259) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 259 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 38, 87, by decide, by decide, by decide⟩
private theorem ex_1_260 (hlo : 256 ≤ 260) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 260 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨22, 26, 89, by decide, by decide, by decide⟩
private theorem ex_1_261 (hlo : 256 ≤ 261) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 261 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 30, 89, by decide, by decide, by decide⟩
private theorem ex_1_262 (hlo : 256 ≤ 262) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 262 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨16, 60, 81, by decide, by decide, by decide⟩
private theorem ex_1_263 (hlo : 256 ≤ 263) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 263 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 32, 89, by decide, by decide, by decide⟩
private theorem ex_1_264 (hlo : 256 ≤ 264) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 264 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 42, 87, by decide, by decide, by decide⟩
private theorem ex_1_265 (hlo : 256 ≤ 265) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 265 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 34, 89, by decide, by decide, by decide⟩
private theorem ex_1_266 (hlo : 256 ≤ 266) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 266 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨22, 42, 87, by decide, by decide, by decide⟩
private theorem ex_1_267 (hlo : 256 ≤ 267) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 267 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨28, 32, 89, by decide, by decide, by decide⟩
private theorem ex_1_268 (hlo : 256 ≤ 268) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 268 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨46, 58, 81, by decide, by decide, by decide⟩
private theorem ex_1_269 (hlo : 256 ≤ 269) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 269 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 46, 87, by decide, by decide, by decide⟩
private theorem ex_1_270 (hlo : 256 ≤ 270) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 270 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 4, 93, by decide, by decide, by decide⟩
private theorem ex_1_271 (hlo : 256 ≤ 271) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 271 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨34, 34, 89, by decide, by decide, by decide⟩
private theorem ex_1_272 (hlo : 256 ≤ 272) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 272 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 12, 93, by decide, by decide, by decide⟩
private theorem ex_1_273 (hlo : 256 ≤ 273) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 273 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 66, 81, by decide, by decide, by decide⟩
private theorem ex_1_274 (hlo : 256 ≤ 274) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 274 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨40, 72, 77, by decide, by decide, by decide⟩
private theorem ex_1_275 (hlo : 256 ≤ 275) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 275 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨16, 16, 93, by decide, by decide, by decide⟩
private theorem ex_1_276 (hlo : 256 ≤ 276) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 276 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 20, 93, by decide, by decide, by decide⟩
private theorem ex_1_277 (hlo : 256 ≤ 277) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 277 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨22, 42, 89, by decide, by decide, by decide⟩
private theorem ex_1_278 (hlo : 256 ≤ 278) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 278 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨16, 68, 81, by decide, by decide, by decide⟩
private theorem ex_1_279 (hlo : 256 ≤ 279) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 279 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨28, 76, 77, by decide, by decide, by decide⟩
private theorem ex_1_280 (hlo : 256 ≤ 280) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 280 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨16, 24, 93, by decide, by decide, by decide⟩
private theorem ex_1_281 (hlo : 256 ≤ 281) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 281 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨34, 50, 87, by decide, by decide, by decide⟩
private theorem ex_1_282 (hlo : 256 ≤ 282) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 282 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 6, 95, by decide, by decide, by decide⟩
private theorem ex_1_283 (hlo : 256 ≤ 283) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 283 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 10, 95, by decide, by decide, by decide⟩
private theorem ex_1_284 (hlo : 256 ≤ 284) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 284 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨22, 54, 87, by decide, by decide, by decide⟩
private theorem ex_1_285 (hlo : 256 ≤ 285) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 285 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 14, 95, by decide, by decide, by decide⟩
private theorem ex_1_286 (hlo : 256 ≤ 286) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 286 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨28, 28, 93, by decide, by decide, by decide⟩
private theorem ex_1_287 (hlo : 256 ≤ 287) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 287 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 18, 95, by decide, by decide, by decide⟩
private theorem ex_1_288 (hlo : 256 ≤ 288) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 288 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨64, 68, 79, by decide, by decide, by decide⟩
private theorem ex_1_289 (hlo : 256 ≤ 289) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 289 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨16, 20, 95, by decide, by decide, by decide⟩
private theorem ex_1_290 (hlo : 256 ≤ 290) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 290 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 36, 93, by decide, by decide, by decide⟩
private theorem ex_1_291 (hlo : 256 ≤ 291) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 291 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨46, 46, 89, by decide, by decide, by decide⟩
private theorem ex_1_292 (hlo : 256 ≤ 292) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 292 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 26, 95, by decide, by decide, by decide⟩
private theorem ex_1_293 (hlo : 256 ≤ 293) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 293 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 54, 89, by decide, by decide, by decide⟩
private theorem ex_1_294 (hlo : 256 ≤ 294) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 294 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 6, 97, by decide, by decide, by decide⟩
private theorem ex_1_295 (hlo : 256 ≤ 295) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 295 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 10, 97, by decide, by decide, by decide⟩
private theorem ex_1_296 (hlo : 256 ≤ 296) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 296 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 30, 95, by decide, by decide, by decide⟩
private theorem ex_1_297 (hlo : 256 ≤ 297) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 297 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 14, 97, by decide, by decide, by decide⟩
private theorem ex_1_298 (hlo : 256 ≤ 298) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 298 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨22, 30, 95, by decide, by decide, by decide⟩
private theorem ex_1_299 (hlo : 256 ≤ 299) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 299 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 18, 97, by decide, by decide, by decide⟩
private theorem ex_1_300 (hlo : 256 ≤ 300) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 300 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 34, 95, by decide, by decide, by decide⟩
private theorem ex_1_301 (hlo : 256 ≤ 301) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 301 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨16, 20, 97, by decide, by decide, by decide⟩
private theorem ex_1_302 (hlo : 256 ≤ 302) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 302 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨22, 34, 95, by decide, by decide, by decide⟩
private theorem ex_1_303 (hlo : 256 ≤ 303) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 303 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨16, 36, 95, by decide, by decide, by decide⟩
private theorem ex_1_304 (hlo : 256 ≤ 304) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 304 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 26, 97, by decide, by decide, by decide⟩
private theorem ex_1_305 (hlo : 256 ≤ 305) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 305 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨76, 76, 77, by decide, by decide, by decide⟩
private theorem ex_1_306 (hlo : 256 ≤ 306) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 306 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 4, 99, by decide, by decide, by decide⟩
private theorem ex_1_307 (hlo : 256 ≤ 307) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 307 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨16, 28, 97, by decide, by decide, by decide⟩
private theorem ex_1_308 (hlo : 256 ≤ 308) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 308 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 12, 99, by decide, by decide, by decide⟩
private theorem ex_1_309 (hlo : 256 ≤ 309) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 309 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 42, 95, by decide, by decide, by decide⟩
private theorem ex_1_310 (hlo : 256 ≤ 310) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 310 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨22, 30, 97, by decide, by decide, by decide⟩
private theorem ex_1_311 (hlo : 256 ≤ 311) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 311 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨16, 16, 99, by decide, by decide, by decide⟩
private theorem ex_1_312 (hlo : 256 ≤ 312) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 312 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 20, 99, by decide, by decide, by decide⟩
private theorem ex_1_313 (hlo : 256 ≤ 313) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 313 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨16, 44, 95, by decide, by decide, by decide⟩
private theorem ex_1_314 (hlo : 256 ≤ 314) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 314 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨22, 34, 97, by decide, by decide, by decide⟩
private theorem ex_1_315 (hlo : 256 ≤ 315) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 315 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨16, 36, 97, by decide, by decide, by decide⟩
private theorem ex_1_316 (hlo : 256 ≤ 316) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 316 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨16, 24, 99, by decide, by decide, by decide⟩
private theorem ex_1_317 (hlo : 256 ≤ 317) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 317 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨22, 46, 95, by decide, by decide, by decide⟩
private theorem ex_1_318 (hlo : 256 ≤ 318) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 318 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 28, 99, by decide, by decide, by decide⟩
private theorem ex_1_319 (hlo : 256 ≤ 319) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 319 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨52, 76, 83, by decide, by decide, by decide⟩
private theorem ex_1_320 (hlo : 256 ≤ 320) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 320 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨40, 44, 95, by decide, by decide, by decide⟩
private theorem ex_1_321 (hlo : 256 ≤ 321) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 321 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 42, 97, by decide, by decide, by decide⟩
private theorem ex_1_322 (hlo : 256 ≤ 322) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 322 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨28, 28, 99, by decide, by decide, by decide⟩
private theorem ex_1_323 (hlo : 256 ≤ 323) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 323 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨16, 32, 99, by decide, by decide, by decide⟩
private theorem ex_1_324 (hlo : 256 ≤ 324) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 324 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 70, 89, by decide, by decide, by decide⟩
private theorem ex_1_325 (hlo : 256 ≤ 325) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 325 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨16, 44, 97, by decide, by decide, by decide⟩
private theorem ex_1_326 (hlo : 256 ≤ 326) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 326 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 36, 99, by decide, by decide, by decide⟩
private theorem ex_1_327 (hlo : 256 ≤ 327) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 327 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨34, 42, 97, by decide, by decide, by decide⟩
private theorem ex_1_328 (hlo : 256 ≤ 328) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 328 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 72, 89, by decide, by decide, by decide⟩
private theorem ex_1_329 (hlo : 256 ≤ 329) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 329 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨22, 46, 97, by decide, by decide, by decide⟩
private theorem ex_1_330 (hlo : 256 ≤ 330) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 330 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨28, 36, 99, by decide, by decide, by decide⟩
private theorem ex_1_331 (hlo : 256 ≤ 331) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 331 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 2, 103, by decide, by decide, by decide⟩
private theorem ex_1_332 (hlo : 256 ≤ 332) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 332 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 8, 103, by decide, by decide, by decide⟩
private theorem ex_1_333 (hlo : 256 ≤ 333) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 333 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 10, 103, by decide, by decide, by decide⟩
private theorem ex_1_334 (hlo : 256 ≤ 334) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 334 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 14, 103, by decide, by decide, by decide⟩
private theorem ex_1_335 (hlo : 256 ≤ 335) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 335 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 16, 103, by decide, by decide, by decide⟩
private theorem ex_1_336 (hlo : 256 ≤ 336) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 336 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 18, 103, by decide, by decide, by decide⟩
private theorem ex_1_337 (hlo : 256 ≤ 337) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 337 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨16, 52, 97, by decide, by decide, by decide⟩
private theorem ex_1_338 (hlo : 256 ≤ 338) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 338 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨46, 54, 95, by decide, by decide, by decide⟩
private theorem ex_1_339 (hlo : 256 ≤ 339) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 339 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 22, 103, by decide, by decide, by decide⟩
private theorem ex_1_340 (hlo : 256 ≤ 340) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 340 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 24, 103, by decide, by decide, by decide⟩
private theorem ex_1_341 (hlo : 256 ≤ 341) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 341 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨22, 22, 103, by decide, by decide, by decide⟩
private theorem ex_1_342 (hlo : 256 ≤ 342) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 342 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 26, 103, by decide, by decide, by decide⟩
private theorem ex_1_343 (hlo : 256 ≤ 343) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 343 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨16, 48, 99, by decide, by decide, by decide⟩
private theorem ex_1_344 (hlo : 256 ≤ 344) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 344 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 2, 105, by decide, by decide, by decide⟩
private theorem ex_1_345 (hlo : 256 ≤ 345) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 345 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 8, 105, by decide, by decide, by decide⟩
private theorem ex_1_346 (hlo : 256 ≤ 346) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 346 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 10, 105, by decide, by decide, by decide⟩
private theorem ex_1_347 (hlo : 256 ≤ 347) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 347 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 14, 105, by decide, by decide, by decide⟩
private theorem ex_1_348 (hlo : 256 ≤ 348) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 348 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 16, 105, by decide, by decide, by decide⟩
private theorem ex_1_349 (hlo : 256 ≤ 349) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 349 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 18, 105, by decide, by decide, by decide⟩
private theorem ex_1_350 (hlo : 256 ≤ 350) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 350 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨40, 48, 99, by decide, by decide, by decide⟩
private theorem ex_1_351 (hlo : 256 ≤ 351) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 351 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨28, 32, 103, by decide, by decide, by decide⟩
private theorem ex_1_352 (hlo : 256 ≤ 352) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 352 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 22, 105, by decide, by decide, by decide⟩
private theorem ex_1_353 (hlo : 256 ≤ 353) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 353 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 24, 105, by decide, by decide, by decide⟩
private theorem ex_1_354 (hlo : 256 ≤ 354) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 354 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨22, 22, 105, by decide, by decide, by decide⟩
private theorem ex_1_355 (hlo : 256 ≤ 355) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 355 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 26, 105, by decide, by decide, by decide⟩
private theorem ex_1_356 (hlo : 256 ≤ 356) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 356 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨22, 38, 103, by decide, by decide, by decide⟩
private theorem ex_1_357 (hlo : 256 ≤ 357) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 357 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨22, 26, 105, by decide, by decide, by decide⟩
private theorem ex_1_358 (hlo : 256 ≤ 358) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 358 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 30, 105, by decide, by decide, by decide⟩
private theorem ex_1_359 (hlo : 256 ≤ 359) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 359 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 42, 103, by decide, by decide, by decide⟩
private theorem ex_1_360 (hlo : 256 ≤ 360) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 360 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 32, 105, by decide, by decide, by decide⟩
private theorem ex_1_361 (hlo : 256 ≤ 361) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 361 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨22, 42, 103, by decide, by decide, by decide⟩
private theorem ex_1_362 (hlo : 256 ≤ 362) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 362 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 34, 105, by decide, by decide, by decide⟩
private theorem ex_1_363 (hlo : 256 ≤ 363) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 363 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨40, 56, 99, by decide, by decide, by decide⟩
private theorem ex_1_364 (hlo : 256 ≤ 364) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 364 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨28, 32, 105, by decide, by decide, by decide⟩
private theorem ex_1_365 (hlo : 256 ≤ 365) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 365 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨22, 86, 89, by decide, by decide, by decide⟩
private theorem ex_1_366 (hlo : 256 ≤ 366) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 366 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨28, 60, 99, by decide, by decide, by decide⟩
private theorem ex_1_367 (hlo : 256 ≤ 367) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 367 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 38, 105, by decide, by decide, by decide⟩
private theorem ex_1_368 (hlo : 256 ≤ 368) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 368 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨34, 34, 105, by decide, by decide, by decide⟩
private theorem ex_1_369 (hlo : 256 ≤ 369) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 369 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨22, 38, 105, by decide, by decide, by decide⟩
private theorem ex_1_370 (hlo : 256 ≤ 370) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 370 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨34, 46, 103, by decide, by decide, by decide⟩
private theorem ex_1_371 (hlo : 256 ≤ 371) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 371 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 4, 109, by decide, by decide, by decide⟩
private theorem ex_1_372 (hlo : 256 ≤ 372) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 372 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 42, 105, by decide, by decide, by decide⟩
private theorem ex_1_373 (hlo : 256 ≤ 373) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 373 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 12, 109, by decide, by decide, by decide⟩
private theorem ex_1_374 (hlo : 256 ≤ 374) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 374 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨22, 42, 105, by decide, by decide, by decide⟩
private theorem ex_1_375 (hlo : 256 ≤ 375) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 375 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨46, 46, 103, by decide, by decide, by decide⟩
private theorem ex_1_376 (hlo : 256 ≤ 376) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 376 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨16, 16, 109, by decide, by decide, by decide⟩
private theorem ex_1_377 (hlo : 256 ≤ 377) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 377 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 20, 109, by decide, by decide, by decide⟩
private theorem ex_1_378 (hlo : 256 ≤ 378) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 378 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨40, 64, 99, by decide, by decide, by decide⟩
private theorem ex_1_379 (hlo : 256 ≤ 379) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 379 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨22, 54, 103, by decide, by decide, by decide⟩
private theorem ex_1_380 (hlo : 256 ≤ 380) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 380 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 48, 105, by decide, by decide, by decide⟩
private theorem ex_1_381 (hlo : 256 ≤ 381) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 381 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨16, 24, 109, by decide, by decide, by decide⟩
private theorem ex_1_382 (hlo : 256 ≤ 382) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 382 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨28, 68, 99, by decide, by decide, by decide⟩
private theorem ex_1_383 (hlo : 256 ≤ 383) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 383 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 28, 109, by decide, by decide, by decide⟩
private theorem ex_1_384 (hlo : 256 ≤ 384) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 384 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨28, 48, 105, by decide, by decide, by decide⟩
private theorem ex_1_385 (hlo : 256 ≤ 385) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 385 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 6, 111, by decide, by decide, by decide⟩
private theorem ex_1_386 (hlo : 256 ≤ 386) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 386 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 10, 111, by decide, by decide, by decide⟩
private theorem ex_1_387 (hlo : 256 ≤ 387) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 387 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨28, 28, 109, by decide, by decide, by decide⟩
private theorem ex_1_388 (hlo : 256 ≤ 388) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 388 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 14, 111, by decide, by decide, by decide⟩
private theorem ex_1_389 (hlo : 256 ≤ 389) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 389 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨34, 50, 105, by decide, by decide, by decide⟩
private theorem ex_1_390 (hlo : 256 ≤ 390) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 390 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 18, 111, by decide, by decide, by decide⟩
private theorem ex_1_391 (hlo : 256 ≤ 391) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 391 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 36, 109, by decide, by decide, by decide⟩
private theorem ex_1_392 (hlo : 256 ≤ 392) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 392 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨16, 20, 111, by decide, by decide, by decide⟩
private theorem ex_1_393 (hlo : 256 ≤ 393) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 393 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 56, 105, by decide, by decide, by decide⟩
private theorem ex_1_394 (hlo : 256 ≤ 394) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 394 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨46, 50, 105, by decide, by decide, by decide⟩
private theorem ex_1_395 (hlo : 256 ≤ 395) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 395 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 26, 111, by decide, by decide, by decide⟩
private theorem ex_1_396 (hlo : 256 ≤ 396) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 396 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 76, 99, by decide, by decide, by decide⟩
private theorem ex_1_397 (hlo : 256 ≤ 397) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 397 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨16, 40, 109, by decide, by decide, by decide⟩
private theorem ex_1_398 (hlo : 256 ≤ 398) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 398 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨16, 28, 111, by decide, by decide, by decide⟩
private theorem ex_1_399 (hlo : 256 ≤ 399) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 399 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 6, 113, by decide, by decide, by decide⟩
private theorem ex_1_400 (hlo : 256 ≤ 400) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 400 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 10, 113, by decide, by decide, by decide⟩
private theorem ex_1_401 (hlo : 256 ≤ 401) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 401 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨22, 30, 111, by decide, by decide, by decide⟩
private theorem ex_1_402 (hlo : 256 ≤ 402) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 402 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 14, 113, by decide, by decide, by decide⟩
private theorem ex_1_403 (hlo : 256 ≤ 403) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 403 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 34, 111, by decide, by decide, by decide⟩
private theorem ex_1_404 (hlo : 256 ≤ 404) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 404 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 18, 113, by decide, by decide, by decide⟩
private theorem ex_1_405 (hlo : 256 ≤ 405) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 405 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨22, 34, 111, by decide, by decide, by decide⟩
private theorem blk_1_256_275 (b : ℕ) (hlo : 256 ≤ b) (hhi : b ≤ 275) (hge : 256 ≤ b) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * b + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := by
  interval_cases b
  · exact ex_1_256 hge
  · exact ex_1_257 hge
  · exact ex_1_258 hge
  · exact ex_1_259 hge
  · exact ex_1_260 hge
  · exact ex_1_261 hge
  · exact ex_1_262 hge
  · exact ex_1_263 hge
  · exact ex_1_264 hge
  · exact ex_1_265 hge
  · exact ex_1_266 hge
  · exact ex_1_267 hge
  · exact ex_1_268 hge
  · exact ex_1_269 hge
  · exact ex_1_270 hge
  · exact ex_1_271 hge
  · exact ex_1_272 hge
  · exact ex_1_273 hge
  · exact ex_1_274 hge
  · exact ex_1_275 hge
private theorem blk_1_276_295 (b : ℕ) (hlo : 276 ≤ b) (hhi : b ≤ 295) (hge : 256 ≤ b) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * b + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := by
  interval_cases b
  · exact ex_1_276 hge
  · exact ex_1_277 hge
  · exact ex_1_278 hge
  · exact ex_1_279 hge
  · exact ex_1_280 hge
  · exact ex_1_281 hge
  · exact ex_1_282 hge
  · exact ex_1_283 hge
  · exact ex_1_284 hge
  · exact ex_1_285 hge
  · exact ex_1_286 hge
  · exact ex_1_287 hge
  · exact ex_1_288 hge
  · exact ex_1_289 hge
  · exact ex_1_290 hge
  · exact ex_1_291 hge
  · exact ex_1_292 hge
  · exact ex_1_293 hge
  · exact ex_1_294 hge
  · exact ex_1_295 hge
private theorem blk_1_296_315 (b : ℕ) (hlo : 296 ≤ b) (hhi : b ≤ 315) (hge : 256 ≤ b) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * b + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := by
  interval_cases b
  · exact ex_1_296 hge
  · exact ex_1_297 hge
  · exact ex_1_298 hge
  · exact ex_1_299 hge
  · exact ex_1_300 hge
  · exact ex_1_301 hge
  · exact ex_1_302 hge
  · exact ex_1_303 hge
  · exact ex_1_304 hge
  · exact ex_1_305 hge
  · exact ex_1_306 hge
  · exact ex_1_307 hge
  · exact ex_1_308 hge
  · exact ex_1_309 hge
  · exact ex_1_310 hge
  · exact ex_1_311 hge
  · exact ex_1_312 hge
  · exact ex_1_313 hge
  · exact ex_1_314 hge
  · exact ex_1_315 hge
private theorem blk_1_316_335 (b : ℕ) (hlo : 316 ≤ b) (hhi : b ≤ 335) (hge : 256 ≤ b) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * b + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := by
  interval_cases b
  · exact ex_1_316 hge
  · exact ex_1_317 hge
  · exact ex_1_318 hge
  · exact ex_1_319 hge
  · exact ex_1_320 hge
  · exact ex_1_321 hge
  · exact ex_1_322 hge
  · exact ex_1_323 hge
  · exact ex_1_324 hge
  · exact ex_1_325 hge
  · exact ex_1_326 hge
  · exact ex_1_327 hge
  · exact ex_1_328 hge
  · exact ex_1_329 hge
  · exact ex_1_330 hge
  · exact ex_1_331 hge
  · exact ex_1_332 hge
  · exact ex_1_333 hge
  · exact ex_1_334 hge
  · exact ex_1_335 hge
private theorem blk_1_336_355 (b : ℕ) (hlo : 336 ≤ b) (hhi : b ≤ 355) (hge : 256 ≤ b) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * b + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := by
  interval_cases b
  · exact ex_1_336 hge
  · exact ex_1_337 hge
  · exact ex_1_338 hge
  · exact ex_1_339 hge
  · exact ex_1_340 hge
  · exact ex_1_341 hge
  · exact ex_1_342 hge
  · exact ex_1_343 hge
  · exact ex_1_344 hge
  · exact ex_1_345 hge
  · exact ex_1_346 hge
  · exact ex_1_347 hge
  · exact ex_1_348 hge
  · exact ex_1_349 hge
  · exact ex_1_350 hge
  · exact ex_1_351 hge
  · exact ex_1_352 hge
  · exact ex_1_353 hge
  · exact ex_1_354 hge
  · exact ex_1_355 hge
private theorem blk_1_356_375 (b : ℕ) (hlo : 356 ≤ b) (hhi : b ≤ 375) (hge : 256 ≤ b) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * b + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := by
  interval_cases b
  · exact ex_1_356 hge
  · exact ex_1_357 hge
  · exact ex_1_358 hge
  · exact ex_1_359 hge
  · exact ex_1_360 hge
  · exact ex_1_361 hge
  · exact ex_1_362 hge
  · exact ex_1_363 hge
  · exact ex_1_364 hge
  · exact ex_1_365 hge
  · exact ex_1_366 hge
  · exact ex_1_367 hge
  · exact ex_1_368 hge
  · exact ex_1_369 hge
  · exact ex_1_370 hge
  · exact ex_1_371 hge
  · exact ex_1_372 hge
  · exact ex_1_373 hge
  · exact ex_1_374 hge
  · exact ex_1_375 hge
private theorem blk_1_376_395 (b : ℕ) (hlo : 376 ≤ b) (hhi : b ≤ 395) (hge : 256 ≤ b) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * b + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := by
  interval_cases b
  · exact ex_1_376 hge
  · exact ex_1_377 hge
  · exact ex_1_378 hge
  · exact ex_1_379 hge
  · exact ex_1_380 hge
  · exact ex_1_381 hge
  · exact ex_1_382 hge
  · exact ex_1_383 hge
  · exact ex_1_384 hge
  · exact ex_1_385 hge
  · exact ex_1_386 hge
  · exact ex_1_387 hge
  · exact ex_1_388 hge
  · exact ex_1_389 hge
  · exact ex_1_390 hge
  · exact ex_1_391 hge
  · exact ex_1_392 hge
  · exact ex_1_393 hge
  · exact ex_1_394 hge
  · exact ex_1_395 hge
private theorem blk_1_396_405 (b : ℕ) (hlo : 396 ≤ b) (hhi : b ≤ 405) (hge : 256 ≤ b) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * b + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := by
  interval_cases b
  · exact ex_1_396 hge
  · exact ex_1_397 hge
  · exact ex_1_398 hge
  · exact ex_1_399 hge
  · exact ex_1_400 hge
  · exact ex_1_401 hge
  · exact ex_1_402 hge
  · exact ex_1_403 hge
  · exact ex_1_404 hge
  · exact ex_1_405 hge
private theorem rng_1 (b : ℕ) (hlo : 256 ≤ b) (hN : b ≤ 405) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * b + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := by
  rcases Nat.lt_or_ge b 276 with h276 | h276
  · exact blk_1_256_275 b hlo (Nat.lt_succ_iff.mp h276) hlo
  rcases Nat.lt_or_ge b 296 with h296 | h296
  · exact blk_1_276_295 b h276 (Nat.lt_succ_iff.mp h296) hlo
  rcases Nat.lt_or_ge b 316 with h316 | h316
  · exact blk_1_296_315 b h296 (Nat.lt_succ_iff.mp h316) hlo
  rcases Nat.lt_or_ge b 336 with h336 | h336
  · exact blk_1_316_335 b h316 (Nat.lt_succ_iff.mp h336) hlo
  rcases Nat.lt_or_ge b 356 with h356 | h356
  · exact blk_1_336_355 b h336 (Nat.lt_succ_iff.mp h356) hlo
  rcases Nat.lt_or_ge b 376 with h376 | h376
  · exact blk_1_356_375 b h356 (Nat.lt_succ_iff.mp h376) hlo
  rcases Nat.lt_or_ge b 396 with h396 | h396
  · exact blk_1_376_395 b h376 (Nat.lt_succ_iff.mp h396) hlo
  exact blk_1_396_405 b h396 hN hlo

private theorem ex_2_256 (hlo : 256 ≤ 256) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 256 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 20, 43, by decide, by decide, by decide⟩
private theorem ex_2_257 (hlo : 256 ≤ 257) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 257 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 8, 45, by decide, by decide, by decide⟩
private theorem ex_2_258 (hlo : 256 ≤ 258) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 258 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨8, 8, 45, by decide, by decide, by decide⟩
private theorem ex_2_259 (hlo : 256 ≤ 259) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 259 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 10, 45, by decide, by decide, by decide⟩
private theorem ex_2_260 (hlo : 256 ≤ 260) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 260 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨8, 28, 41, by decide, by decide, by decide⟩
private theorem ex_2_261 (hlo : 256 ≤ 261) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 261 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 22, 43, by decide, by decide, by decide⟩
private theorem ex_2_262 (hlo : 256 ≤ 262) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 262 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 12, 45, by decide, by decide, by decide⟩
private theorem ex_2_263 (hlo : 256 ≤ 263) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 263 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨8, 12, 45, by decide, by decide, by decide⟩
private theorem ex_2_264 (hlo : 256 ≤ 264) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 264 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨20, 20, 43, by decide, by decide, by decide⟩
private theorem ex_2_265 (hlo : 256 ≤ 265) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 265 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 14, 45, by decide, by decide, by decide⟩
private theorem ex_2_266 (hlo : 256 ≤ 266) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 266 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨26, 26, 41, by decide, by decide, by decide⟩
private theorem ex_2_267 (hlo : 256 ≤ 267) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 267 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 24, 43, by decide, by decide, by decide⟩
private theorem ex_2_268 (hlo : 256 ≤ 268) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 268 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨8, 24, 43, by decide, by decide, by decide⟩
private theorem ex_2_269 (hlo : 256 ≤ 269) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 269 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨14, 14, 45, by decide, by decide, by decide⟩
private theorem ex_2_270 (hlo : 256 ≤ 270) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 270 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨8, 16, 45, by decide, by decide, by decide⟩
private theorem ex_2_271 (hlo : 256 ≤ 271) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 271 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 36, 39, by decide, by decide, by decide⟩
private theorem ex_2_272 (hlo : 256 ≤ 272) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 272 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨8, 36, 39, by decide, by decide, by decide⟩
private theorem ex_2_273 (hlo : 256 ≤ 273) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 273 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 18, 45, by decide, by decide, by decide⟩
private theorem ex_2_274 (hlo : 256 ≤ 274) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 274 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 32, 41, by decide, by decide, by decide⟩
private theorem ex_2_275 (hlo : 256 ≤ 275) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 275 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨20, 24, 43, by decide, by decide, by decide⟩
private theorem ex_2_276 (hlo : 256 ≤ 276) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 276 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 2, 47, by decide, by decide, by decide⟩
private theorem ex_2_277 (hlo : 256 ≤ 277) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 277 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 4, 47, by decide, by decide, by decide⟩
private theorem ex_2_278 (hlo : 256 ≤ 278) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 278 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 6, 47, by decide, by decide, by decide⟩
private theorem ex_2_279 (hlo : 256 ≤ 279) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 279 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨8, 20, 45, by decide, by decide, by decide⟩
private theorem ex_2_280 (hlo : 256 ≤ 280) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 280 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 8, 47, by decide, by decide, by decide⟩
private theorem ex_2_281 (hlo : 256 ≤ 281) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 281 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨8, 8, 47, by decide, by decide, by decide⟩
private theorem ex_2_282 (hlo : 256 ≤ 282) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 282 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 10, 47, by decide, by decide, by decide⟩
private theorem ex_2_283 (hlo : 256 ≤ 283) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 283 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 22, 45, by decide, by decide, by decide⟩
private theorem ex_2_284 (hlo : 256 ≤ 284) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 284 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨14, 38, 39, by decide, by decide, by decide⟩
private theorem ex_2_285 (hlo : 256 ≤ 285) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 285 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 12, 47, by decide, by decide, by decide⟩
private theorem ex_2_286 (hlo : 256 ≤ 286) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 286 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨8, 12, 47, by decide, by decide, by decide⟩
private theorem ex_2_287 (hlo : 256 ≤ 287) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 287 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨14, 22, 45, by decide, by decide, by decide⟩
private theorem ex_2_288 (hlo : 256 ≤ 288) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 288 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 14, 47, by decide, by decide, by decide⟩
private theorem ex_2_289 (hlo : 256 ≤ 289) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 289 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 24, 45, by decide, by decide, by decide⟩
private theorem ex_2_290 (hlo : 256 ≤ 290) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 290 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨8, 24, 45, by decide, by decide, by decide⟩
private theorem ex_2_291 (hlo : 256 ≤ 291) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 291 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨14, 30, 43, by decide, by decide, by decide⟩
private theorem ex_2_292 (hlo : 256 ≤ 292) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 292 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨14, 14, 47, by decide, by decide, by decide⟩
private theorem ex_2_293 (hlo : 256 ≤ 293) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 293 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨8, 16, 47, by decide, by decide, by decide⟩
private theorem ex_2_294 (hlo : 256 ≤ 294) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 294 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨26, 38, 39, by decide, by decide, by decide⟩
private theorem ex_2_295 (hlo : 256 ≤ 295) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 295 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 26, 45, by decide, by decide, by decide⟩
private theorem ex_2_296 (hlo : 256 ≤ 296) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 296 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 18, 47, by decide, by decide, by decide⟩
private theorem ex_2_297 (hlo : 256 ≤ 297) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 297 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨20, 24, 45, by decide, by decide, by decide⟩
private theorem ex_2_298 (hlo : 256 ≤ 298) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 298 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨20, 40, 39, by decide, by decide, by decide⟩
private theorem ex_2_299 (hlo : 256 ≤ 299) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 299 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨14, 26, 45, by decide, by decide, by decide⟩
private theorem ex_2_300 (hlo : 256 ≤ 300) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 300 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 2, 49, by decide, by decide, by decide⟩
private theorem ex_2_301 (hlo : 256 ≤ 301) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 301 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 4, 49, by decide, by decide, by decide⟩
private theorem ex_2_302 (hlo : 256 ≤ 302) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 302 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 6, 49, by decide, by decide, by decide⟩
private theorem ex_2_303 (hlo : 256 ≤ 303) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 303 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨8, 28, 45, by decide, by decide, by decide⟩
private theorem ex_2_304 (hlo : 256 ≤ 304) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 304 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 8, 49, by decide, by decide, by decide⟩
private theorem ex_2_305 (hlo : 256 ≤ 305) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 305 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨8, 8, 49, by decide, by decide, by decide⟩
private theorem ex_2_306 (hlo : 256 ≤ 306) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 306 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 10, 49, by decide, by decide, by decide⟩
private theorem ex_2_307 (hlo : 256 ≤ 307) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 307 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨14, 34, 43, by decide, by decide, by decide⟩
private theorem ex_2_308 (hlo : 256 ≤ 308) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 308 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨32, 56, 27, by decide, by decide, by decide⟩
private theorem ex_2_309 (hlo : 256 ≤ 309) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 309 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 12, 49, by decide, by decide, by decide⟩
private theorem ex_2_310 (hlo : 256 ≤ 310) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 310 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨8, 12, 49, by decide, by decide, by decide⟩
private theorem ex_2_311 (hlo : 256 ≤ 311) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 311 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨32, 40, 39, by decide, by decide, by decide⟩
private theorem ex_2_312 (hlo : 256 ≤ 312) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 312 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 14, 49, by decide, by decide, by decide⟩
private theorem ex_2_313 (hlo : 256 ≤ 313) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 313 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨8, 24, 47, by decide, by decide, by decide⟩
private theorem ex_2_314 (hlo : 256 ≤ 314) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 314 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨26, 38, 41, by decide, by decide, by decide⟩
private theorem ex_2_315 (hlo : 256 ≤ 315) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 315 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨38, 46, 35, by decide, by decide, by decide⟩
private theorem ex_2_316 (hlo : 256 ≤ 316) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 316 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨14, 14, 49, by decide, by decide, by decide⟩
private theorem ex_2_317 (hlo : 256 ≤ 317) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 317 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨8, 16, 49, by decide, by decide, by decide⟩
private theorem ex_2_318 (hlo : 256 ≤ 318) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 318 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 26, 47, by decide, by decide, by decide⟩
private theorem ex_2_319 (hlo : 256 ≤ 319) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 319 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨20, 44, 39, by decide, by decide, by decide⟩
private theorem ex_2_320 (hlo : 256 ≤ 320) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 320 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 18, 49, by decide, by decide, by decide⟩
private theorem ex_2_321 (hlo : 256 ≤ 321) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 321 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 38, 43, by decide, by decide, by decide⟩
private theorem ex_2_322 (hlo : 256 ≤ 322) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 322 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨14, 26, 47, by decide, by decide, by decide⟩
private theorem ex_2_323 (hlo : 256 ≤ 323) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 323 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨26, 30, 45, by decide, by decide, by decide⟩
private theorem ex_2_324 (hlo : 256 ≤ 324) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 324 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨14, 18, 49, by decide, by decide, by decide⟩
private theorem ex_2_325 (hlo : 256 ≤ 325) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 325 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 2, 51, by decide, by decide, by decide⟩
private theorem ex_2_326 (hlo : 256 ≤ 326) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 326 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 4, 51, by decide, by decide, by decide⟩
private theorem ex_2_327 (hlo : 256 ≤ 327) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 327 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 6, 51, by decide, by decide, by decide⟩
private theorem ex_2_328 (hlo : 256 ≤ 328) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 328 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨50, 50, 31, by decide, by decide, by decide⟩
private theorem ex_2_329 (hlo : 256 ≤ 329) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 329 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 8, 51, by decide, by decide, by decide⟩
private theorem ex_2_330 (hlo : 256 ≤ 330) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 330 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨8, 8, 51, by decide, by decide, by decide⟩
private theorem ex_2_331 (hlo : 256 ≤ 331) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 331 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 10, 51, by decide, by decide, by decide⟩
private theorem ex_2_332 (hlo : 256 ≤ 332) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 332 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨26, 26, 47, by decide, by decide, by decide⟩
private theorem ex_2_333 (hlo : 256 ≤ 333) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 333 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨20, 20, 49, by decide, by decide, by decide⟩
private theorem ex_2_334 (hlo : 256 ≤ 334) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 334 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 12, 51, by decide, by decide, by decide⟩
private theorem ex_2_335 (hlo : 256 ≤ 335) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 335 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨8, 12, 51, by decide, by decide, by decide⟩
private theorem ex_2_336 (hlo : 256 ≤ 336) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 336 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 24, 49, by decide, by decide, by decide⟩
private theorem ex_2_337 (hlo : 256 ≤ 337) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 337 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 14, 51, by decide, by decide, by decide⟩
private theorem ex_2_338 (hlo : 256 ≤ 338) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 338 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨32, 32, 45, by decide, by decide, by decide⟩
private theorem ex_2_339 (hlo : 256 ≤ 339) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 339 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨26, 34, 45, by decide, by decide, by decide⟩
private theorem ex_2_340 (hlo : 256 ≤ 340) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 340 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 32, 47, by decide, by decide, by decide⟩
private theorem ex_2_341 (hlo : 256 ≤ 341) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 341 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨14, 14, 51, by decide, by decide, by decide⟩
private theorem ex_2_342 (hlo : 256 ≤ 342) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 342 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨8, 16, 51, by decide, by decide, by decide⟩
private theorem ex_2_343 (hlo : 256 ≤ 343) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 343 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 38, 45, by decide, by decide, by decide⟩
private theorem ex_2_344 (hlo : 256 ≤ 344) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 344 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨20, 24, 49, by decide, by decide, by decide⟩
private theorem ex_2_345 (hlo : 256 ≤ 345) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 345 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 18, 51, by decide, by decide, by decide⟩
private theorem ex_2_346 (hlo : 256 ≤ 346) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 346 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨14, 26, 49, by decide, by decide, by decide⟩
private theorem ex_2_347 (hlo : 256 ≤ 347) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 347 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨14, 38, 45, by decide, by decide, by decide⟩
private theorem ex_2_348 (hlo : 256 ≤ 348) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 348 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨20, 32, 47, by decide, by decide, by decide⟩
private theorem ex_2_349 (hlo : 256 ≤ 349) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 349 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨14, 18, 51, by decide, by decide, by decide⟩
private theorem ex_2_350 (hlo : 256 ≤ 350) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 350 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 20, 51, by decide, by decide, by decide⟩
private theorem ex_2_351 (hlo : 256 ≤ 351) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 351 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 2, 53, by decide, by decide, by decide⟩
private theorem ex_2_352 (hlo : 256 ≤ 352) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 352 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 4, 53, by decide, by decide, by decide⟩
private theorem ex_2_353 (hlo : 256 ≤ 353) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 353 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 6, 53, by decide, by decide, by decide⟩
private theorem ex_2_354 (hlo : 256 ≤ 354) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 354 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨8, 40, 45, by decide, by decide, by decide⟩
private theorem ex_2_355 (hlo : 256 ≤ 355) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 355 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 8, 53, by decide, by decide, by decide⟩
private theorem ex_2_356 (hlo : 256 ≤ 356) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 356 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨8, 8, 53, by decide, by decide, by decide⟩
private theorem ex_2_357 (hlo : 256 ≤ 357) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 357 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 10, 53, by decide, by decide, by decide⟩
private theorem ex_2_358 (hlo : 256 ≤ 358) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 358 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨20, 20, 51, by decide, by decide, by decide⟩
private theorem ex_2_359 (hlo : 256 ≤ 359) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 359 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨14, 22, 51, by decide, by decide, by decide⟩
private theorem ex_2_360 (hlo : 256 ≤ 360) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 360 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 12, 53, by decide, by decide, by decide⟩
private theorem ex_2_361 (hlo : 256 ≤ 361) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 361 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨8, 12, 53, by decide, by decide, by decide⟩
private theorem ex_2_362 (hlo : 256 ≤ 362) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 362 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨8, 24, 51, by decide, by decide, by decide⟩
private theorem ex_2_363 (hlo : 256 ≤ 363) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 363 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 14, 53, by decide, by decide, by decide⟩
private theorem ex_2_364 (hlo : 256 ≤ 364) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 364 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 32, 49, by decide, by decide, by decide⟩
private theorem ex_2_365 (hlo : 256 ≤ 365) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 365 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨8, 32, 49, by decide, by decide, by decide⟩
private theorem ex_2_366 (hlo : 256 ≤ 366) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 366 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 38, 47, by decide, by decide, by decide⟩
private theorem ex_2_367 (hlo : 256 ≤ 367) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 367 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨14, 14, 53, by decide, by decide, by decide⟩
private theorem ex_2_368 (hlo : 256 ≤ 368) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 368 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨8, 16, 53, by decide, by decide, by decide⟩
private theorem ex_2_369 (hlo : 256 ≤ 369) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 369 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨20, 24, 51, by decide, by decide, by decide⟩
private theorem ex_2_370 (hlo : 256 ≤ 370) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 370 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨26, 30, 49, by decide, by decide, by decide⟩
private theorem ex_2_371 (hlo : 256 ≤ 371) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 371 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 18, 53, by decide, by decide, by decide⟩
private theorem ex_2_372 (hlo : 256 ≤ 372) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 372 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨20, 32, 49, by decide, by decide, by decide⟩
private theorem ex_2_373 (hlo : 256 ≤ 373) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 373 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨38, 38, 45, by decide, by decide, by decide⟩
private theorem ex_2_374 (hlo : 256 ≤ 374) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 374 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 28, 51, by decide, by decide, by decide⟩
private theorem ex_2_375 (hlo : 256 ≤ 375) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 375 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨14, 18, 53, by decide, by decide, by decide⟩
private theorem ex_2_376 (hlo : 256 ≤ 376) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 376 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 20, 53, by decide, by decide, by decide⟩
private theorem ex_2_377 (hlo : 256 ≤ 377) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 377 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨8, 20, 53, by decide, by decide, by decide⟩
private theorem ex_2_378 (hlo : 256 ≤ 378) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 378 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 2, 55, by decide, by decide, by decide⟩
private theorem ex_2_379 (hlo : 256 ≤ 379) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 379 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 4, 55, by decide, by decide, by decide⟩
private theorem ex_2_380 (hlo : 256 ≤ 380) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 380 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 6, 55, by decide, by decide, by decide⟩
private theorem ex_2_381 (hlo : 256 ≤ 381) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 381 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 22, 53, by decide, by decide, by decide⟩
private theorem ex_2_382 (hlo : 256 ≤ 382) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 382 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 8, 55, by decide, by decide, by decide⟩
private theorem ex_2_383 (hlo : 256 ≤ 383) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 383 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨8, 8, 55, by decide, by decide, by decide⟩
private theorem ex_2_384 (hlo : 256 ≤ 384) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 384 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 10, 55, by decide, by decide, by decide⟩
private theorem ex_2_385 (hlo : 256 ≤ 385) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 385 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨14, 22, 53, by decide, by decide, by decide⟩
private theorem ex_2_386 (hlo : 256 ≤ 386) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 386 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨26, 34, 49, by decide, by decide, by decide⟩
private theorem ex_2_387 (hlo : 256 ≤ 387) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 387 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 12, 55, by decide, by decide, by decide⟩
private theorem ex_2_388 (hlo : 256 ≤ 388) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 388 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨8, 12, 55, by decide, by decide, by decide⟩
private theorem ex_2_389 (hlo : 256 ≤ 389) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 389 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 32, 51, by decide, by decide, by decide⟩
private theorem ex_2_390 (hlo : 256 ≤ 390) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 390 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 14, 55, by decide, by decide, by decide⟩
private theorem ex_2_391 (hlo : 256 ≤ 391) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 391 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨14, 50, 43, by decide, by decide, by decide⟩
private theorem ex_2_392 (hlo : 256 ≤ 392) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 392 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨44, 44, 43, by decide, by decide, by decide⟩
private theorem ex_2_393 (hlo : 256 ≤ 393) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 393 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 26, 53, by decide, by decide, by decide⟩
private theorem ex_2_394 (hlo : 256 ≤ 394) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 394 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨14, 14, 55, by decide, by decide, by decide⟩
private theorem ex_2_395 (hlo : 256 ≤ 395) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 395 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨8, 16, 55, by decide, by decide, by decide⟩
private theorem ex_2_396 (hlo : 256 ≤ 396) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 396 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨38, 38, 47, by decide, by decide, by decide⟩
private theorem ex_2_397 (hlo : 256 ≤ 397) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 397 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨14, 26, 53, by decide, by decide, by decide⟩
private theorem ex_2_398 (hlo : 256 ≤ 398) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 398 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 18, 55, by decide, by decide, by decide⟩
private theorem ex_2_399 (hlo : 256 ≤ 399) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 399 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨26, 46, 45, by decide, by decide, by decide⟩
private theorem ex_2_400 (hlo : 256 ≤ 400) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 400 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 28, 53, by decide, by decide, by decide⟩
private theorem ex_2_401 (hlo : 256 ≤ 401) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 401 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨8, 28, 53, by decide, by decide, by decide⟩
private theorem ex_2_402 (hlo : 256 ≤ 402) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 402 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨14, 18, 55, by decide, by decide, by decide⟩
private theorem ex_2_403 (hlo : 256 ≤ 403) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 403 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 20, 55, by decide, by decide, by decide⟩
private theorem ex_2_404 (hlo : 256 ≤ 404) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 404 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨8, 20, 55, by decide, by decide, by decide⟩
private theorem ex_2_405 (hlo : 256 ≤ 405) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 405 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨20, 44, 47, by decide, by decide, by decide⟩
private theorem blk_2_256_275 (b : ℕ) (hlo : 256 ≤ b) (hhi : b ≤ 275) (hge : 256 ≤ b) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * b + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := by
  interval_cases b
  · exact ex_2_256 hge
  · exact ex_2_257 hge
  · exact ex_2_258 hge
  · exact ex_2_259 hge
  · exact ex_2_260 hge
  · exact ex_2_261 hge
  · exact ex_2_262 hge
  · exact ex_2_263 hge
  · exact ex_2_264 hge
  · exact ex_2_265 hge
  · exact ex_2_266 hge
  · exact ex_2_267 hge
  · exact ex_2_268 hge
  · exact ex_2_269 hge
  · exact ex_2_270 hge
  · exact ex_2_271 hge
  · exact ex_2_272 hge
  · exact ex_2_273 hge
  · exact ex_2_274 hge
  · exact ex_2_275 hge
private theorem blk_2_276_295 (b : ℕ) (hlo : 276 ≤ b) (hhi : b ≤ 295) (hge : 256 ≤ b) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * b + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := by
  interval_cases b
  · exact ex_2_276 hge
  · exact ex_2_277 hge
  · exact ex_2_278 hge
  · exact ex_2_279 hge
  · exact ex_2_280 hge
  · exact ex_2_281 hge
  · exact ex_2_282 hge
  · exact ex_2_283 hge
  · exact ex_2_284 hge
  · exact ex_2_285 hge
  · exact ex_2_286 hge
  · exact ex_2_287 hge
  · exact ex_2_288 hge
  · exact ex_2_289 hge
  · exact ex_2_290 hge
  · exact ex_2_291 hge
  · exact ex_2_292 hge
  · exact ex_2_293 hge
  · exact ex_2_294 hge
  · exact ex_2_295 hge
private theorem blk_2_296_315 (b : ℕ) (hlo : 296 ≤ b) (hhi : b ≤ 315) (hge : 256 ≤ b) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * b + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := by
  interval_cases b
  · exact ex_2_296 hge
  · exact ex_2_297 hge
  · exact ex_2_298 hge
  · exact ex_2_299 hge
  · exact ex_2_300 hge
  · exact ex_2_301 hge
  · exact ex_2_302 hge
  · exact ex_2_303 hge
  · exact ex_2_304 hge
  · exact ex_2_305 hge
  · exact ex_2_306 hge
  · exact ex_2_307 hge
  · exact ex_2_308 hge
  · exact ex_2_309 hge
  · exact ex_2_310 hge
  · exact ex_2_311 hge
  · exact ex_2_312 hge
  · exact ex_2_313 hge
  · exact ex_2_314 hge
  · exact ex_2_315 hge
private theorem blk_2_316_335 (b : ℕ) (hlo : 316 ≤ b) (hhi : b ≤ 335) (hge : 256 ≤ b) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * b + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := by
  interval_cases b
  · exact ex_2_316 hge
  · exact ex_2_317 hge
  · exact ex_2_318 hge
  · exact ex_2_319 hge
  · exact ex_2_320 hge
  · exact ex_2_321 hge
  · exact ex_2_322 hge
  · exact ex_2_323 hge
  · exact ex_2_324 hge
  · exact ex_2_325 hge
  · exact ex_2_326 hge
  · exact ex_2_327 hge
  · exact ex_2_328 hge
  · exact ex_2_329 hge
  · exact ex_2_330 hge
  · exact ex_2_331 hge
  · exact ex_2_332 hge
  · exact ex_2_333 hge
  · exact ex_2_334 hge
  · exact ex_2_335 hge
private theorem blk_2_336_355 (b : ℕ) (hlo : 336 ≤ b) (hhi : b ≤ 355) (hge : 256 ≤ b) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * b + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := by
  interval_cases b
  · exact ex_2_336 hge
  · exact ex_2_337 hge
  · exact ex_2_338 hge
  · exact ex_2_339 hge
  · exact ex_2_340 hge
  · exact ex_2_341 hge
  · exact ex_2_342 hge
  · exact ex_2_343 hge
  · exact ex_2_344 hge
  · exact ex_2_345 hge
  · exact ex_2_346 hge
  · exact ex_2_347 hge
  · exact ex_2_348 hge
  · exact ex_2_349 hge
  · exact ex_2_350 hge
  · exact ex_2_351 hge
  · exact ex_2_352 hge
  · exact ex_2_353 hge
  · exact ex_2_354 hge
  · exact ex_2_355 hge
private theorem blk_2_356_375 (b : ℕ) (hlo : 356 ≤ b) (hhi : b ≤ 375) (hge : 256 ≤ b) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * b + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := by
  interval_cases b
  · exact ex_2_356 hge
  · exact ex_2_357 hge
  · exact ex_2_358 hge
  · exact ex_2_359 hge
  · exact ex_2_360 hge
  · exact ex_2_361 hge
  · exact ex_2_362 hge
  · exact ex_2_363 hge
  · exact ex_2_364 hge
  · exact ex_2_365 hge
  · exact ex_2_366 hge
  · exact ex_2_367 hge
  · exact ex_2_368 hge
  · exact ex_2_369 hge
  · exact ex_2_370 hge
  · exact ex_2_371 hge
  · exact ex_2_372 hge
  · exact ex_2_373 hge
  · exact ex_2_374 hge
  · exact ex_2_375 hge
private theorem blk_2_376_395 (b : ℕ) (hlo : 376 ≤ b) (hhi : b ≤ 395) (hge : 256 ≤ b) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * b + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := by
  interval_cases b
  · exact ex_2_376 hge
  · exact ex_2_377 hge
  · exact ex_2_378 hge
  · exact ex_2_379 hge
  · exact ex_2_380 hge
  · exact ex_2_381 hge
  · exact ex_2_382 hge
  · exact ex_2_383 hge
  · exact ex_2_384 hge
  · exact ex_2_385 hge
  · exact ex_2_386 hge
  · exact ex_2_387 hge
  · exact ex_2_388 hge
  · exact ex_2_389 hge
  · exact ex_2_390 hge
  · exact ex_2_391 hge
  · exact ex_2_392 hge
  · exact ex_2_393 hge
  · exact ex_2_394 hge
  · exact ex_2_395 hge
private theorem blk_2_396_405 (b : ℕ) (hlo : 396 ≤ b) (hhi : b ≤ 405) (hge : 256 ≤ b) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * b + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := by
  interval_cases b
  · exact ex_2_396 hge
  · exact ex_2_397 hge
  · exact ex_2_398 hge
  · exact ex_2_399 hge
  · exact ex_2_400 hge
  · exact ex_2_401 hge
  · exact ex_2_402 hge
  · exact ex_2_403 hge
  · exact ex_2_404 hge
  · exact ex_2_405 hge
private theorem rng_2 (b : ℕ) (hlo : 256 ≤ b) (hN : b ≤ 405) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * b + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := by
  rcases Nat.lt_or_ge b 276 with h276 | h276
  · exact blk_2_256_275 b hlo (Nat.lt_succ_iff.mp h276) hlo
  rcases Nat.lt_or_ge b 296 with h296 | h296
  · exact blk_2_276_295 b h276 (Nat.lt_succ_iff.mp h296) hlo
  rcases Nat.lt_or_ge b 316 with h316 | h316
  · exact blk_2_296_315 b h296 (Nat.lt_succ_iff.mp h316) hlo
  rcases Nat.lt_or_ge b 336 with h336 | h336
  · exact blk_2_316_335 b h316 (Nat.lt_succ_iff.mp h336) hlo
  rcases Nat.lt_or_ge b 356 with h356 | h356
  · exact blk_2_336_355 b h336 (Nat.lt_succ_iff.mp h356) hlo
  rcases Nat.lt_or_ge b 376 with h376 | h376
  · exact blk_2_356_375 b h356 (Nat.lt_succ_iff.mp h376) hlo
  rcases Nat.lt_or_ge b 396 with h396 | h396
  · exact blk_2_376_395 b h376 (Nat.lt_succ_iff.mp h396) hlo
  exact blk_2_396_405 b h396 hN hlo

def H1 : Prop :=
  ∀ b : ℕ, 256 ≤ b → b ≤ 405 → ∀ a : ℕ, a < 3 →
    let n := if a = 1 then 4 * (8 * b + 5) else 8 * b + 5
    let s : ℕ := if a = 2 then 2 else 1
    ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * s ^ 2 = 6 * n ∧ A ≤ B ∧ (A % 3 = s % 3 ∨ A ≤ 2 * s)

def H2 : Prop :=
  ∀ b : ℕ, 405 < b → ∀ a : ℕ, a < 3 →
    let n := if a = 1 then 4 * (8 * b + 5) else 8 * b + 5
    let s : ℕ := if a = 2 then 2 else 1
    ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * s ^ 2 = 6 * n ∧ A ≤ B ∧ (A % 3 = s % 3 ∨ A ≤ 2 * s)

theorem H1_holds : H1 := by
  intro b hlo hN a ha
  interval_cases a
  · refine Eq.mpr ?_ (rng_0 b hlo hN); dsimp only; norm_num; try ring_nf
  · refine Eq.mpr ?_ (rng_1 b hlo hN); dsimp only; norm_num; try ring_nf
  · refine Eq.mpr ?_ (rng_2 b hlo hN); dsimp only; norm_num; try ring_nf

theorem main : H1 → H2 → OMA.R_oeis_a273432_R1_H4_R1.H1 := by
  intro h1 h2 b hb a ha
  rcases Nat.lt_or_ge 405 b with h | h
  · exact h2 b h a ha
  · exact h1 b hb h a ha

end OMA.R_oeis_a273432_R1_H4_R1_H1_R1
