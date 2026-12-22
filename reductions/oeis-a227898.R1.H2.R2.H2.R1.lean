import OMAReductions.R_oeis_a227898_R1_H2_R2
import Mathlib

/-
  The H2 claim of oeis-a227898.R1.H2.R2 for every m with 302 ≤ m ≤ 451, by explicit witnesses.
  The leftover is every m > 451.
-/

namespace OMA.R_oeis_a227898_R1_H2_R2_H2_R1

private theorem exists_302 : ∃ a b : ℕ, ((a + b = 302 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 302 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 302 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 302 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨2, 300, Or.inl ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_303 : ∃ a b : ℕ, ((a + b = 303 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 303 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 303 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 303 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨12, 291, Or.inl ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_304 : ∃ a b : ℕ, ((a + b = 304 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 304 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 304 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 304 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨4, 300, Or.inl ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_305 : ∃ a b : ℕ, ((a + b = 305 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 305 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 305 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 305 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨13, 291, Or.inr ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_306 : ∃ a b : ℕ, ((a + b = 306 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 306 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 306 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 306 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨20, 286, Or.inl ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_307 : ∃ a b : ℕ, ((a + b = 307 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 307 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 307 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 307 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨20, 287, Or.inl ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_308 : ∃ a b : ℕ, ((a + b = 308 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 308 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 308 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 308 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨2, 306, Or.inl ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_309 : ∃ a b : ℕ, ((a + b = 309 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 309 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 309 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 309 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨1, 307, Or.inr ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_310 : ∃ a b : ℕ, ((a + b = 310 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 310 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 310 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 310 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨5, 304, Or.inr ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_311 : ∃ a b : ℕ, ((a + b = 311 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 311 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 311 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 311 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨13, 297, Or.inr ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_312 : ∃ a b : ℕ, ((a + b = 312 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 312 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 312 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 312 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨4, 308, Or.inl ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_313 : ∃ a b : ℕ, ((a + b = 313 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 313 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 313 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 313 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨13, 299, Or.inr ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_314 : ∃ a b : ℕ, ((a + b = 314 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 314 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 314 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 314 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨10, 304, Or.inl ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_315 : ∃ a b : ℕ, ((a + b = 315 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 315 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 315 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 315 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨1, 313, Or.inr ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_316 : ∃ a b : ℕ, ((a + b = 316 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 316 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 316 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 316 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨2, 314, Or.inl ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_317 : ∃ a b : ℕ, ((a + b = 317 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 317 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 317 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 317 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨3, 313, Or.inr ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_318 : ∃ a b : ℕ, ((a + b = 318 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 318 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 318 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 318 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨2, 316, Or.inl ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_319 : ∃ a b : ℕ, ((a + b = 319 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 319 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 319 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 319 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨7, 311, Or.inr ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_320 : ∃ a b : ℕ, ((a + b = 320 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 320 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 320 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 320 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨1, 318, Or.inr ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_321 : ∃ a b : ℕ, ((a + b = 321 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 321 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 321 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 321 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨3, 317, Or.inr ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_322 : ∃ a b : ℕ, ((a + b = 322 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 322 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 322 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 322 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨1, 320, Or.inr ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_323 : ∃ a b : ℕ, ((a + b = 323 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 323 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 323 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 323 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨3, 319, Or.inr ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_324 : ∃ a b : ℕ, ((a + b = 324 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 324 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 324 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 324 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨13, 310, Or.inr ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_325 : ∃ a b : ℕ, ((a + b = 325 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 325 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 325 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 325 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨12, 313, Or.inl ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_326 : ∃ a b : ℕ, ((a + b = 326 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 326 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 326 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 326 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨5, 320, Or.inr ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_327 : ∃ a b : ℕ, ((a + b = 327 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 327 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 327 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 327 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨1, 325, Or.inr ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_328 : ∃ a b : ℕ, ((a + b = 328 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 328 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 328 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 328 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨10, 318, Or.inl ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_329 : ∃ a b : ℕ, ((a + b = 329 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 329 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 329 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 329 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨2, 327, Or.inl ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_330 : ∃ a b : ℕ, ((a + b = 330 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 330 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 330 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 330 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨1, 328, Or.inr ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_331 : ∃ a b : ℕ, ((a + b = 331 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 331 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 331 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 331 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨13, 317, Or.inr ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_332 : ∃ a b : ℕ, ((a + b = 332 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 332 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 332 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 332 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨4, 328, Or.inl ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_333 : ∃ a b : ℕ, ((a + b = 333 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 333 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 333 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 333 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨5, 327, Or.inr ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_334 : ∃ a b : ℕ, ((a + b = 334 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 334 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 334 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 334 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨10, 324, Or.inl ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_335 : ∃ a b : ℕ, ((a + b = 335 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 335 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 335 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 335 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨2, 333, Or.inl ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_336 : ∃ a b : ℕ, ((a + b = 336 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 336 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 336 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 336 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨2, 334, Or.inl ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_337 : ∃ a b : ℕ, ((a + b = 337 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 337 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 337 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 337 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨1, 335, Or.inr ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_338 : ∃ a b : ℕ, ((a + b = 338 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 338 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 338 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 338 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨4, 334, Or.inl ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_339 : ∃ a b : ℕ, ((a + b = 339 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 339 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 339 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 339 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨3, 335, Or.inr ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_340 : ∃ a b : ℕ, ((a + b = 340 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 340 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 340 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 340 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨5, 334, Or.inr ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_341 : ∃ a b : ℕ, ((a + b = 341 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 341 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 341 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 341 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨2, 339, Or.inl ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_342 : ∃ a b : ℕ, ((a + b = 342 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 342 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 342 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 342 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨2, 340, Or.inl ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_343 : ∃ a b : ℕ, ((a + b = 343 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 343 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 343 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 343 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨2, 341, Or.inl ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_344 : ∃ a b : ℕ, ((a + b = 344 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 344 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 344 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 344 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨5, 338, Or.inr ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_345 : ∃ a b : ℕ, ((a + b = 345 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 345 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 345 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 345 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨22, 323, Or.inl ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_346 : ∃ a b : ℕ, ((a + b = 346 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 346 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 346 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 346 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨2, 344, Or.inl ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_347 : ∃ a b : ℕ, ((a + b = 347 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 347 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 347 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 347 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨10, 337, Or.inl ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_348 : ∃ a b : ℕ, ((a + b = 348 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 348 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 348 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 348 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨2, 346, Or.inl ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_349 : ∃ a b : ℕ, ((a + b = 349 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 349 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 349 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 349 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨3, 345, Or.inr ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_350 : ∃ a b : ℕ, ((a + b = 350 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 350 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 350 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 350 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨5, 344, Or.inr ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_351 : ∃ a b : ℕ, ((a + b = 351 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 351 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 351 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 351 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨3, 347, Or.inr ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_352 : ∃ a b : ℕ, ((a + b = 352 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 352 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 352 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 352 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨3, 348, Or.inr ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_353 : ∃ a b : ℕ, ((a + b = 353 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 353 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 353 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 353 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨2, 351, Or.inl ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_354 : ∃ a b : ℕ, ((a + b = 354 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 354 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 354 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 354 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨12, 342, Or.inl ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_355 : ∃ a b : ℕ, ((a + b = 355 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 355 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 355 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 355 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨1, 353, Or.inr ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_356 : ∃ a b : ℕ, ((a + b = 356 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 356 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 356 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 356 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨5, 350, Or.inr ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_357 : ∃ a b : ℕ, ((a + b = 357 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 357 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 357 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 357 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨7, 349, Or.inr ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_358 : ∃ a b : ℕ, ((a + b = 358 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 358 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 358 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 358 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨13, 344, Or.inr ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_359 : ∃ a b : ℕ, ((a + b = 359 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 359 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 359 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 359 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨13, 345, Or.inr ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_360 : ∃ a b : ℕ, ((a + b = 360 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 360 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 360 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 360 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨5, 354, Or.inr ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_361 : ∃ a b : ℕ, ((a + b = 361 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 361 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 361 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 361 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨5, 355, Or.inr ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_362 : ∃ a b : ℕ, ((a + b = 362 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 362 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 362 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 362 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨1, 360, Or.inr ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_363 : ∃ a b : ℕ, ((a + b = 363 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 363 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 363 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 363 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨2, 361, Or.inl ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_364 : ∃ a b : ℕ, ((a + b = 364 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 364 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 364 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 364 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨1, 362, Or.inr ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_365 : ∃ a b : ℕ, ((a + b = 365 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 365 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 365 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 365 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨22, 343, Or.inl ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_366 : ∃ a b : ℕ, ((a + b = 366 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 366 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 366 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 366 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨5, 360, Or.inr ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_367 : ∃ a b : ℕ, ((a + b = 367 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 367 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 367 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 367 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨4, 363, Or.inl ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_368 : ∃ a b : ℕ, ((a + b = 368 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 368 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 368 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 368 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨3, 364, Or.inr ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_369 : ∃ a b : ℕ, ((a + b = 369 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 369 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 369 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 369 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨10, 359, Or.inl ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_370 : ∃ a b : ℕ, ((a + b = 370 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 370 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 370 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 370 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨1, 368, Or.inr ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_371 : ∃ a b : ℕ, ((a + b = 371 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 371 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 371 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 371 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨22, 349, Or.inl ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_372 : ∃ a b : ℕ, ((a + b = 372 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 372 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 372 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 372 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨1, 370, Or.inr ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_373 : ∃ a b : ℕ, ((a + b = 373 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 373 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 373 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 373 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨3, 369, Or.inr ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_374 : ∃ a b : ℕ, ((a + b = 374 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 374 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 374 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 374 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨2, 372, Or.inl ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_375 : ∃ a b : ℕ, ((a + b = 375 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 375 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 375 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 375 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨12, 363, Or.inl ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_376 : ∃ a b : ℕ, ((a + b = 376 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 376 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 376 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 376 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨3, 372, Or.inr ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_377 : ∃ a b : ℕ, ((a + b = 377 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 377 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 377 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 377 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨2, 375, Or.inl ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_378 : ∃ a b : ℕ, ((a + b = 378 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 378 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 378 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 378 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨4, 374, Or.inl ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_379 : ∃ a b : ℕ, ((a + b = 379 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 379 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 379 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 379 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨4, 375, Or.inl ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_380 : ∃ a b : ℕ, ((a + b = 380 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 380 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 380 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 380 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨1, 378, Or.inr ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_381 : ∃ a b : ℕ, ((a + b = 381 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 381 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 381 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 381 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨10, 371, Or.inl ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_382 : ∃ a b : ℕ, ((a + b = 382 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 382 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 382 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 382 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨5, 376, Or.inr ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_383 : ∃ a b : ℕ, ((a + b = 383 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 383 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 383 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 383 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨12, 371, Or.inl ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_384 : ∃ a b : ℕ, ((a + b = 384 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 384 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 384 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 384 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨1, 382, Or.inr ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_385 : ∃ a b : ℕ, ((a + b = 385 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 385 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 385 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 385 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨2, 383, Or.inl ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_386 : ∃ a b : ℕ, ((a + b = 386 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 386 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 386 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 386 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨10, 376, Or.inl ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_387 : ∃ a b : ℕ, ((a + b = 387 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 387 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 387 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 387 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨4, 383, Or.inl ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_388 : ∃ a b : ℕ, ((a + b = 388 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 388 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 388 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 388 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨4, 384, Or.inl ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_389 : ∃ a b : ℕ, ((a + b = 389 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 389 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 389 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 389 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨3, 385, Or.inr ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_390 : ∃ a b : ℕ, ((a + b = 390 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 390 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 390 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 390 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨2, 388, Or.inl ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_391 : ∃ a b : ℕ, ((a + b = 391 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 391 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 391 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 391 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨3, 387, Or.inr ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_392 : ∃ a b : ℕ, ((a + b = 392 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 392 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 392 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 392 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨1, 390, Or.inr ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_393 : ∃ a b : ℕ, ((a + b = 393 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 393 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 393 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 393 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨4, 389, Or.inl ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_394 : ∃ a b : ℕ, ((a + b = 394 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 394 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 394 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 394 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨20, 374, Or.inl ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_395 : ∃ a b : ℕ, ((a + b = 395 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 395 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 395 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 395 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨10, 385, Or.inl ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_396 : ∃ a b : ℕ, ((a + b = 396 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 396 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 396 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 396 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨3, 392, Or.inr ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_397 : ∃ a b : ℕ, ((a + b = 397 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 397 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 397 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 397 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨4, 393, Or.inl ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_398 : ∃ a b : ℕ, ((a + b = 398 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 398 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 398 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 398 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨2, 396, Or.inl ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_399 : ∃ a b : ℕ, ((a + b = 399 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 399 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 399 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 399 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨2, 397, Or.inl ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_400 : ∃ a b : ℕ, ((a + b = 400 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 400 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 400 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 400 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨3, 396, Or.inr ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_401 : ∃ a b : ℕ, ((a + b = 401 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 401 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 401 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 401 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨10, 391, Or.inl ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_402 : ∃ a b : ℕ, ((a + b = 402 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 402 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 402 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 402 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨13, 388, Or.inr ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_403 : ∃ a b : ℕ, ((a + b = 403 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 403 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 403 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 403 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨4, 399, Or.inl ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_404 : ∃ a b : ℕ, ((a + b = 404 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 404 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 404 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 404 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨7, 396, Or.inr ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_405 : ∃ a b : ℕ, ((a + b = 405 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 405 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 405 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 405 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨2, 403, Or.inl ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_406 : ∃ a b : ℕ, ((a + b = 406 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 406 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 406 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 406 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨3, 402, Or.inr ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_407 : ∃ a b : ℕ, ((a + b = 407 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 407 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 407 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 407 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨13, 393, Or.inr ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_408 : ∃ a b : ℕ, ((a + b = 408 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 408 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 408 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 408 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨3, 404, Or.inr ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_409 : ∃ a b : ℕ, ((a + b = 409 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 409 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 409 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 409 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨2, 407, Or.inl ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_410 : ∃ a b : ℕ, ((a + b = 410 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 410 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 410 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 410 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨13, 396, Or.inr ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_411 : ∃ a b : ℕ, ((a + b = 411 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 411 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 411 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 411 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨10, 401, Or.inl ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_412 : ∃ a b : ℕ, ((a + b = 412 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 412 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 412 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 412 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨4, 408, Or.inl ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_413 : ∃ a b : ℕ, ((a + b = 413 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 413 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 413 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 413 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨12, 401, Or.inl ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_414 : ∃ a b : ℕ, ((a + b = 414 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 414 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 414 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 414 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨2, 412, Or.inl ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_415 : ∃ a b : ℕ, ((a + b = 415 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 415 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 415 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 415 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨5, 409, Or.inr ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_416 : ∃ a b : ℕ, ((a + b = 416 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 416 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 416 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 416 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨2, 414, Or.inl ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_417 : ∃ a b : ℕ, ((a + b = 417 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 417 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 417 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 417 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨3, 413, Or.inr ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_418 : ∃ a b : ℕ, ((a + b = 418 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 418 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 418 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 418 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨2, 416, Or.inl ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_419 : ∃ a b : ℕ, ((a + b = 419 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 419 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 419 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 419 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨1, 417, Or.inr ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_420 : ∃ a b : ℕ, ((a + b = 420 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 420 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 420 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 420 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨13, 406, Or.inr ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_421 : ∃ a b : ℕ, ((a + b = 421 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 421 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 421 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 421 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨52, 369, Or.inl ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_422 : ∃ a b : ℕ, ((a + b = 422 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 422 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 422 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 422 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨3, 418, Or.inr ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_423 : ∃ a b : ℕ, ((a + b = 423 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 423 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 423 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 423 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨17, 405, Or.inr ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_424 : ∃ a b : ℕ, ((a + b = 424 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 424 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 424 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 424 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨5, 418, Or.inr ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_425 : ∃ a b : ℕ, ((a + b = 425 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 425 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 425 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 425 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨20, 405, Or.inl ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_426 : ∃ a b : ℕ, ((a + b = 426 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 426 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 426 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 426 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨20, 406, Or.inl ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_427 : ∃ a b : ℕ, ((a + b = 427 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 427 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 427 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 427 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨3, 423, Or.inr ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_428 : ∃ a b : ℕ, ((a + b = 428 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 428 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 428 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 428 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨2, 426, Or.inl ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_429 : ∃ a b : ℕ, ((a + b = 429 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 429 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 429 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 429 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨1, 427, Or.inr ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_430 : ∃ a b : ℕ, ((a + b = 430 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 430 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 430 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 430 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨13, 416, Or.inr ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_431 : ∃ a b : ℕ, ((a + b = 431 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 431 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 431 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 431 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨3, 427, Or.inr ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_432 : ∃ a b : ℕ, ((a + b = 432 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 432 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 432 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 432 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨1, 430, Or.inr ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_433 : ∃ a b : ℕ, ((a + b = 433 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 433 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 433 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 433 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨5, 427, Or.inr ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_434 : ∃ a b : ℕ, ((a + b = 434 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 434 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 434 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 434 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨2, 432, Or.inl ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_435 : ∃ a b : ℕ, ((a + b = 435 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 435 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 435 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 435 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨3, 431, Or.inr ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_436 : ∃ a b : ℕ, ((a + b = 436 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 436 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 436 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 436 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨10, 426, Or.inl ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_437 : ∃ a b : ℕ, ((a + b = 437 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 437 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 437 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 437 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨5, 431, Or.inr ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_438 : ∃ a b : ℕ, ((a + b = 438 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 438 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 438 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 438 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨3, 434, Or.inr ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_439 : ∃ a b : ℕ, ((a + b = 439 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 439 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 439 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 439 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨1, 437, Or.inr ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_440 : ∃ a b : ℕ, ((a + b = 440 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 440 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 440 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 440 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨1, 438, Or.inr ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_441 : ∃ a b : ℕ, ((a + b = 441 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 441 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 441 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 441 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨2, 439, Or.inl ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_442 : ∃ a b : ℕ, ((a + b = 442 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 442 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 442 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 442 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨2, 440, Or.inl ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_443 : ∃ a b : ℕ, ((a + b = 443 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 443 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 443 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 443 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨12, 431, Or.inl ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_444 : ∃ a b : ℕ, ((a + b = 444 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 444 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 444 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 444 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨13, 430, Or.inr ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_445 : ∃ a b : ℕ, ((a + b = 445 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 445 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 445 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 445 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨13, 431, Or.inr ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_446 : ∃ a b : ℕ, ((a + b = 446 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 446 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 446 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 446 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨2, 444, Or.inl ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_447 : ∃ a b : ℕ, ((a + b = 447 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 447 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 447 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 447 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨1, 445, Or.inr ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_448 : ∃ a b : ℕ, ((a + b = 448 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 448 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 448 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 448 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨3, 444, Or.inr ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_449 : ∃ a b : ℕ, ((a + b = 449 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 449 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 449 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 449 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨1, 447, Or.inr ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_450 : ∃ a b : ℕ, ((a + b = 450 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 450 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 450 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 450 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨13, 436, Or.inr ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_451 : ∃ a b : ℕ, ((a + b = 451 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 451 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 451 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 451 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨3, 447, Or.inr ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_block_302_321 (m : ℕ) (hlo : 302 ≤ m) (hhi : m ≤ 321) :
    ∃ a b : ℕ, ((a + b = m ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * m + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = m ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * m + 1 + (3 * b + 2) ^ 2).Prime)) := by
  interval_cases m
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
  · exact exists_321
private theorem exists_block_322_341 (m : ℕ) (hlo : 322 ≤ m) (hhi : m ≤ 341) :
    ∃ a b : ℕ, ((a + b = m ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * m + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = m ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * m + 1 + (3 * b + 2) ^ 2).Prime)) := by
  interval_cases m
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
  · exact exists_341
private theorem exists_block_342_361 (m : ℕ) (hlo : 342 ≤ m) (hhi : m ≤ 361) :
    ∃ a b : ℕ, ((a + b = m ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * m + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = m ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * m + 1 + (3 * b + 2) ^ 2).Prime)) := by
  interval_cases m
  · exact exists_342
  · exact exists_343
  · exact exists_344
  · exact exists_345
  · exact exists_346
  · exact exists_347
  · exact exists_348
  · exact exists_349
  · exact exists_350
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
private theorem exists_block_362_381 (m : ℕ) (hlo : 362 ≤ m) (hhi : m ≤ 381) :
    ∃ a b : ℕ, ((a + b = m ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * m + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = m ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * m + 1 + (3 * b + 2) ^ 2).Prime)) := by
  interval_cases m
  · exact exists_362
  · exact exists_363
  · exact exists_364
  · exact exists_365
  · exact exists_366
  · exact exists_367
  · exact exists_368
  · exact exists_369
  · exact exists_370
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
private theorem exists_block_382_401 (m : ℕ) (hlo : 382 ≤ m) (hhi : m ≤ 401) :
    ∃ a b : ℕ, ((a + b = m ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * m + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = m ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * m + 1 + (3 * b + 2) ^ 2).Prime)) := by
  interval_cases m
  · exact exists_382
  · exact exists_383
  · exact exists_384
  · exact exists_385
  · exact exists_386
  · exact exists_387
  · exact exists_388
  · exact exists_389
  · exact exists_390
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
  · exact exists_401
private theorem exists_block_402_421 (m : ℕ) (hlo : 402 ≤ m) (hhi : m ≤ 421) :
    ∃ a b : ℕ, ((a + b = m ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * m + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = m ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * m + 1 + (3 * b + 2) ^ 2).Prime)) := by
  interval_cases m
  · exact exists_402
  · exact exists_403
  · exact exists_404
  · exact exists_405
  · exact exists_406
  · exact exists_407
  · exact exists_408
  · exact exists_409
  · exact exists_410
  · exact exists_411
  · exact exists_412
  · exact exists_413
  · exact exists_414
  · exact exists_415
  · exact exists_416
  · exact exists_417
  · exact exists_418
  · exact exists_419
  · exact exists_420
  · exact exists_421
private theorem exists_block_422_441 (m : ℕ) (hlo : 422 ≤ m) (hhi : m ≤ 441) :
    ∃ a b : ℕ, ((a + b = m ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * m + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = m ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * m + 1 + (3 * b + 2) ^ 2).Prime)) := by
  interval_cases m
  · exact exists_422
  · exact exists_423
  · exact exists_424
  · exact exists_425
  · exact exists_426
  · exact exists_427
  · exact exists_428
  · exact exists_429
  · exact exists_430
  · exact exists_431
  · exact exists_432
  · exact exists_433
  · exact exists_434
  · exact exists_435
  · exact exists_436
  · exact exists_437
  · exact exists_438
  · exact exists_439
  · exact exists_440
  · exact exists_441
private theorem exists_block_442_451 (m : ℕ) (hlo : 442 ≤ m) (hhi : m ≤ 451) :
    ∃ a b : ℕ, ((a + b = m ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * m + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = m ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * m + 1 + (3 * b + 2) ^ 2).Prime)) := by
  interval_cases m
  · exact exists_442
  · exact exists_443
  · exact exists_444
  · exact exists_445
  · exact exists_446
  · exact exists_447
  · exact exists_448
  · exact exists_449
  · exact exists_450
  · exact exists_451

private theorem exists_of_range (m : ℕ) (hn : 301 < m) (hN : m ≤ 451) :
    ∃ a b : ℕ, ((a + b = m ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * m + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = m ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * m + 1 + (3 * b + 2) ^ 2).Prime)) := by
  rcases Nat.lt_or_ge m 322 with h322 | h322
  · exact exists_block_302_321 m (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h322)
  rcases Nat.lt_or_ge m 342 with h342 | h342
  · exact exists_block_322_341 m h322 (Nat.lt_succ_iff.mp h342)
  rcases Nat.lt_or_ge m 362 with h362 | h362
  · exact exists_block_342_361 m h342 (Nat.lt_succ_iff.mp h362)
  rcases Nat.lt_or_ge m 382 with h382 | h382
  · exact exists_block_362_381 m h362 (Nat.lt_succ_iff.mp h382)
  rcases Nat.lt_or_ge m 402 with h402 | h402
  · exact exists_block_382_401 m h382 (Nat.lt_succ_iff.mp h402)
  rcases Nat.lt_or_ge m 422 with h422 | h422
  · exact exists_block_402_421 m h402 (Nat.lt_succ_iff.mp h422)
  rcases Nat.lt_or_ge m 442 with h442 | h442
  · exact exists_block_422_441 m h422 (Nat.lt_succ_iff.mp h442)
  exact exists_block_442_451 m h442 hN

def H1 : Prop :=
  ∀ m : ℕ, 302 ≤ m → m ≤ 451 → ∃ a b : ℕ, ((a + b = m ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * m + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = m ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * m + 1 + (3 * b + 2) ^ 2).Prime))

def H2 : Prop :=
  ∀ m : ℕ, 451 < m → ∃ a b : ℕ, ((a + b = m ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * m + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = m ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * m + 1 + (3 * b + 2) ^ 2).Prime))

theorem H1_holds : H1 := by
  intro m hn hN
  exact exists_of_range m hn hN

theorem main : H1 → H2 → OMA.R_oeis_a227898_R1_H2_R2.H2 := by
  intro h1 h2 m hl
  rcases Nat.lt_or_ge 451 m with h | h
  · exact h2 m h
  · exact h1 m hl h

end OMA.R_oeis_a227898_R1_H2_R2_H2_R1
