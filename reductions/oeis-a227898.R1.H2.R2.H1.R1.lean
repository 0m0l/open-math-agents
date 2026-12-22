import OMAReductions.R_oeis_a227898_R1_H2_R2
import Mathlib

/-
  The H1 claim of oeis-a227898.R1.H2.R2 for every m with 302 ≤ m ≤ 451, by explicit witnesses.
  The leftover is every m > 451.
-/

namespace OMA.R_oeis_a227898_R1_H2_R2_H1_R1

private theorem exists_302 : ∃ a b : ℕ, a + b = 302 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 302 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 302 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨13, 289, by norm_num, Or.inr ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_303 : ∃ a b : ℕ, a + b = 303 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 303 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 303 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 301, by norm_num, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_304 : ∃ a b : ℕ, a + b = 304 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 304 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 304 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨10, 294, by norm_num, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_305 : ∃ a b : ℕ, a + b = 305 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 305 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 305 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨1, 304, by norm_num, Or.inr ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_306 : ∃ a b : ℕ, a + b = 306 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 306 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 306 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 304, by norm_num, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_307 : ∃ a b : ℕ, a + b = 307 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 307 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 307 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨5, 302, by norm_num, Or.inr ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_308 : ∃ a b : ℕ, a + b = 308 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 308 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 308 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨7, 301, by norm_num, Or.inr ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_309 : ∃ a b : ℕ, a + b = 309 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 309 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 309 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨3, 306, by norm_num, Or.inr ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_310 : ∃ a b : ℕ, a + b = 310 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 310 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 310 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨1, 309, by norm_num, Or.inr ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_311 : ∃ a b : ℕ, a + b = 311 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 311 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 311 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨15, 296, by norm_num, Or.inr ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_312 : ∃ a b : ℕ, a + b = 312 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 312 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 312 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 310, by norm_num, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_313 : ∃ a b : ℕ, a + b = 313 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 313 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 313 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨4, 309, by norm_num, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_314 : ∃ a b : ℕ, a + b = 314 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 314 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 314 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨5, 309, by norm_num, Or.inr ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_315 : ∃ a b : ℕ, a + b = 315 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 315 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 315 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 313, by norm_num, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_316 : ∃ a b : ℕ, a + b = 316 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 316 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 316 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨12, 304, by norm_num, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_317 : ∃ a b : ℕ, a + b = 317 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 317 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 317 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨13, 304, by norm_num, Or.inr ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_318 : ∃ a b : ℕ, a + b = 318 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 318 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 318 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 316, by norm_num, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_319 : ∃ a b : ℕ, a + b = 319 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 319 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 319 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨7, 312, by norm_num, Or.inr ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_320 : ∃ a b : ℕ, a + b = 320 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 320 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 320 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨3, 317, by norm_num, Or.inr ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_321 : ∃ a b : ℕ, a + b = 321 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 321 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 321 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨3, 318, by norm_num, Or.inr ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_322 : ∃ a b : ℕ, a + b = 322 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 322 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 322 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨3, 319, by norm_num, Or.inr ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_323 : ∃ a b : ℕ, a + b = 323 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 323 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 323 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨3, 320, by norm_num, Or.inr ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_324 : ∃ a b : ℕ, a + b = 324 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 324 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 324 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨7, 317, by norm_num, Or.inr ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_325 : ∃ a b : ℕ, a + b = 325 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 325 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 325 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨1, 324, by norm_num, Or.inr ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_326 : ∃ a b : ℕ, a + b = 326 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 326 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 326 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨5, 321, by norm_num, Or.inr ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_327 : ∃ a b : ℕ, a + b = 327 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 327 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 327 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨15, 312, by norm_num, Or.inr ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_328 : ∃ a b : ℕ, a + b = 328 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 328 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 328 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨7, 321, by norm_num, Or.inr ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_329 : ∃ a b : ℕ, a + b = 329 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 329 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 329 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨5, 324, by norm_num, Or.inr ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_330 : ∃ a b : ℕ, a + b = 330 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 330 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 330 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨3, 327, by norm_num, Or.inr ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_331 : ∃ a b : ℕ, a + b = 331 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 331 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 331 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 329, by norm_num, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_332 : ∃ a b : ℕ, a + b = 332 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 332 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 332 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 330, by norm_num, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_333 : ∃ a b : ℕ, a + b = 333 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 333 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 333 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 331, by norm_num, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_334 : ∃ a b : ℕ, a + b = 334 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 334 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 334 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨5, 329, by norm_num, Or.inr ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_335 : ∃ a b : ℕ, a + b = 335 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 335 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 335 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨12, 323, by norm_num, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_336 : ∃ a b : ℕ, a + b = 336 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 336 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 336 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨12, 324, by norm_num, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_337 : ∃ a b : ℕ, a + b = 337 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 337 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 337 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨3, 334, by norm_num, Or.inr ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_338 : ∃ a b : ℕ, a + b = 338 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 338 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 338 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨1, 337, by norm_num, Or.inr ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_339 : ∃ a b : ℕ, a + b = 339 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 339 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 339 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 337, by norm_num, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_340 : ∃ a b : ℕ, a + b = 340 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 340 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 340 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨1, 339, by norm_num, Or.inr ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_341 : ∃ a b : ℕ, a + b = 341 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 341 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 341 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨1, 340, by norm_num, Or.inr ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_342 : ∃ a b : ℕ, a + b = 342 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 342 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 342 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨20, 322, by norm_num, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_343 : ∃ a b : ℕ, a + b = 343 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 343 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 343 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨12, 331, by norm_num, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_344 : ∃ a b : ℕ, a + b = 344 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 344 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 344 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨3, 341, by norm_num, Or.inr ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_345 : ∃ a b : ℕ, a + b = 345 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 345 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 345 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 343, by norm_num, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_346 : ∃ a b : ℕ, a + b = 346 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 346 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 346 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 344, by norm_num, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_347 : ∃ a b : ℕ, a + b = 347 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 347 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 347 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨12, 335, by norm_num, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_348 : ∃ a b : ℕ, a + b = 348 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 348 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 348 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 346, by norm_num, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_349 : ∃ a b : ℕ, a + b = 349 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 349 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 349 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨15, 334, by norm_num, Or.inr ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_350 : ∃ a b : ℕ, a + b = 350 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 350 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 350 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 348, by norm_num, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_351 : ∃ a b : ℕ, a + b = 351 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 351 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 351 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨13, 338, by norm_num, Or.inr ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_352 : ∃ a b : ℕ, a + b = 352 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 352 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 352 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 350, by norm_num, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_353 : ∃ a b : ℕ, a + b = 353 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 353 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 353 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨5, 348, by norm_num, Or.inr ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_354 : ∃ a b : ℕ, a + b = 354 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 354 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 354 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 352, by norm_num, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_355 : ∃ a b : ℕ, a + b = 355 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 355 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 355 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨3, 352, by norm_num, Or.inr ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_356 : ∃ a b : ℕ, a + b = 356 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 356 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 356 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨1, 355, by norm_num, Or.inr ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_357 : ∃ a b : ℕ, a + b = 357 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 357 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 357 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨12, 345, by norm_num, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_358 : ∃ a b : ℕ, a + b = 358 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 358 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 358 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨4, 354, by norm_num, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_359 : ∃ a b : ℕ, a + b = 359 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 359 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 359 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨5, 354, by norm_num, Or.inr ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_360 : ∃ a b : ℕ, a + b = 360 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 360 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 360 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨1, 359, by norm_num, Or.inr ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_361 : ∃ a b : ℕ, a + b = 361 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 361 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 361 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨1, 360, by norm_num, Or.inr ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_362 : ∃ a b : ℕ, a + b = 362 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 362 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 362 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 360, by norm_num, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_363 : ∃ a b : ℕ, a + b = 363 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 363 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 363 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨12, 351, by norm_num, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_364 : ∃ a b : ℕ, a + b = 364 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 364 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 364 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 362, by norm_num, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_365 : ∃ a b : ℕ, a + b = 365 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 365 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 365 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨10, 355, by norm_num, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_366 : ∃ a b : ℕ, a + b = 366 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 366 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 366 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨1, 365, by norm_num, Or.inr ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_367 : ∃ a b : ℕ, a + b = 367 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 367 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 367 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨20, 347, by norm_num, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_368 : ∃ a b : ℕ, a + b = 368 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 368 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 368 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨7, 361, by norm_num, Or.inr ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_369 : ∃ a b : ℕ, a + b = 369 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 369 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 369 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 367, by norm_num, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_370 : ∃ a b : ℕ, a + b = 370 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 370 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 370 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨5, 365, by norm_num, Or.inr ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_371 : ∃ a b : ℕ, a + b = 371 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 371 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 371 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 369, by norm_num, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_372 : ∃ a b : ℕ, a + b = 372 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 372 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 372 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨3, 369, by norm_num, Or.inr ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_373 : ∃ a b : ℕ, a + b = 373 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 373 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 373 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨4, 369, by norm_num, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_374 : ∃ a b : ℕ, a + b = 374 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 374 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 374 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨3, 371, by norm_num, Or.inr ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_375 : ∃ a b : ℕ, a + b = 375 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 375 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 375 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨5, 370, by norm_num, Or.inr ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_376 : ∃ a b : ℕ, a + b = 376 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 376 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 376 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨1, 375, by norm_num, Or.inr ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_377 : ∃ a b : ℕ, a + b = 377 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 377 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 377 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨15, 362, by norm_num, Or.inr ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_378 : ∃ a b : ℕ, a + b = 378 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 378 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 378 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨3, 375, by norm_num, Or.inr ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_379 : ∃ a b : ℕ, a + b = 379 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 379 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 379 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨5, 374, by norm_num, Or.inr ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_380 : ∃ a b : ℕ, a + b = 380 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 380 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 380 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨1, 379, by norm_num, Or.inr ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_381 : ∃ a b : ℕ, a + b = 381 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 381 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 381 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 379, by norm_num, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_382 : ∃ a b : ℕ, a + b = 382 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 382 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 382 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨15, 367, by norm_num, Or.inr ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_383 : ∃ a b : ℕ, a + b = 383 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 383 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 383 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨1, 382, by norm_num, Or.inr ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_384 : ∃ a b : ℕ, a + b = 384 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 384 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 384 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨13, 371, by norm_num, Or.inr ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_385 : ∃ a b : ℕ, a + b = 385 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 385 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 385 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 383, by norm_num, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_386 : ∃ a b : ℕ, a + b = 386 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 386 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 386 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨12, 374, by norm_num, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_387 : ∃ a b : ℕ, a + b = 387 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 387 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 387 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 385, by norm_num, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_388 : ∃ a b : ℕ, a + b = 388 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 388 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 388 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨13, 375, by norm_num, Or.inr ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_389 : ∃ a b : ℕ, a + b = 389 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 389 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 389 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨7, 382, by norm_num, Or.inr ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_390 : ∃ a b : ℕ, a + b = 390 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 390 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 390 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 388, by norm_num, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_391 : ∃ a b : ℕ, a + b = 391 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 391 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 391 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨1, 390, by norm_num, Or.inr ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_392 : ∃ a b : ℕ, a + b = 392 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 392 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 392 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨5, 387, by norm_num, Or.inr ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_393 : ∃ a b : ℕ, a + b = 393 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 393 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 393 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨7, 386, by norm_num, Or.inr ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_394 : ∃ a b : ℕ, a + b = 394 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 394 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 394 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨3, 391, by norm_num, Or.inr ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_395 : ∃ a b : ℕ, a + b = 395 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 395 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 395 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨15, 380, by norm_num, Or.inr ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_396 : ∃ a b : ℕ, a + b = 396 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 396 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 396 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨5, 391, by norm_num, Or.inr ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_397 : ∃ a b : ℕ, a + b = 397 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 397 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 397 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 395, by norm_num, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_398 : ∃ a b : ℕ, a + b = 398 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 398 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 398 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨1, 397, by norm_num, Or.inr ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_399 : ∃ a b : ℕ, a + b = 399 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 399 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 399 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨3, 396, by norm_num, Or.inr ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_400 : ∃ a b : ℕ, a + b = 400 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 400 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 400 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨4, 396, by norm_num, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_401 : ∃ a b : ℕ, a + b = 401 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 401 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 401 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨3, 398, by norm_num, Or.inr ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_402 : ∃ a b : ℕ, a + b = 402 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 402 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 402 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨22, 380, by norm_num, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_403 : ∃ a b : ℕ, a + b = 403 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 403 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 403 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨3, 400, by norm_num, Or.inr ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_404 : ∃ a b : ℕ, a + b = 404 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 404 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 404 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 402, by norm_num, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_405 : ∃ a b : ℕ, a + b = 405 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 405 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 405 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨1, 404, by norm_num, Or.inr ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_406 : ∃ a b : ℕ, a + b = 406 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 406 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 406 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 404, by norm_num, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_407 : ∃ a b : ℕ, a + b = 407 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 407 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 407 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨22, 385, by norm_num, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_408 : ∃ a b : ℕ, a + b = 408 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 408 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 408 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨1, 407, by norm_num, Or.inr ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_409 : ∃ a b : ℕ, a + b = 409 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 409 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 409 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨3, 406, by norm_num, Or.inr ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_410 : ∃ a b : ℕ, a + b = 410 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 410 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 410 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨4, 406, by norm_num, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_411 : ∃ a b : ℕ, a + b = 411 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 411 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 411 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨5, 406, by norm_num, Or.inr ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_412 : ∃ a b : ℕ, a + b = 412 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 412 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 412 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨12, 400, by norm_num, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_413 : ∃ a b : ℕ, a + b = 413 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 413 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 413 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 411, by norm_num, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_414 : ∃ a b : ℕ, a + b = 414 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 414 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 414 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨5, 409, by norm_num, Or.inr ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_415 : ∃ a b : ℕ, a + b = 415 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 415 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 415 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨1, 414, by norm_num, Or.inr ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_416 : ∃ a b : ℕ, a + b = 416 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 416 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 416 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 414, by norm_num, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_417 : ∃ a b : ℕ, a + b = 417 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 417 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 417 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 415, by norm_num, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_418 : ∃ a b : ℕ, a + b = 418 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 418 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 418 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨4, 414, by norm_num, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_419 : ∃ a b : ℕ, a + b = 419 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 419 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 419 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨34, 385, by norm_num, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_420 : ∃ a b : ℕ, a + b = 420 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 420 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 420 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨3, 417, by norm_num, Or.inr ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_421 : ∃ a b : ℕ, a + b = 421 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 421 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 421 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨5, 416, by norm_num, Or.inr ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_422 : ∃ a b : ℕ, a + b = 422 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 422 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 422 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨3, 419, by norm_num, Or.inr ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_423 : ∃ a b : ℕ, a + b = 423 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 423 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 423 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨13, 410, by norm_num, Or.inr ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_424 : ∃ a b : ℕ, a + b = 424 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 424 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 424 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 422, by norm_num, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_425 : ∃ a b : ℕ, a + b = 425 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 425 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 425 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨4, 421, by norm_num, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_426 : ∃ a b : ℕ, a + b = 426 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 426 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 426 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨1, 425, by norm_num, Or.inr ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_427 : ∃ a b : ℕ, a + b = 427 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 427 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 427 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 425, by norm_num, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_428 : ∃ a b : ℕ, a + b = 428 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 428 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 428 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨5, 423, by norm_num, Or.inr ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_429 : ∃ a b : ℕ, a + b = 429 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 429 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 429 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 427, by norm_num, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_430 : ∃ a b : ℕ, a + b = 430 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 430 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 430 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 428, by norm_num, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_431 : ∃ a b : ℕ, a + b = 431 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 431 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 431 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨10, 421, by norm_num, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_432 : ∃ a b : ℕ, a + b = 432 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 432 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 432 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 430, by norm_num, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_433 : ∃ a b : ℕ, a + b = 433 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 433 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 433 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨12, 421, by norm_num, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_434 : ∃ a b : ℕ, a + b = 434 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 434 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 434 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 432, by norm_num, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_435 : ∃ a b : ℕ, a + b = 435 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 435 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 435 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨12, 423, by norm_num, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_436 : ∃ a b : ℕ, a + b = 436 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 436 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 436 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 434, by norm_num, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_437 : ∃ a b : ℕ, a + b = 437 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 437 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 437 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨5, 432, by norm_num, Or.inr ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_438 : ∃ a b : ℕ, a + b = 438 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 438 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 438 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨12, 426, by norm_num, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_439 : ∃ a b : ℕ, a + b = 439 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 439 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 439 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨5, 434, by norm_num, Or.inr ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_440 : ∃ a b : ℕ, a + b = 440 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 440 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 440 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨3, 437, by norm_num, Or.inr ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_441 : ∃ a b : ℕ, a + b = 441 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 441 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 441 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨3, 438, by norm_num, Or.inr ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_442 : ∃ a b : ℕ, a + b = 442 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 442 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 442 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨10, 432, by norm_num, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_443 : ∃ a b : ℕ, a + b = 443 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 443 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 443 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨1, 442, by norm_num, Or.inr ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_444 : ∃ a b : ℕ, a + b = 444 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 444 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 444 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨5, 439, by norm_num, Or.inr ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_445 : ∃ a b : ℕ, a + b = 445 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 445 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 445 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨15, 430, by norm_num, Or.inr ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_446 : ∃ a b : ℕ, a + b = 446 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 446 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 446 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨12, 434, by norm_num, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_447 : ∃ a b : ℕ, a + b = 447 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 447 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 447 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨12, 435, by norm_num, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_448 : ∃ a b : ℕ, a + b = 448 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 448 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 448 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 446, by norm_num, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_449 : ∃ a b : ℕ, a + b = 449 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 449 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 449 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨3, 446, by norm_num, Or.inr ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_450 : ∃ a b : ℕ, a + b = 450 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 450 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 450 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨1, 449, by norm_num, Or.inr ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_451 : ∃ a b : ℕ, a + b = 451 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 451 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 451 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨1, 450, by norm_num, Or.inr ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_block_302_321 (m : ℕ) (hlo : 302 ≤ m) (hhi : m ≤ 321) :
    ∃ a b : ℕ, a + b = m ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * m + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * m + 3 + (3 * b + 1) ^ 2).Prime)) := by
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
    ∃ a b : ℕ, a + b = m ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * m + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * m + 3 + (3 * b + 1) ^ 2).Prime)) := by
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
    ∃ a b : ℕ, a + b = m ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * m + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * m + 3 + (3 * b + 1) ^ 2).Prime)) := by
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
    ∃ a b : ℕ, a + b = m ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * m + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * m + 3 + (3 * b + 1) ^ 2).Prime)) := by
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
    ∃ a b : ℕ, a + b = m ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * m + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * m + 3 + (3 * b + 1) ^ 2).Prime)) := by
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
    ∃ a b : ℕ, a + b = m ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * m + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * m + 3 + (3 * b + 1) ^ 2).Prime)) := by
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
    ∃ a b : ℕ, a + b = m ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * m + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * m + 3 + (3 * b + 1) ^ 2).Prime)) := by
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
    ∃ a b : ℕ, a + b = m ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * m + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * m + 3 + (3 * b + 1) ^ 2).Prime)) := by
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
    ∃ a b : ℕ, a + b = m ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * m + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * m + 3 + (3 * b + 1) ^ 2).Prime)) := by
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
  ∀ m : ℕ, 302 ≤ m → m ≤ 451 → ∃ a b : ℕ, a + b = m ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * m + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * m + 3 + (3 * b + 1) ^ 2).Prime))

def H2 : Prop :=
  ∀ m : ℕ, 451 < m → ∃ a b : ℕ, a + b = m ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * m + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * m + 3 + (3 * b + 1) ^ 2).Prime))

theorem H1_holds : H1 := by
  intro m hn hN
  exact exists_of_range m hn hN

theorem main : H1 → H2 → OMA.R_oeis_a227898_R1_H2_R2.H1 := by
  intro h1 h2 m hl
  rcases Nat.lt_or_ge 451 m with h | h
  · exact h2 m h
  · exact h1 m hl h

end OMA.R_oeis_a227898_R1_H2_R2_H1_R1
