import OMAReductions.R_oeis_a283273_R1_H2_R1
import Mathlib

/-
  Every n with 301 ≤ n ≤ 500 and n % 8 = 2 ∨ n % 8 = 6 satisfies A283273.
  The leftover is every n > 500 with n % 8 = 2 ∨ n % 8 = 6.
-/

namespace OMA.R_oeis_a283273_R1_H2_R1_H2_R1

private theorem exists_301 (hr : 301 % 8 = 2 ∨ 301 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (301 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_302 (_ : 302 % 8 = 2 ∨ 302 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (302 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨11, (-10 : ℤ), 9, by norm_num, 3, Or.inr (by norm_num)⟩
private theorem exists_303 (hr : 303 % 8 = 2 ∨ 303 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (303 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_304 (hr : 304 % 8 = 2 ∨ 304 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (304 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_305 (hr : 305 % 8 = 2 ∨ 305 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (305 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_306 (_ : 306 % 8 = 2 ∨ 306 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (306 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨(-16 : ℤ), 7, 1, by norm_num, 1, Or.inl (by norm_num)⟩
private theorem exists_307 (hr : 307 % 8 = 2 ∨ 307 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (307 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_308 (hr : 308 % 8 = 2 ∨ 308 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (308 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_309 (hr : 309 % 8 = 2 ∨ 309 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (309 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_310 (_ : 310 % 8 = 2 ∨ 310 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (310 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨(-15 : ℤ), 9, 2, by norm_num, 3, Or.inl (by norm_num)⟩
private theorem exists_311 (hr : 311 % 8 = 2 ∨ 311 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (311 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_312 (hr : 312 % 8 = 2 ∨ 312 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (312 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_313 (hr : 313 % 8 = 2 ∨ 313 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (313 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_314 (_ : 314 % 8 = 2 ∨ 314 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (314 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨17, (-4 : ℤ), 3, by norm_num, 3, Or.inr (by norm_num)⟩
private theorem exists_315 (hr : 315 % 8 = 2 ∨ 315 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (315 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_316 (hr : 316 % 8 = 2 ∨ 316 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (316 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_317 (hr : 317 % 8 = 2 ∨ 317 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (317 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_318 (_ : 318 % 8 = 2 ∨ 318 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (318 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨17, 2, 5, by norm_num, 6, Or.inl (by norm_num)⟩
private theorem exists_319 (hr : 319 % 8 = 2 ∨ 319 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (319 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_320 (hr : 320 % 8 = 2 ∨ 320 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (320 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_321 (hr : 321 % 8 = 2 ∨ 321 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (321 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_322 (_ : 322 % 8 = 2 ∨ 322 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (322 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨15, (-9 : ℤ), 4, by norm_num, 3, Or.inl (by norm_num)⟩
private theorem exists_323 (hr : 323 % 8 = 2 ∨ 323 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (323 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_324 (hr : 324 % 8 = 2 ∨ 324 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (324 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_325 (hr : 325 % 8 = 2 ∨ 325 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (325 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_326 (_ : 326 % 8 = 2 ∨ 326 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (326 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨17, 6, 1, by norm_num, 4, Or.inr (by norm_num)⟩
private theorem exists_327 (hr : 327 % 8 = 2 ∨ 327 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (327 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_328 (hr : 328 % 8 = 2 ∨ 328 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (328 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_329 (hr : 329 % 8 = 2 ∨ 329 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (329 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_330 (_ : 330 % 8 = 2 ∨ 330 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (330 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨5, 4, 17, by norm_num, 8, Or.inl (by norm_num)⟩
private theorem exists_331 (hr : 331 % 8 = 2 ∨ 331 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (331 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_332 (hr : 332 % 8 = 2 ∨ 332 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (332 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_333 (hr : 333 % 8 = 2 ∨ 333 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (333 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_334 (_ : 334 % 8 = 2 ∨ 334 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (334 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨(-3 : ℤ), 18, 1, by norm_num, 6, Or.inl (by norm_num)⟩
private theorem exists_335 (hr : 335 % 8 = 2 ∨ 335 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (335 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_336 (hr : 336 % 8 = 2 ∨ 336 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (336 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_337 (hr : 337 % 8 = 2 ∨ 337 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (337 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_338 (_ : 338 % 8 = 2 ∨ 338 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (338 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨16, (-9 : ℤ), 1, by norm_num, 1, Or.inl (by norm_num)⟩
private theorem exists_339 (hr : 339 % 8 = 2 ∨ 339 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (339 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_340 (hr : 340 % 8 = 2 ∨ 340 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (340 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_341 (hr : 341 % 8 = 2 ∨ 341 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (341 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_342 (_ : 342 % 8 = 2 ∨ 342 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (342 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨17, (-7 : ℤ), 2, by norm_num, 3, Or.inl (by norm_num)⟩
private theorem exists_343 (hr : 343 % 8 = 2 ∨ 343 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (343 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_344 (hr : 344 % 8 = 2 ∨ 344 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (344 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_345 (hr : 345 % 8 = 2 ∨ 345 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (345 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_346 (_ : 346 % 8 = 2 ∨ 346 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (346 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨9, 16, 3, by norm_num, 5, Or.inr (by norm_num)⟩
private theorem exists_347 (hr : 347 % 8 = 2 ∨ 347 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (347 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_348 (hr : 348 % 8 = 2 ∨ 348 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (348 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_349 (hr : 349 % 8 = 2 ∨ 349 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (349 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_350 (_ : 350 % 8 = 2 ∨ 350 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (350 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨(-11 : ℤ), 15, 2, by norm_num, 5, Or.inl (by norm_num)⟩
private theorem exists_351 (hr : 351 % 8 = 2 ∨ 351 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (351 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_352 (hr : 352 % 8 = 2 ∨ 352 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (352 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_353 (hr : 353 % 8 = 2 ∨ 353 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (353 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_354 (_ : 354 % 8 = 2 ∨ 354 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (354 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨17, 8, 1, by norm_num, 6, Or.inl (by norm_num)⟩
private theorem exists_355 (hr : 355 % 8 = 2 ∨ 355 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (355 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_356 (hr : 356 % 8 = 2 ∨ 356 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (356 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_357 (hr : 357 % 8 = 2 ∨ 357 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (357 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_358 (_ : 358 % 8 = 2 ∨ 358 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (358 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨(-18 : ℤ), 5, 3, by norm_num, 1, Or.inl (by norm_num)⟩
private theorem exists_359 (hr : 359 % 8 = 2 ∨ 359 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (359 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_360 (hr : 360 % 8 = 2 ∨ 360 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (360 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_361 (hr : 361 % 8 = 2 ∨ 361 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (361 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_362 (_ : 362 % 8 = 2 ∨ 362 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (362 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨(-17 : ℤ), 8, 3, by norm_num, 2, Or.inr (by norm_num)⟩
private theorem exists_363 (hr : 363 % 8 = 2 ∨ 363 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (363 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_364 (hr : 364 % 8 = 2 ∨ 364 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (364 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_365 (hr : 365 % 8 = 2 ∨ 365 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (365 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_366 (_ : 366 % 8 = 2 ∨ 366 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (366 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨19, (-2 : ℤ), 1, by norm_num, 3, Or.inr (by norm_num)⟩
private theorem exists_367 (hr : 367 % 8 = 2 ∨ 367 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (367 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_368 (hr : 368 % 8 = 2 ∨ 368 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (368 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_369 (hr : 369 % 8 = 2 ∨ 369 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (369 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_370 (_ : 370 % 8 = 2 ∨ 370 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (370 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨19, 3, 0, by norm_num, 5, Or.inl (by norm_num)⟩
private theorem exists_371 (hr : 371 % 8 = 2 ∨ 371 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (371 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_372 (hr : 372 % 8 = 2 ∨ 372 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (372 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_373 (hr : 373 % 8 = 2 ∨ 373 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (373 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_374 (_ : 374 % 8 = 2 ∨ 374 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (374 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨(-7 : ℤ), 18, 1, by norm_num, 4, Or.inr (by norm_num)⟩
private theorem exists_375 (hr : 375 % 8 = 2 ∨ 375 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (375 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_376 (hr : 376 % 8 = 2 ∨ 376 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (376 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_377 (hr : 377 % 8 = 2 ∨ 377 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (377 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_378 (_ : 378 % 8 = 2 ∨ 378 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (378 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨(-16 : ℤ), 11, 1, by norm_num, 3, Or.inl (by norm_num)⟩
private theorem exists_379 (hr : 379 % 8 = 2 ∨ 379 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (379 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_380 (hr : 380 % 8 = 2 ∨ 380 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (380 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_381 (hr : 381 % 8 = 2 ∨ 381 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (381 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_382 (_ : 382 % 8 = 2 ∨ 382 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (382 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨(-15 : ℤ), 11, 6, by norm_num, 5, Or.inl (by norm_num)⟩
private theorem exists_383 (hr : 383 % 8 = 2 ∨ 383 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (383 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_384 (hr : 384 % 8 = 2 ∨ 384 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (384 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_385 (hr : 385 % 8 = 2 ∨ 385 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (385 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_386 (_ : 386 % 8 = 2 ∨ 386 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (386 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨19, (-5 : ℤ), 0, by norm_num, 3, Or.inl (by norm_num)⟩
private theorem exists_387 (hr : 387 % 8 = 2 ∨ 387 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (387 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_388 (hr : 388 % 8 = 2 ∨ 388 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (388 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_389 (hr : 389 % 8 = 2 ∨ 389 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (389 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_390 (_ : 390 % 8 = 2 ∨ 390 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (390 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨17, (-10 : ℤ), 1, by norm_num, 0, Or.inl (by norm_num)⟩
private theorem exists_391 (hr : 391 % 8 = 2 ∨ 391 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (391 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_392 (hr : 392 % 8 = 2 ∨ 392 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (392 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_393 (hr : 393 % 8 = 2 ∨ 393 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (393 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_394 (_ : 394 % 8 = 2 ∨ 394 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (394 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨13, 12, 9, by norm_num, 8, Or.inl (by norm_num)⟩
private theorem exists_395 (hr : 395 % 8 = 2 ∨ 395 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (395 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_396 (hr : 396 % 8 = 2 ∨ 396 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (396 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_397 (hr : 397 % 8 = 2 ∨ 397 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (397 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_398 (_ : 398 % 8 = 2 ∨ 398 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (398 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨13, 15, 2, by norm_num, 7, Or.inl (by norm_num)⟩
private theorem exists_399 (hr : 399 % 8 = 2 ∨ 399 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (399 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_400 (hr : 400 % 8 = 2 ∨ 400 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (400 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_401 (hr : 401 % 8 = 2 ∨ 401 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (401 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_402 (_ : 402 % 8 = 2 ∨ 402 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (402 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨20, 1, 1, by norm_num, 5, Or.inl (by norm_num)⟩
private theorem exists_403 (hr : 403 % 8 = 2 ∨ 403 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (403 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_404 (hr : 404 % 8 = 2 ∨ 404 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (404 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_405 (hr : 405 % 8 = 2 ∨ 405 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (405 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_406 (_ : 406 % 8 = 2 ∨ 406 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (406 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨19, (-6 : ℤ), 3, by norm_num, 4, Or.inl (by norm_num)⟩
private theorem exists_407 (hr : 407 % 8 = 2 ∨ 407 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (407 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_408 (hr : 408 % 8 = 2 ∨ 408 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (408 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_409 (hr : 409 % 8 = 2 ∨ 409 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (409 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_410 (_ : 410 % 8 = 2 ∨ 410 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (410 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨1, 20, 3, by norm_num, 5, Or.inr (by norm_num)⟩
private theorem exists_411 (hr : 411 % 8 = 2 ∨ 411 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (411 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_412 (hr : 412 % 8 = 2 ∨ 412 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (412 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_413 (hr : 413 % 8 = 2 ∨ 413 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (413 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_414 (_ : 414 % 8 = 2 ∨ 414 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (414 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨(-19 : ℤ), 7, 2, by norm_num, 1, Or.inl (by norm_num)⟩
private theorem exists_415 (hr : 415 % 8 = 2 ∨ 415 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (415 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_416 (hr : 416 % 8 = 2 ∨ 416 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (416 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_417 (hr : 417 % 8 = 2 ∨ 417 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (417 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_418 (_ : 418 % 8 = 2 ∨ 418 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (418 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨16, (-9 : ℤ), 9, by norm_num, 5, Or.inl (by norm_num)⟩
private theorem exists_419 (hr : 419 % 8 = 2 ∨ 419 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (419 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_420 (hr : 420 % 8 = 2 ∨ 420 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (420 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_421 (hr : 421 % 8 = 2 ∨ 421 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (421 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_422 (_ : 422 % 8 = 2 ∨ 422 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (422 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨(-15 : ℤ), 14, 1, by norm_num, 4, Or.inl (by norm_num)⟩
private theorem exists_423 (hr : 423 % 8 = 2 ∨ 423 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (423 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_424 (hr : 424 % 8 = 2 ∨ 424 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (424 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_425 (hr : 425 % 8 = 2 ∨ 425 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (425 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_426 (_ : 426 % 8 = 2 ∨ 426 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (426 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨(-19 : ℤ), 8, 1, by norm_num, 0, Or.inl (by norm_num)⟩
private theorem exists_427 (hr : 427 % 8 = 2 ∨ 427 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (427 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_428 (hr : 428 % 8 = 2 ∨ 428 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (428 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_429 (hr : 429 % 8 = 2 ∨ 429 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (429 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_430 (_ : 430 % 8 = 2 ∨ 430 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (430 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨(-14 : ℤ), 15, 3, by norm_num, 5, Or.inl (by norm_num)⟩
private theorem exists_431 (hr : 431 % 8 = 2 ∨ 431 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (431 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_432 (hr : 432 % 8 = 2 ∨ 432 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (432 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_433 (hr : 433 % 8 = 2 ∨ 433 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (433 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_434 (_ : 434 % 8 = 2 ∨ 434 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (434 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨12, 17, 1, by norm_num, 7, Or.inl (by norm_num)⟩
private theorem exists_435 (hr : 435 % 8 = 2 ∨ 435 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (435 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_436 (hr : 436 % 8 = 2 ∨ 436 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (436 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_437 (hr : 437 % 8 = 2 ∨ 437 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (437 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_438 (_ : 438 % 8 = 2 ∨ 438 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (438 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨17, (-10 : ℤ), 7, by norm_num, 3, Or.inr (by norm_num)⟩
private theorem exists_439 (hr : 439 % 8 = 2 ∨ 439 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (439 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_440 (hr : 440 % 8 = 2 ∨ 440 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (440 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_441 (hr : 441 % 8 = 2 ∨ 441 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (441 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_442 (_ : 442 % 8 = 2 ∨ 442 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (442 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨19, (-9 : ℤ), 0, by norm_num, 1, Or.inl (by norm_num)⟩
private theorem exists_443 (hr : 443 % 8 = 2 ∨ 443 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (443 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_444 (hr : 444 % 8 = 2 ∨ 444 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (444 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_445 (hr : 445 % 8 = 2 ∨ 445 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (445 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_446 (_ : 446 % 8 = 2 ∨ 446 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (446 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨11, 18, 1, by norm_num, 5, Or.inr (by norm_num)⟩
private theorem exists_447 (hr : 447 % 8 = 2 ∨ 447 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (447 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_448 (hr : 448 % 8 = 2 ∨ 448 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (448 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_449 (hr : 449 % 8 = 2 ∨ 449 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (449 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_450 (_ : 450 % 8 = 2 ∨ 450 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (450 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨20, (-7 : ℤ), 1, by norm_num, 3, Or.inl (by norm_num)⟩
private theorem exists_451 (hr : 451 % 8 = 2 ∨ 451 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (451 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_452 (hr : 452 % 8 = 2 ∨ 452 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (452 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_453 (hr : 453 % 8 = 2 ∨ 453 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (453 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_454 (_ : 454 % 8 = 2 ∨ 454 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (454 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨18, 11, 3, by norm_num, 7, Or.inl (by norm_num)⟩
private theorem exists_455 (hr : 455 % 8 = 2 ∨ 455 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (455 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_456 (hr : 456 % 8 = 2 ∨ 456 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (456 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_457 (hr : 457 % 8 = 2 ∨ 457 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (457 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_458 (_ : 458 % 8 = 2 ∨ 458 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (458 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨(-17 : ℤ), 13, 0, by norm_num, 3, Or.inl (by norm_num)⟩
private theorem exists_459 (hr : 459 % 8 = 2 ∨ 459 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (459 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_460 (hr : 460 % 8 = 2 ∨ 460 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (460 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_461 (hr : 461 % 8 = 2 ∨ 461 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (461 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_462 (_ : 462 % 8 = 2 ∨ 462 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (462 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨19, (-10 : ℤ), 1, by norm_num, 1, Or.inr (by norm_num)⟩
private theorem exists_463 (hr : 463 % 8 = 2 ∨ 463 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (463 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_464 (hr : 464 % 8 = 2 ∨ 464 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (464 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_465 (hr : 465 % 8 = 2 ∨ 465 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (465 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_466 (_ : 466 % 8 = 2 ∨ 466 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (466 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨21, 0, 5, by norm_num, 6, Or.inl (by norm_num)⟩
private theorem exists_467 (hr : 467 % 8 = 2 ∨ 467 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (467 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_468 (hr : 468 % 8 = 2 ∨ 468 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (468 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_469 (hr : 469 % 8 = 2 ∨ 469 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (469 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_470 (_ : 470 % 8 = 2 ∨ 470 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (470 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨19, (-10 : ℤ), 3, by norm_num, 2, Or.inr (by norm_num)⟩
private theorem exists_471 (hr : 471 % 8 = 2 ∨ 471 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (471 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_472 (hr : 472 % 8 = 2 ∨ 472 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (472 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_473 (hr : 473 % 8 = 2 ∨ 473 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (473 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_474 (_ : 474 % 8 = 2 ∨ 474 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (474 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨20, 7, 5, by norm_num, 7, Or.inl (by norm_num)⟩
private theorem exists_475 (hr : 475 % 8 = 2 ∨ 475 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (475 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_476 (hr : 476 % 8 = 2 ∨ 476 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (476 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_477 (hr : 477 % 8 = 2 ∨ 477 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (477 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_478 (_ : 478 % 8 = 2 ∨ 478 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (478 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨21, 6, 1, by norm_num, 6, Or.inl (by norm_num)⟩
private theorem exists_479 (hr : 479 % 8 = 2 ∨ 479 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (479 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_480 (hr : 480 % 8 = 2 ∨ 480 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (480 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_481 (hr : 481 % 8 = 2 ∨ 481 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (481 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_482 (_ : 482 % 8 = 2 ∨ 482 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (482 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨11, 19, 0, by norm_num, 7, Or.inl (by norm_num)⟩
private theorem exists_483 (hr : 483 % 8 = 2 ∨ 483 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (483 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_484 (hr : 484 % 8 = 2 ∨ 484 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (484 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_485 (hr : 485 % 8 = 2 ∨ 485 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (485 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_486 (_ : 486 % 8 = 2 ∨ 486 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (486 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨(-19 : ℤ), 11, 2, by norm_num, 3, Or.inl (by norm_num)⟩
private theorem exists_487 (hr : 487 % 8 = 2 ∨ 487 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (487 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_488 (hr : 488 % 8 = 2 ∨ 488 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (488 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_489 (hr : 489 % 8 = 2 ∨ 489 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (489 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_490 (_ : 490 % 8 = 2 ∨ 490 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (490 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨7, 21, 0, by norm_num, 7, Or.inl (by norm_num)⟩
private theorem exists_491 (hr : 491 % 8 = 2 ∨ 491 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (491 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_492 (hr : 492 % 8 = 2 ∨ 492 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (492 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_493 (hr : 493 % 8 = 2 ∨ 493 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (493 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_494 (_ : 494 % 8 = 2 ∨ 494 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (494 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨3, 22, 1, by norm_num, 5, Or.inr (by norm_num)⟩
private theorem exists_495 (hr : 495 % 8 = 2 ∨ 495 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (495 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_496 (hr : 496 % 8 = 2 ∨ 496 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (496 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_497 (hr : 497 % 8 = 2 ∨ 497 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (497 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_498 (_ : 498 % 8 = 2 ∨ 498 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (498 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨19, (-11 : ℤ), 4, by norm_num, 3, Or.inl (by norm_num)⟩
private theorem exists_499 (hr : 499 % 8 = 2 ∨ 499 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (499 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_500 (hr : 500 % 8 = 2 ∨ 500 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (500 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_block_301_320 (n : ℕ) (hlo : 301 ≤ n) (hhi : n ≤ 320) (hr : n % 8 = 2 ∨ n % 8 = 6) :
    ∃ (x y : ℤ) (z : ℕ), (n : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 := by
  interval_cases n
  · exact exists_301 hr
  · exact exists_302 hr
  · exact exists_303 hr
  · exact exists_304 hr
  · exact exists_305 hr
  · exact exists_306 hr
  · exact exists_307 hr
  · exact exists_308 hr
  · exact exists_309 hr
  · exact exists_310 hr
  · exact exists_311 hr
  · exact exists_312 hr
  · exact exists_313 hr
  · exact exists_314 hr
  · exact exists_315 hr
  · exact exists_316 hr
  · exact exists_317 hr
  · exact exists_318 hr
  · exact exists_319 hr
  · exact exists_320 hr
private theorem exists_block_321_340 (n : ℕ) (hlo : 321 ≤ n) (hhi : n ≤ 340) (hr : n % 8 = 2 ∨ n % 8 = 6) :
    ∃ (x y : ℤ) (z : ℕ), (n : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 := by
  interval_cases n
  · exact exists_321 hr
  · exact exists_322 hr
  · exact exists_323 hr
  · exact exists_324 hr
  · exact exists_325 hr
  · exact exists_326 hr
  · exact exists_327 hr
  · exact exists_328 hr
  · exact exists_329 hr
  · exact exists_330 hr
  · exact exists_331 hr
  · exact exists_332 hr
  · exact exists_333 hr
  · exact exists_334 hr
  · exact exists_335 hr
  · exact exists_336 hr
  · exact exists_337 hr
  · exact exists_338 hr
  · exact exists_339 hr
  · exact exists_340 hr
private theorem exists_block_341_360 (n : ℕ) (hlo : 341 ≤ n) (hhi : n ≤ 360) (hr : n % 8 = 2 ∨ n % 8 = 6) :
    ∃ (x y : ℤ) (z : ℕ), (n : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 := by
  interval_cases n
  · exact exists_341 hr
  · exact exists_342 hr
  · exact exists_343 hr
  · exact exists_344 hr
  · exact exists_345 hr
  · exact exists_346 hr
  · exact exists_347 hr
  · exact exists_348 hr
  · exact exists_349 hr
  · exact exists_350 hr
  · exact exists_351 hr
  · exact exists_352 hr
  · exact exists_353 hr
  · exact exists_354 hr
  · exact exists_355 hr
  · exact exists_356 hr
  · exact exists_357 hr
  · exact exists_358 hr
  · exact exists_359 hr
  · exact exists_360 hr
private theorem exists_block_361_380 (n : ℕ) (hlo : 361 ≤ n) (hhi : n ≤ 380) (hr : n % 8 = 2 ∨ n % 8 = 6) :
    ∃ (x y : ℤ) (z : ℕ), (n : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 := by
  interval_cases n
  · exact exists_361 hr
  · exact exists_362 hr
  · exact exists_363 hr
  · exact exists_364 hr
  · exact exists_365 hr
  · exact exists_366 hr
  · exact exists_367 hr
  · exact exists_368 hr
  · exact exists_369 hr
  · exact exists_370 hr
  · exact exists_371 hr
  · exact exists_372 hr
  · exact exists_373 hr
  · exact exists_374 hr
  · exact exists_375 hr
  · exact exists_376 hr
  · exact exists_377 hr
  · exact exists_378 hr
  · exact exists_379 hr
  · exact exists_380 hr
private theorem exists_block_381_400 (n : ℕ) (hlo : 381 ≤ n) (hhi : n ≤ 400) (hr : n % 8 = 2 ∨ n % 8 = 6) :
    ∃ (x y : ℤ) (z : ℕ), (n : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 := by
  interval_cases n
  · exact exists_381 hr
  · exact exists_382 hr
  · exact exists_383 hr
  · exact exists_384 hr
  · exact exists_385 hr
  · exact exists_386 hr
  · exact exists_387 hr
  · exact exists_388 hr
  · exact exists_389 hr
  · exact exists_390 hr
  · exact exists_391 hr
  · exact exists_392 hr
  · exact exists_393 hr
  · exact exists_394 hr
  · exact exists_395 hr
  · exact exists_396 hr
  · exact exists_397 hr
  · exact exists_398 hr
  · exact exists_399 hr
  · exact exists_400 hr
private theorem exists_block_401_420 (n : ℕ) (hlo : 401 ≤ n) (hhi : n ≤ 420) (hr : n % 8 = 2 ∨ n % 8 = 6) :
    ∃ (x y : ℤ) (z : ℕ), (n : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 := by
  interval_cases n
  · exact exists_401 hr
  · exact exists_402 hr
  · exact exists_403 hr
  · exact exists_404 hr
  · exact exists_405 hr
  · exact exists_406 hr
  · exact exists_407 hr
  · exact exists_408 hr
  · exact exists_409 hr
  · exact exists_410 hr
  · exact exists_411 hr
  · exact exists_412 hr
  · exact exists_413 hr
  · exact exists_414 hr
  · exact exists_415 hr
  · exact exists_416 hr
  · exact exists_417 hr
  · exact exists_418 hr
  · exact exists_419 hr
  · exact exists_420 hr
private theorem exists_block_421_440 (n : ℕ) (hlo : 421 ≤ n) (hhi : n ≤ 440) (hr : n % 8 = 2 ∨ n % 8 = 6) :
    ∃ (x y : ℤ) (z : ℕ), (n : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 := by
  interval_cases n
  · exact exists_421 hr
  · exact exists_422 hr
  · exact exists_423 hr
  · exact exists_424 hr
  · exact exists_425 hr
  · exact exists_426 hr
  · exact exists_427 hr
  · exact exists_428 hr
  · exact exists_429 hr
  · exact exists_430 hr
  · exact exists_431 hr
  · exact exists_432 hr
  · exact exists_433 hr
  · exact exists_434 hr
  · exact exists_435 hr
  · exact exists_436 hr
  · exact exists_437 hr
  · exact exists_438 hr
  · exact exists_439 hr
  · exact exists_440 hr
private theorem exists_block_441_460 (n : ℕ) (hlo : 441 ≤ n) (hhi : n ≤ 460) (hr : n % 8 = 2 ∨ n % 8 = 6) :
    ∃ (x y : ℤ) (z : ℕ), (n : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 := by
  interval_cases n
  · exact exists_441 hr
  · exact exists_442 hr
  · exact exists_443 hr
  · exact exists_444 hr
  · exact exists_445 hr
  · exact exists_446 hr
  · exact exists_447 hr
  · exact exists_448 hr
  · exact exists_449 hr
  · exact exists_450 hr
  · exact exists_451 hr
  · exact exists_452 hr
  · exact exists_453 hr
  · exact exists_454 hr
  · exact exists_455 hr
  · exact exists_456 hr
  · exact exists_457 hr
  · exact exists_458 hr
  · exact exists_459 hr
  · exact exists_460 hr
private theorem exists_block_461_480 (n : ℕ) (hlo : 461 ≤ n) (hhi : n ≤ 480) (hr : n % 8 = 2 ∨ n % 8 = 6) :
    ∃ (x y : ℤ) (z : ℕ), (n : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 := by
  interval_cases n
  · exact exists_461 hr
  · exact exists_462 hr
  · exact exists_463 hr
  · exact exists_464 hr
  · exact exists_465 hr
  · exact exists_466 hr
  · exact exists_467 hr
  · exact exists_468 hr
  · exact exists_469 hr
  · exact exists_470 hr
  · exact exists_471 hr
  · exact exists_472 hr
  · exact exists_473 hr
  · exact exists_474 hr
  · exact exists_475 hr
  · exact exists_476 hr
  · exact exists_477 hr
  · exact exists_478 hr
  · exact exists_479 hr
  · exact exists_480 hr
private theorem exists_block_481_500 (n : ℕ) (hlo : 481 ≤ n) (hhi : n ≤ 500) (hr : n % 8 = 2 ∨ n % 8 = 6) :
    ∃ (x y : ℤ) (z : ℕ), (n : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 := by
  interval_cases n
  · exact exists_481 hr
  · exact exists_482 hr
  · exact exists_483 hr
  · exact exists_484 hr
  · exact exists_485 hr
  · exact exists_486 hr
  · exact exists_487 hr
  · exact exists_488 hr
  · exact exists_489 hr
  · exact exists_490 hr
  · exact exists_491 hr
  · exact exists_492 hr
  · exact exists_493 hr
  · exact exists_494 hr
  · exact exists_495 hr
  · exact exists_496 hr
  · exact exists_497 hr
  · exact exists_498 hr
  · exact exists_499 hr
  · exact exists_500 hr

private theorem exists_of_range (n : ℕ) (hn : 300 < n) (hN : n ≤ 500) (hr : n % 8 = 2 ∨ n % 8 = 6) :
    ∃ (x y : ℤ) (z : ℕ), (n : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 := by
  rcases Nat.lt_or_ge n 321 with h321 | h321
  · exact exists_block_301_320 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h321) hr
  rcases Nat.lt_or_ge n 341 with h341 | h341
  · exact exists_block_321_340 n h321 (Nat.lt_succ_iff.mp h341) hr
  rcases Nat.lt_or_ge n 361 with h361 | h361
  · exact exists_block_341_360 n h341 (Nat.lt_succ_iff.mp h361) hr
  rcases Nat.lt_or_ge n 381 with h381 | h381
  · exact exists_block_361_380 n h361 (Nat.lt_succ_iff.mp h381) hr
  rcases Nat.lt_or_ge n 401 with h401 | h401
  · exact exists_block_381_400 n h381 (Nat.lt_succ_iff.mp h401) hr
  rcases Nat.lt_or_ge n 421 with h421 | h421
  · exact exists_block_401_420 n h401 (Nat.lt_succ_iff.mp h421) hr
  rcases Nat.lt_or_ge n 441 with h441 | h441
  · exact exists_block_421_440 n h421 (Nat.lt_succ_iff.mp h441) hr
  rcases Nat.lt_or_ge n 461 with h461 | h461
  · exact exists_block_441_460 n h441 (Nat.lt_succ_iff.mp h461) hr
  rcases Nat.lt_or_ge n 481 with h481 | h481
  · exact exists_block_461_480 n h461 (Nat.lt_succ_iff.mp h481) hr
  exact exists_block_481_500 n h481 hN hr

def H1 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 500 → n % 8 = 2 ∨ n % 8 = 6 → ∃ (x y : ℤ) (z : ℕ), (n : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2

def H2 : Prop :=
  ∀ n : ℕ, 500 < n → n % 8 = 2 ∨ n % 8 = 6 → ∃ (x y : ℤ) (z : ℕ), (n : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2

theorem H1_holds : H1 := by
  intro n hn hN hr
  exact exists_of_range n hn hN hr

theorem main : H1 → H2 → OMA.R_oeis_a283273_R1_H2_R1.H2 := by
  intro h1 h2 n hn hr
  rcases Nat.lt_or_ge 500 n with h | h
  · exact h2 n h hr
  · exact h1 n hn h hr

end OMA.R_oeis_a283273_R1_H2_R1_H2_R1
