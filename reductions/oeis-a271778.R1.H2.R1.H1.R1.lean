import OMAReductions.R_oeis_a271778_R1_H2_R1
import Mathlib

/-
  Every n with 300 < n ≤ 600 satisfies the leftover claim H1 of oeis-a271778.R1.H2.R1, by explicit witnesses.
  The leftover is every n > 600.
-/

namespace OMA.R_oeis_a271778_R1_H2_R1_H1_R1

private theorem exists_301 (ho : 301 % 2 = 1) :
    ∃ x y z w : ℕ, 301 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 10, 10, 10, by norm_num, ⟨1, by norm_num⟩⟩
private theorem exists_302 (ho : 302 % 2 = 1) :
    ∃ x y z w : ℕ, 302 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_303 (ho : 303 % 2 = 1) :
    ∃ x y z w : ℕ, 303 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 9, 11, 10, by norm_num, ⟨7, by norm_num⟩⟩
private theorem exists_304 (ho : 304 % 2 = 1) :
    ∃ x y z w : ℕ, 304 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_305 (ho : 305 % 2 = 1) :
    ∃ x y z w : ℕ, 305 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 16, 3, 6, by norm_num, ⟨23, by norm_num⟩⟩
private theorem exists_306 (ho : 306 % 2 = 1) :
    ∃ x y z w : ℕ, 306 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_307 (ho : 307 % 2 = 1) :
    ∃ x y z w : ℕ, 307 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 5, 16, 5, by norm_num, ⟨34, by norm_num⟩⟩
private theorem exists_308 (ho : 308 % 2 = 1) :
    ∃ x y z w : ℕ, 308 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_309 (ho : 309 % 2 = 1) :
    ∃ x y z w : ℕ, 309 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 2, 16, 7, by norm_num, ⟨30, by norm_num⟩⟩
private theorem exists_310 (ho : 310 % 2 = 1) :
    ∃ x y z w : ℕ, 310 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_311 (ho : 311 % 2 = 1) :
    ∃ x y z w : ℕ, 311 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 1, 15, 9, by norm_num, ⟨22, by norm_num⟩⟩
private theorem exists_312 (ho : 312 % 2 = 1) :
    ∃ x y z w : ℕ, 312 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_313 (ho : 313 % 2 = 1) :
    ∃ x y z w : ℕ, 313 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 14, 10, 4, by norm_num, ⟨31, by norm_num⟩⟩
private theorem exists_314 (ho : 314 % 2 = 1) :
    ∃ x y z w : ℕ, 314 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_315 (ho : 315 % 2 = 1) :
    ∃ x y z w : ℕ, 315 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 9, 15, 3, by norm_num, ⟨36, by norm_num⟩⟩
private theorem exists_316 (ho : 316 % 2 = 1) :
    ∃ x y z w : ℕ, 316 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_317 (ho : 317 % 2 = 1) :
    ∃ x y z w : ℕ, 317 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨3, 8, 12, 10, by norm_num, ⟨11, by norm_num⟩⟩
private theorem exists_318 (ho : 318 % 2 = 1) :
    ∃ x y z w : ℕ, 318 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_319 (ho : 319 % 2 = 1) :
    ∃ x y z w : ℕ, 319 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 1, 14, 11, by norm_num, ⟨4, by norm_num⟩⟩
private theorem exists_320 (ho : 320 % 2 = 1) :
    ∃ x y z w : ℕ, 320 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_321 (ho : 321 % 2 = 1) :
    ∃ x y z w : ℕ, 321 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 16, 8, 0, by norm_num, ⟨33, by norm_num⟩⟩
private theorem exists_322 (ho : 322 % 2 = 1) :
    ∃ x y z w : ℕ, 322 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_323 (ho : 323 % 2 = 1) :
    ∃ x y z w : ℕ, 323 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 13, 12, 3, by norm_num, ⟨34, by norm_num⟩⟩
private theorem exists_324 (ho : 324 % 2 = 1) :
    ∃ x y z w : ℕ, 324 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_325 (ho : 325 % 2 = 1) :
    ∃ x y z w : ℕ, 325 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 4, 17, 4, by norm_num, ⟨37, by norm_num⟩⟩
private theorem exists_326 (ho : 326 % 2 = 1) :
    ∃ x y z w : ℕ, 326 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_327 (ho : 327 % 2 = 1) :
    ∃ x y z w : ℕ, 327 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 11, 11, 9, by norm_num, ⟨18, by norm_num⟩⟩
private theorem exists_328 (ho : 328 % 2 = 1) :
    ∃ x y z w : ℕ, 328 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_329 (ho : 329 % 2 = 1) :
    ∃ x y z w : ℕ, 329 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 6, 17, 2, by norm_num, ⟨39, by norm_num⟩⟩
private theorem exists_330 (ho : 330 % 2 = 1) :
    ∃ x y z w : ℕ, 330 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_331 (ho : 331 % 2 = 1) :
    ∃ x y z w : ℕ, 331 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨3, 15, 9, 4, by norm_num, ⟨31, by norm_num⟩⟩
private theorem exists_332 (ho : 332 % 2 = 1) :
    ∃ x y z w : ℕ, 332 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_333 (ho : 333 % 2 = 1) :
    ∃ x y z w : ℕ, 333 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 18, 0, 3, by norm_num, ⟨30, by norm_num⟩⟩
private theorem exists_334 (ho : 334 % 2 = 1) :
    ∃ x y z w : ℕ, 334 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_335 (ho : 335 % 2 = 1) :
    ∃ x y z w : ℕ, 335 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 17, 3, 6, by norm_num, ⟨25, by norm_num⟩⟩
private theorem exists_336 (ho : 336 % 2 = 1) :
    ∃ x y z w : ℕ, 336 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_337 (ho : 337 % 2 = 1) :
    ∃ x y z w : ℕ, 337 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 16, 8, 4, by norm_num, ⟨31, by norm_num⟩⟩
private theorem exists_338 (ho : 338 % 2 = 1) :
    ∃ x y z w : ℕ, 338 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_339 (ho : 339 % 2 = 1) :
    ∃ x y z w : ℕ, 339 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨5, 3, 17, 4, by norm_num, ⟨37, by norm_num⟩⟩
private theorem exists_340 (ho : 340 % 2 = 1) :
    ∃ x y z w : ℕ, 340 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_341 (ho : 341 % 2 = 1) :
    ∃ x y z w : ℕ, 341 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨6, 8, 15, 4, by norm_num, ⟨35, by norm_num⟩⟩
private theorem exists_342 (ho : 342 % 2 = 1) :
    ∃ x y z w : ℕ, 342 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_343 (ho : 343 % 2 = 1) :
    ∃ x y z w : ℕ, 343 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 11, 11, 10, by norm_num, ⟨13, by norm_num⟩⟩
private theorem exists_344 (ho : 344 % 2 = 1) :
    ∃ x y z w : ℕ, 344 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_345 (ho : 345 % 2 = 1) :
    ∃ x y z w : ℕ, 345 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 16, 2, 9, by norm_num, ⟨12, by norm_num⟩⟩
private theorem exists_346 (ho : 346 % 2 = 1) :
    ∃ x y z w : ℕ, 346 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_347 (ho : 347 % 2 = 1) :
    ∃ x y z w : ℕ, 347 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨3, 17, 0, 7, by norm_num, ⟨22, by norm_num⟩⟩
private theorem exists_348 (ho : 348 % 2 = 1) :
    ∃ x y z w : ℕ, 348 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_349 (ho : 349 % 2 = 1) :
    ∃ x y z w : ℕ, 349 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨7, 10, 10, 10, by norm_num, ⟨7, by norm_num⟩⟩
private theorem exists_350 (ho : 350 % 2 = 1) :
    ∃ x y z w : ℕ, 350 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_351 (ho : 351 % 2 = 1) :
    ∃ x y z w : ℕ, 351 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 9, 13, 10, by norm_num, ⟨17, by norm_num⟩⟩
private theorem exists_352 (ho : 352 % 2 = 1) :
    ∃ x y z w : ℕ, 352 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_353 (ho : 353 % 2 = 1) :
    ∃ x y z w : ℕ, 353 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 4, 18, 3, by norm_num, ⟨40, by norm_num⟩⟩
private theorem exists_354 (ho : 354 % 2 = 1) :
    ∃ x y z w : ℕ, 354 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_355 (ho : 355 % 2 = 1) :
    ∃ x y z w : ℕ, 355 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 13, 13, 4, by norm_num, ⟨35, by norm_num⟩⟩
private theorem exists_356 (ho : 356 % 2 = 1) :
    ∃ x y z w : ℕ, 356 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_357 (ho : 357 % 2 = 1) :
    ∃ x y z w : ℕ, 357 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨7, 4, 16, 6, by norm_num, ⟨33, by norm_num⟩⟩
private theorem exists_358 (ho : 358 % 2 = 1) :
    ∃ x y z w : ℕ, 358 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_359 (ho : 359 % 2 = 1) :
    ∃ x y z w : ℕ, 359 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 9, 14, 9, by norm_num, ⟨24, by norm_num⟩⟩
private theorem exists_360 (ho : 360 % 2 = 1) :
    ∃ x y z w : ℕ, 360 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_361 (ho : 361 % 2 = 1) :
    ∃ x y z w : ℕ, 361 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨4, 14, 7, 10, by norm_num, ⟨7, by norm_num⟩⟩
private theorem exists_362 (ho : 362 % 2 = 1) :
    ∃ x y z w : ℕ, 362 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_363 (ho : 363 % 2 = 1) :
    ∃ x y z w : ℕ, 363 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 11, 11, 11, by norm_num, ⟨0, by norm_num⟩⟩
private theorem exists_364 (ho : 364 % 2 = 1) :
    ∃ x y z w : ℕ, 364 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_365 (ho : 365 % 2 = 1) :
    ∃ x y z w : ℕ, 365 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨16, 10, 0, 3, by norm_num, ⟨22, by norm_num⟩⟩
private theorem exists_366 (ho : 366 % 2 = 1) :
    ∃ x y z w : ℕ, 366 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_367 (ho : 367 % 2 = 1) :
    ∃ x y z w : ℕ, 367 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 11, 11, 11, by norm_num, ⟨2, by norm_num⟩⟩
private theorem exists_368 (ho : 368 % 2 = 1) :
    ∃ x y z w : ℕ, 368 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_369 (ho : 369 % 2 = 1) :
    ∃ x y z w : ℕ, 369 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 18, 3, 6, by norm_num, ⟨27, by norm_num⟩⟩
private theorem exists_370 (ho : 370 % 2 = 1) :
    ∃ x y z w : ℕ, 370 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_371 (ho : 371 % 2 = 1) :
    ∃ x y z w : ℕ, 371 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨3, 11, 15, 4, by norm_num, ⟨37, by norm_num⟩⟩
private theorem exists_372 (ho : 372 % 2 = 1) :
    ∃ x y z w : ℕ, 372 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_373 (ho : 373 % 2 = 1) :
    ∃ x y z w : ℕ, 373 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 4, 16, 10, by norm_num, ⟨23, by norm_num⟩⟩
private theorem exists_374 (ho : 374 % 2 = 1) :
    ∃ x y z w : ℕ, 374 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_375 (ho : 375 % 2 = 1) :
    ∃ x y z w : ℕ, 375 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 15, 7, 10, by norm_num, ⟨11, by norm_num⟩⟩
private theorem exists_376 (ho : 376 % 2 = 1) :
    ∃ x y z w : ℕ, 376 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_377 (ho : 377 % 2 = 1) :
    ∃ x y z w : ℕ, 377 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨7, 2, 18, 0, by norm_num, ⟨41, by norm_num⟩⟩
private theorem exists_378 (ho : 378 % 2 = 1) :
    ∃ x y z w : ℕ, 378 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_379 (ho : 379 % 2 = 1) :
    ∃ x y z w : ℕ, 379 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 1, 19, 4, by norm_num, ⟨41, by norm_num⟩⟩
private theorem exists_380 (ho : 380 % 2 = 1) :
    ∃ x y z w : ℕ, 380 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_381 (ho : 381 % 2 = 1) :
    ∃ x y z w : ℕ, 381 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 2, 16, 11, by norm_num, ⟨18, by norm_num⟩⟩
private theorem exists_382 (ho : 382 % 2 = 1) :
    ∃ x y z w : ℕ, 382 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_383 (ho : 383 % 2 = 1) :
    ∃ x y z w : ℕ, 383 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 3, 19, 3, by norm_num, ⟨42, by norm_num⟩⟩
private theorem exists_384 (ho : 384 % 2 = 1) :
    ∃ x y z w : ℕ, 384 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_385 (ho : 385 % 2 = 1) :
    ∃ x y z w : ℕ, 385 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 8, 16, 8, by norm_num, ⟨31, by norm_num⟩⟩
private theorem exists_386 (ho : 386 % 2 = 1) :
    ∃ x y z w : ℕ, 386 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_387 (ho : 387 % 2 = 1) :
    ∃ x y z w : ℕ, 387 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨3, 1, 16, 11, by norm_num, ⟨18, by norm_num⟩⟩
private theorem exists_388 (ho : 388 % 2 = 1) :
    ∃ x y z w : ℕ, 388 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_389 (ho : 389 % 2 = 1) :
    ∃ x y z w : ℕ, 389 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 18, 7, 4, by norm_num, ⟨33, by norm_num⟩⟩
private theorem exists_390 (ho : 390 % 2 = 1) :
    ∃ x y z w : ℕ, 390 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_391 (ho : 391 % 2 = 1) :
    ∃ x y z w : ℕ, 391 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 5, 19, 2, by norm_num, ⟨43, by norm_num⟩⟩
private theorem exists_392 (ho : 392 % 2 = 1) :
    ∃ x y z w : ℕ, 392 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_393 (ho : 393 % 2 = 1) :
    ∃ x y z w : ℕ, 393 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 12, 14, 7, by norm_num, ⟨32, by norm_num⟩⟩
private theorem exists_394 (ho : 394 % 2 = 1) :
    ∃ x y z w : ℕ, 394 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_395 (ho : 395 % 2 = 1) :
    ∃ x y z w : ℕ, 395 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 5, 15, 12, by norm_num, ⟨7, by norm_num⟩⟩
private theorem exists_396 (ho : 396 % 2 = 1) :
    ∃ x y z w : ℕ, 396 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_397 (ho : 397 % 2 = 1) :
    ∃ x y z w : ℕ, 397 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 14, 10, 10, by norm_num, ⟨17, by norm_num⟩⟩
private theorem exists_398 (ho : 398 % 2 = 1) :
    ∃ x y z w : ℕ, 398 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_399 (ho : 399 % 2 = 1) :
    ∃ x y z w : ℕ, 399 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 1, 19, 6, by norm_num, ⟨39, by norm_num⟩⟩
private theorem exists_400 (ho : 400 % 2 = 1) :
    ∃ x y z w : ℕ, 400 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_401 (ho : 401 % 2 = 1) :
    ∃ x y z w : ℕ, 401 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 0, 19, 6, by norm_num, ⟨39, by norm_num⟩⟩
private theorem exists_402 (ho : 402 % 2 = 1) :
    ∃ x y z w : ℕ, 402 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_403 (ho : 403 % 2 = 1) :
    ∃ x y z w : ℕ, 403 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 11, 16, 5, by norm_num, ⟨38, by norm_num⟩⟩
private theorem exists_404 (ho : 404 % 2 = 1) :
    ∃ x y z w : ℕ, 404 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_405 (ho : 405 % 2 = 1) :
    ∃ x y z w : ℕ, 405 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 6, 15, 12, by norm_num, ⟨9, by norm_num⟩⟩
private theorem exists_406 (ho : 406 % 2 = 1) :
    ∃ x y z w : ℕ, 406 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_407 (ho : 407 % 2 = 1) :
    ∃ x y z w : ℕ, 407 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 17, 6, 9, by norm_num, ⟨20, by norm_num⟩⟩
private theorem exists_408 (ho : 408 % 2 = 1) :
    ∃ x y z w : ℕ, 408 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_409 (ho : 409 % 2 = 1) :
    ∃ x y z w : ℕ, 409 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨7, 14, 10, 8, by norm_num, ⟨25, by norm_num⟩⟩
private theorem exists_410 (ho : 410 % 2 = 1) :
    ∃ x y z w : ℕ, 410 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_411 (ho : 411 % 2 = 1) :
    ∃ x y z w : ℕ, 411 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 13, 11, 11, by norm_num, ⟨12, by norm_num⟩⟩
private theorem exists_412 (ho : 412 % 2 = 1) :
    ∃ x y z w : ℕ, 412 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_413 (ho : 413 % 2 = 1) :
    ∃ x y z w : ℕ, 413 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨9, 2, 18, 2, by norm_num, ⟨41, by norm_num⟩⟩
private theorem exists_414 (ho : 414 % 2 = 1) :
    ∃ x y z w : ℕ, 414 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_415 (ho : 415 % 2 = 1) :
    ∃ x y z w : ℕ, 415 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 1, 17, 11, by norm_num, ⟨22, by norm_num⟩⟩
private theorem exists_416 (ho : 416 % 2 = 1) :
    ∃ x y z w : ℕ, 416 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_417 (ho : 417 % 2 = 1) :
    ∃ x y z w : ℕ, 417 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 16, 11, 6, by norm_num, ⟨33, by norm_num⟩⟩
private theorem exists_418 (ho : 418 % 2 = 1) :
    ∃ x y z w : ℕ, 418 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_419 (ho : 419 % 2 = 1) :
    ∃ x y z w : ℕ, 419 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 9, 17, 7, by norm_num, ⟨36, by norm_num⟩⟩
private theorem exists_420 (ho : 420 % 2 = 1) :
    ∃ x y z w : ℕ, 420 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_421 (ho : 421 % 2 = 1) :
    ∃ x y z w : ℕ, 421 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 16, 8, 10, by norm_num, ⟨17, by norm_num⟩⟩
private theorem exists_422 (ho : 422 % 2 = 1) :
    ∃ x y z w : ℕ, 422 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_423 (ho : 423 % 2 = 1) :
    ∃ x y z w : ℕ, 423 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 3, 19, 7, by norm_num, ⟨38, by norm_num⟩⟩
private theorem exists_424 (ho : 424 % 2 = 1) :
    ∃ x y z w : ℕ, 424 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_425 (ho : 425 % 2 = 1) :
    ∃ x y z w : ℕ, 425 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 10, 15, 10, by norm_num, ⟨25, by norm_num⟩⟩
private theorem exists_426 (ho : 426 % 2 = 1) :
    ∃ x y z w : ℕ, 426 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_427 (ho : 427 % 2 = 1) :
    ∃ x y z w : ℕ, 427 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 9, 15, 11, by norm_num, ⟨20, by norm_num⟩⟩
private theorem exists_428 (ho : 428 % 2 = 1) :
    ∃ x y z w : ℕ, 428 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_429 (ho : 429 % 2 = 1) :
    ∃ x y z w : ℕ, 429 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨3, 4, 20, 2, by norm_num, ⟨45, by norm_num⟩⟩
private theorem exists_430 (ho : 430 % 2 = 1) :
    ∃ x y z w : ℕ, 430 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_431 (ho : 431 % 2 = 1) :
    ∃ x y z w : ℕ, 431 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨9, 15, 5, 10, by norm_num, ⟨9, by norm_num⟩⟩
private theorem exists_432 (ho : 432 % 2 = 1) :
    ∃ x y z w : ℕ, 432 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_433 (ho : 433 % 2 = 1) :
    ∃ x y z w : ℕ, 433 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 12, 12, 12, by norm_num, ⟨1, by norm_num⟩⟩
private theorem exists_434 (ho : 434 % 2 = 1) :
    ∃ x y z w : ℕ, 434 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_435 (ho : 435 % 2 = 1) :
    ∃ x y z w : ℕ, 435 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨9, 17, 1, 8, by norm_num, ⟨21, by norm_num⟩⟩
private theorem exists_436 (ho : 436 % 2 = 1) :
    ∃ x y z w : ℕ, 436 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_437 (ho : 437 % 2 = 1) :
    ∃ x y z w : ℕ, 437 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 18, 8, 7, by norm_num, ⟨30, by norm_num⟩⟩
private theorem exists_438 (ho : 438 % 2 = 1) :
    ∃ x y z w : ℕ, 438 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_439 (ho : 439 % 2 = 1) :
    ∃ x y z w : ℕ, 439 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨5, 3, 18, 9, by norm_num, ⟨32, by norm_num⟩⟩
private theorem exists_440 (ho : 440 % 2 = 1) :
    ∃ x y z w : ℕ, 440 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_441 (ho : 441 % 2 = 1) :
    ∃ x y z w : ℕ, 441 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 18, 9, 6, by norm_num, ⟨33, by norm_num⟩⟩
private theorem exists_442 (ho : 442 % 2 = 1) :
    ∃ x y z w : ℕ, 442 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_443 (ho : 443 % 2 = 1) :
    ∃ x y z w : ℕ, 443 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 1, 21, 0, by norm_num, ⟨47, by norm_num⟩⟩
private theorem exists_444 (ho : 444 % 2 = 1) :
    ∃ x y z w : ℕ, 444 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_445 (ho : 445 % 2 = 1) :
    ∃ x y z w : ℕ, 445 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 18, 0, 11, by norm_num, ⟨2, by norm_num⟩⟩
private theorem exists_446 (ho : 446 % 2 = 1) :
    ∃ x y z w : ℕ, 446 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_447 (ho : 447 % 2 = 1) :
    ∃ x y z w : ℕ, 447 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 11, 17, 6, by norm_num, ⟨39, by norm_num⟩⟩
private theorem exists_448 (ho : 448 % 2 = 1) :
    ∃ x y z w : ℕ, 448 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_449 (ho : 449 % 2 = 1) :
    ∃ x y z w : ℕ, 449 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 20, 3, 6, by norm_num, ⟨31, by norm_num⟩⟩
private theorem exists_450 (ho : 450 % 2 = 1) :
    ∃ x y z w : ℕ, 450 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_451 (ho : 451 % 2 = 1) :
    ∃ x y z w : ℕ, 451 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 5, 16, 13, by norm_num, ⟨2, by norm_num⟩⟩
private theorem exists_452 (ho : 452 % 2 = 1) :
    ∃ x y z w : ℕ, 452 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_453 (ho : 453 % 2 = 1) :
    ∃ x y z w : ℕ, 453 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨4, 6, 20, 1, by norm_num, ⟨46, by norm_num⟩⟩
private theorem exists_454 (ho : 454 % 2 = 1) :
    ∃ x y z w : ℕ, 454 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_455 (ho : 455 % 2 = 1) :
    ∃ x y z w : ℕ, 455 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 19, 3, 9, by norm_num, ⟨22, by norm_num⟩⟩
private theorem exists_456 (ho : 456 % 2 = 1) :
    ∃ x y z w : ℕ, 456 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_457 (ho : 457 % 2 = 1) :
    ∃ x y z w : ℕ, 457 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 8, 17, 10, by norm_num, ⟨29, by norm_num⟩⟩
private theorem exists_458 (ho : 458 % 2 = 1) :
    ∃ x y z w : ℕ, 458 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_459 (ho : 459 % 2 = 1) :
    ∃ x y z w : ℕ, 459 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 17, 7, 11, by norm_num, ⟨12, by norm_num⟩⟩
private theorem exists_460 (ho : 460 % 2 = 1) :
    ∃ x y z w : ℕ, 460 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_461 (ho : 461 % 2 = 1) :
    ∃ x y z w : ℕ, 461 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 6, 16, 13, by norm_num, ⟨6, by norm_num⟩⟩
private theorem exists_462 (ho : 462 % 2 = 1) :
    ∃ x y z w : ℕ, 462 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_463 (ho : 463 % 2 = 1) :
    ∃ x y z w : ℕ, 463 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 17, 13, 2, by norm_num, ⟨41, by norm_num⟩⟩
private theorem exists_464 (ho : 464 % 2 = 1) :
    ∃ x y z w : ℕ, 464 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_465 (ho : 465 % 2 = 1) :
    ∃ x y z w : ℕ, 465 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 20, 8, 0, by norm_num, ⟨39, by norm_num⟩⟩
private theorem exists_466 (ho : 466 % 2 = 1) :
    ∃ x y z w : ℕ, 466 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_467 (ho : 467 % 2 = 1) :
    ∃ x y z w : ℕ, 467 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨3, 19, 9, 4, by norm_num, ⟨37, by norm_num⟩⟩
private theorem exists_468 (ho : 468 % 2 = 1) :
    ∃ x y z w : ℕ, 468 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_469 (ho : 469 % 2 = 1) :
    ∃ x y z w : ℕ, 469 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨3, 18, 6, 10, by norm_num, ⟨19, by norm_num⟩⟩
private theorem exists_470 (ho : 470 % 2 = 1) :
    ∃ x y z w : ℕ, 470 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_471 (ho : 471 % 2 = 1) :
    ∃ x y z w : ℕ, 471 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 21, 5, 1, by norm_num, ⟨38, by norm_num⟩⟩
private theorem exists_472 (ho : 472 % 2 = 1) :
    ∃ x y z w : ℕ, 472 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_473 (ho : 473 % 2 = 1) :
    ∃ x y z w : ℕ, 473 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨7, 18, 10, 0, by norm_num, ⟨39, by norm_num⟩⟩
private theorem exists_474 (ho : 474 % 2 = 1) :
    ∃ x y z w : ℕ, 474 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_475 (ho : 475 % 2 = 1) :
    ∃ x y z w : ℕ, 475 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 9, 15, 13, by norm_num, ⟨4, by norm_num⟩⟩
private theorem exists_476 (ho : 476 % 2 = 1) :
    ∃ x y z w : ℕ, 476 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_477 (ho : 477 % 2 = 1) :
    ∃ x y z w : ℕ, 477 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨4, 18, 4, 11, by norm_num, ⟨10, by norm_num⟩⟩
private theorem exists_478 (ho : 478 % 2 = 1) :
    ∃ x y z w : ℕ, 478 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_479 (ho : 479 % 2 = 1) :
    ∃ x y z w : ℕ, 479 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨5, 11, 18, 3, by norm_num, ⟨44, by norm_num⟩⟩
private theorem exists_480 (ho : 480 % 2 = 1) :
    ∃ x y z w : ℕ, 480 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_481 (ho : 481 % 2 = 1) :
    ∃ x y z w : ℕ, 481 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨6, 0, 21, 2, by norm_num, ⟨47, by norm_num⟩⟩
private theorem exists_482 (ho : 482 % 2 = 1) :
    ∃ x y z w : ℕ, 482 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_483 (ho : 483 % 2 = 1) :
    ∃ x y z w : ℕ, 483 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 7, 17, 12, by norm_num, ⟨21, by norm_num⟩⟩
private theorem exists_484 (ho : 484 % 2 = 1) :
    ∃ x y z w : ℕ, 484 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_485 (ho : 485 % 2 = 1) :
    ∃ x y z w : ℕ, 485 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 22, 0, 1, by norm_num, ⟨38, by norm_num⟩⟩
private theorem exists_486 (ho : 486 % 2 = 1) :
    ∃ x y z w : ℕ, 486 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_487 (ho : 487 % 2 = 1) :
    ∃ x y z w : ℕ, 487 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨5, 19, 10, 1, by norm_num, ⟨40, by norm_num⟩⟩
private theorem exists_488 (ho : 488 % 2 = 1) :
    ∃ x y z w : ℕ, 488 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_489 (ho : 489 % 2 = 1) :
    ∃ x y z w : ℕ, 489 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 18, 10, 8, by norm_num, ⟨31, by norm_num⟩⟩
private theorem exists_490 (ho : 490 % 2 = 1) :
    ∃ x y z w : ℕ, 490 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_491 (ho : 491 % 2 = 1) :
    ∃ x y z w : ℕ, 491 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨7, 19, 0, 9, by norm_num, ⟨22, by norm_num⟩⟩
private theorem exists_492 (ho : 492 % 2 = 1) :
    ∃ x y z w : ℕ, 492 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_493 (ho : 493 % 2 = 1) :
    ∃ x y z w : ℕ, 493 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 2, 22, 2, by norm_num, ⟨49, by norm_num⟩⟩
private theorem exists_494 (ho : 494 % 2 = 1) :
    ∃ x y z w : ℕ, 494 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_495 (ho : 495 % 2 = 1) :
    ∃ x y z w : ℕ, 495 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨3, 5, 19, 10, by norm_num, ⟨33, by norm_num⟩⟩
private theorem exists_496 (ho : 496 % 2 = 1) :
    ∃ x y z w : ℕ, 496 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_497 (ho : 497 % 2 = 1) :
    ∃ x y z w : ℕ, 497 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨15, 8, 12, 8, by norm_num, ⟨25, by norm_num⟩⟩
private theorem exists_498 (ho : 498 % 2 = 1) :
    ∃ x y z w : ℕ, 498 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_499 (ho : 499 % 2 = 1) :
    ∃ x y z w : ℕ, 499 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 11, 16, 11, by norm_num, ⟨26, by norm_num⟩⟩
private theorem exists_500 (ho : 500 % 2 = 1) :
    ∃ x y z w : ℕ, 500 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_501 (ho : 501 % 2 = 1) :
    ∃ x y z w : ℕ, 501 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 12, 17, 8, by norm_num, ⟨37, by norm_num⟩⟩
private theorem exists_502 (ho : 502 % 2 = 1) :
    ∃ x y z w : ℕ, 502 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_503 (ho : 503 % 2 = 1) :
    ∃ x y z w : ℕ, 503 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨3, 11, 18, 7, by norm_num, ⟨40, by norm_num⟩⟩
private theorem exists_504 (ho : 504 % 2 = 1) :
    ∃ x y z w : ℕ, 504 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_505 (ho : 505 % 2 = 1) :
    ∃ x y z w : ℕ, 505 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 18, 6, 12, by norm_num, ⟨1, by norm_num⟩⟩
private theorem exists_506 (ho : 506 % 2 = 1) :
    ∃ x y z w : ℕ, 506 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_507 (ho : 507 % 2 = 1) :
    ∃ x y z w : ℕ, 507 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 13, 13, 13, by norm_num, ⟨0, by norm_num⟩⟩
private theorem exists_508 (ho : 508 % 2 = 1) :
    ∃ x y z w : ℕ, 508 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_509 (ho : 509 % 2 = 1) :
    ∃ x y z w : ℕ, 509 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 18, 8, 11, by norm_num, ⟨18, by norm_num⟩⟩
private theorem exists_510 (ho : 510 % 2 = 1) :
    ∃ x y z w : ℕ, 510 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_511 (ho : 511 % 2 = 1) :
    ∃ x y z w : ℕ, 511 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 17, 10, 11, by norm_num, ⟨20, by norm_num⟩⟩
private theorem exists_512 (ho : 512 % 2 = 1) :
    ∃ x y z w : ℕ, 512 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_513 (ho : 513 % 2 = 1) :
    ∃ x y z w : ℕ, 513 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 6, 21, 6, by norm_num, ⟨45, by norm_num⟩⟩
private theorem exists_514 (ho : 514 % 2 = 1) :
    ∃ x y z w : ℕ, 514 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_515 (ho : 515 % 2 = 1) :
    ∃ x y z w : ℕ, 515 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 17, 9, 12, by norm_num, ⟨11, by norm_num⟩⟩
private theorem exists_516 (ho : 516 % 2 = 1) :
    ∃ x y z w : ℕ, 516 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_517 (ho : 517 % 2 = 1) :
    ∃ x y z w : ℕ, 517 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨7, 8, 20, 2, by norm_num, ⟨47, by norm_num⟩⟩
private theorem exists_518 (ho : 518 % 2 = 1) :
    ∃ x y z w : ℕ, 518 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_519 (ho : 519 % 2 = 1) :
    ∃ x y z w : ℕ, 519 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 15, 17, 1, by norm_num, ⟨46, by norm_num⟩⟩
private theorem exists_520 (ho : 520 % 2 = 1) :
    ∃ x y z w : ℕ, 520 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_521 (ho : 521 % 2 = 1) :
    ∃ x y z w : ℕ, 521 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 14, 18, 0, by norm_num, ⟨47, by norm_num⟩⟩
private theorem exists_522 (ho : 522 % 2 = 1) :
    ∃ x y z w : ℕ, 522 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_523 (ho : 523 % 2 = 1) :
    ∃ x y z w : ℕ, 523 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 21, 0, 9, by norm_num, ⟨26, by norm_num⟩⟩
private theorem exists_524 (ho : 524 % 2 = 1) :
    ∃ x y z w : ℕ, 524 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_525 (ho : 525 % 2 = 1) :
    ∃ x y z w : ℕ, 525 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 16, 11, 12, by norm_num, ⟨15, by norm_num⟩⟩
private theorem exists_526 (ho : 526 % 2 = 1) :
    ∃ x y z w : ℕ, 526 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_527 (ho : 527 % 2 = 1) :
    ∃ x y z w : ℕ, 527 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨3, 13, 18, 5, by norm_num, ⟨44, by norm_num⟩⟩
private theorem exists_528 (ho : 528 % 2 = 1) :
    ∃ x y z w : ℕ, 528 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_529 (ho : 529 % 2 = 1) :
    ∃ x y z w : ℕ, 529 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 8, 20, 8, by norm_num, ⟨41, by norm_num⟩⟩
private theorem exists_530 (ho : 530 % 2 = 1) :
    ∃ x y z w : ℕ, 530 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_531 (ho : 531 % 2 = 1) :
    ∃ x y z w : ℕ, 531 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 13, 19, 1, by norm_num, ⟨48, by norm_num⟩⟩
private theorem exists_532 (ho : 532 % 2 = 1) :
    ∃ x y z w : ℕ, 532 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_533 (ho : 533 % 2 = 1) :
    ∃ x y z w : ℕ, 533 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨4, 18, 7, 12, by norm_num, ⟨9, by norm_num⟩⟩
private theorem exists_534 (ho : 534 % 2 = 1) :
    ∃ x y z w : ℕ, 534 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_535 (ho : 535 % 2 = 1) :
    ∃ x y z w : ℕ, 535 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 7, 17, 14, by norm_num, ⟨5, by norm_num⟩⟩
private theorem exists_536 (ho : 536 % 2 = 1) :
    ∃ x y z w : ℕ, 536 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_537 (ho : 537 % 2 = 1) :
    ∃ x y z w : ℕ, 537 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 6, 22, 4, by norm_num, ⟨49, by norm_num⟩⟩
private theorem exists_538 (ho : 538 % 2 = 1) :
    ∃ x y z w : ℕ, 538 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_539 (ho : 539 % 2 = 1) :
    ∃ x y z w : ℕ, 539 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨4, 17, 15, 3, by norm_num, ⟨44, by norm_num⟩⟩
private theorem exists_540 (ho : 540 % 2 = 1) :
    ∃ x y z w : ℕ, 540 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_541 (ho : 541 % 2 = 1) :
    ∃ x y z w : ℕ, 541 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 20, 11, 4, by norm_num, ⟨41, by norm_num⟩⟩
private theorem exists_542 (ho : 542 % 2 = 1) :
    ∃ x y z w : ℕ, 542 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_543 (ho : 543 % 2 = 1) :
    ∃ x y z w : ℕ, 543 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 21, 1, 10, by norm_num, ⟨23, by norm_num⟩⟩
private theorem exists_544 (ho : 544 % 2 = 1) :
    ∃ x y z w : ℕ, 544 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_545 (ho : 545 % 2 = 1) :
    ∃ x y z w : ℕ, 545 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 20, 0, 12, by norm_num, ⟨7, by norm_num⟩⟩
private theorem exists_546 (ho : 546 % 2 = 1) :
    ∃ x y z w : ℕ, 546 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_547 (ho : 547 % 2 = 1) :
    ∃ x y z w : ℕ, 547 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨4, 3, 21, 9, by norm_num, ⟨40, by norm_num⟩⟩
private theorem exists_548 (ho : 548 % 2 = 1) :
    ∃ x y z w : ℕ, 548 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_549 (ho : 549 % 2 = 1) :
    ∃ x y z w : ℕ, 549 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 14, 17, 8, by norm_num, ⟨39, by norm_num⟩⟩
private theorem exists_550 (ho : 550 % 2 = 1) :
    ∃ x y z w : ℕ, 550 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_551 (ho : 551 % 2 = 1) :
    ∃ x y z w : ℕ, 551 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨13, 11, 15, 6, by norm_num, ⟨37, by norm_num⟩⟩
private theorem exists_552 (ho : 552 % 2 = 1) :
    ∃ x y z w : ℕ, 552 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_553 (ho : 553 % 2 = 1) :
    ∃ x y z w : ℕ, 553 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 22, 2, 8, by norm_num, ⟨31, by norm_num⟩⟩
private theorem exists_554 (ho : 554 % 2 = 1) :
    ∃ x y z w : ℕ, 554 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_555 (ho : 555 % 2 = 1) :
    ∃ x y z w : ℕ, 555 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨4, 15, 17, 5, by norm_num, ⟨44, by norm_num⟩⟩
private theorem exists_556 (ho : 556 % 2 = 1) :
    ∃ x y z w : ℕ, 556 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_557 (ho : 557 % 2 = 1) :
    ∃ x y z w : ℕ, 557 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨8, 18, 5, 12, by norm_num, ⟨3, by norm_num⟩⟩
private theorem exists_558 (ho : 558 % 2 = 1) :
    ∃ x y z w : ℕ, 558 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_559 (ho : 559 % 2 = 1) :
    ∃ x y z w : ℕ, 559 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 17, 10, 13, by norm_num, ⟨4, by norm_num⟩⟩
private theorem exists_560 (ho : 560 % 2 = 1) :
    ∃ x y z w : ℕ, 560 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_561 (ho : 561 % 2 = 1) :
    ∃ x y z w : ℕ, 561 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 20, 11, 6, by norm_num, ⟨39, by norm_num⟩⟩
private theorem exists_562 (ho : 562 % 2 = 1) :
    ∃ x y z w : ℕ, 562 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_563 (ho : 563 % 2 = 1) :
    ∃ x y z w : ℕ, 563 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 17, 15, 7, by norm_num, ⟨40, by norm_num⟩⟩
private theorem exists_564 (ho : 564 % 2 = 1) :
    ∃ x y z w : ℕ, 564 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_565 (ho : 565 % 2 = 1) :
    ∃ x y z w : ℕ, 565 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨3, 6, 18, 14, by norm_num, ⟨13, by norm_num⟩⟩
private theorem exists_566 (ho : 566 % 2 = 1) :
    ∃ x y z w : ℕ, 566 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_567 (ho : 567 % 2 = 1) :
    ∃ x y z w : ℕ, 567 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 9, 17, 14, by norm_num, ⟨11, by norm_num⟩⟩
private theorem exists_568 (ho : 568 % 2 = 1) :
    ∃ x y z w : ℕ, 568 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_569 (ho : 569 % 2 = 1) :
    ∃ x y z w : ℕ, 569 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨5, 16, 12, 12, by norm_num, ⟨19, by norm_num⟩⟩
private theorem exists_570 (ho : 570 % 2 = 1) :
    ∃ x y z w : ℕ, 570 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_571 (ho : 571 % 2 = 1) :
    ∃ x y z w : ℕ, 571 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 21, 3, 11, by norm_num, ⟨20, by norm_num⟩⟩
private theorem exists_572 (ho : 572 % 2 = 1) :
    ∃ x y z w : ℕ, 572 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_573 (ho : 573 % 2 = 1) :
    ∃ x y z w : ℕ, 573 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 14, 16, 11, by norm_num, ⟨30, by norm_num⟩⟩
private theorem exists_574 (ho : 574 % 2 = 1) :
    ∃ x y z w : ℕ, 574 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_575 (ho : 575 % 2 = 1) :
    ∃ x y z w : ℕ, 575 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 11, 21, 3, by norm_num, ⟨50, by norm_num⟩⟩
private theorem exists_576 (ho : 576 % 2 = 1) :
    ∃ x y z w : ℕ, 576 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_577 (ho : 577 % 2 = 1) :
    ∃ x y z w : ℕ, 577 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 4, 19, 14, by norm_num, ⟨17, by norm_num⟩⟩
private theorem exists_578 (ho : 578 % 2 = 1) :
    ∃ x y z w : ℕ, 578 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_579 (ho : 579 % 2 = 1) :
    ∃ x y z w : ℕ, 579 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 17, 17, 1, by norm_num, ⟨48, by norm_num⟩⟩
private theorem exists_580 (ho : 580 % 2 = 1) :
    ∃ x y z w : ℕ, 580 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_581 (ho : 581 % 2 = 1) :
    ∃ x y z w : ℕ, 581 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 12, 17, 12, by norm_num, ⟨27, by norm_num⟩⟩
private theorem exists_582 (ho : 582 % 2 = 1) :
    ∃ x y z w : ℕ, 582 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_583 (ho : 583 % 2 = 1) :
    ∃ x y z w : ℕ, 583 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 11, 19, 10, by norm_num, ⟨37, by norm_num⟩⟩
private theorem exists_584 (ho : 584 % 2 = 1) :
    ∃ x y z w : ℕ, 584 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_585 (ho : 585 % 2 = 1) :
    ∃ x y z w : ℕ, 585 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨8, 6, 17, 14, by norm_num, ⟨7, by norm_num⟩⟩
private theorem exists_586 (ho : 586 % 2 = 1) :
    ∃ x y z w : ℕ, 586 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_587 (ho : 587 % 2 = 1) :
    ∃ x y z w : ℕ, 587 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 19, 12, 9, by norm_num, ⟨34, by norm_num⟩⟩
private theorem exists_588 (ho : 588 % 2 = 1) :
    ∃ x y z w : ℕ, 588 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_589 (ho : 589 % 2 = 1) :
    ∃ x y z w : ℕ, 589 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 14, 14, 14, by norm_num, ⟨1, by norm_num⟩⟩
private theorem exists_590 (ho : 590 % 2 = 1) :
    ∃ x y z w : ℕ, 590 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_591 (ho : 591 % 2 = 1) :
    ∃ x y z w : ℕ, 591 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 21, 5, 11, by norm_num, ⟨22, by norm_num⟩⟩
private theorem exists_592 (ho : 592 % 2 = 1) :
    ∃ x y z w : ℕ, 592 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_593 (ho : 593 % 2 = 1) :
    ∃ x y z w : ℕ, 593 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨3, 6, 22, 8, by norm_num, ⟨45, by norm_num⟩⟩
private theorem exists_594 (ho : 594 % 2 = 1) :
    ∃ x y z w : ℕ, 594 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_595 (ho : 595 % 2 = 1) :
    ∃ x y z w : ℕ, 595 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨3, 21, 9, 8, by norm_num, ⟨35, by norm_num⟩⟩
private theorem exists_596 (ho : 596 % 2 = 1) :
    ∃ x y z w : ℕ, 596 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_597 (ho : 597 % 2 = 1) :
    ∃ x y z w : ℕ, 597 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨3, 14, 14, 14, by norm_num, ⟨3, by norm_num⟩⟩
private theorem exists_598 (ho : 598 % 2 = 1) :
    ∃ x y z w : ℕ, 598 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_599 (ho : 599 % 2 = 1) :
    ∃ x y z w : ℕ, 599 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 3, 19, 15, by norm_num, ⟨6, by norm_num⟩⟩
private theorem exists_600 (ho : 600 % 2 = 1) :
    ∃ x y z w : ℕ, 600 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_block_301_320 (n : ℕ) (hlo : 301 ≤ n) (hhi : n ≤ 320) (ho : n % 2 = 1) :
    ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) := by
  interval_cases n
  · exact exists_301 ho
  · exact exists_302 ho
  · exact exists_303 ho
  · exact exists_304 ho
  · exact exists_305 ho
  · exact exists_306 ho
  · exact exists_307 ho
  · exact exists_308 ho
  · exact exists_309 ho
  · exact exists_310 ho
  · exact exists_311 ho
  · exact exists_312 ho
  · exact exists_313 ho
  · exact exists_314 ho
  · exact exists_315 ho
  · exact exists_316 ho
  · exact exists_317 ho
  · exact exists_318 ho
  · exact exists_319 ho
  · exact exists_320 ho
private theorem exists_block_321_340 (n : ℕ) (hlo : 321 ≤ n) (hhi : n ≤ 340) (ho : n % 2 = 1) :
    ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) := by
  interval_cases n
  · exact exists_321 ho
  · exact exists_322 ho
  · exact exists_323 ho
  · exact exists_324 ho
  · exact exists_325 ho
  · exact exists_326 ho
  · exact exists_327 ho
  · exact exists_328 ho
  · exact exists_329 ho
  · exact exists_330 ho
  · exact exists_331 ho
  · exact exists_332 ho
  · exact exists_333 ho
  · exact exists_334 ho
  · exact exists_335 ho
  · exact exists_336 ho
  · exact exists_337 ho
  · exact exists_338 ho
  · exact exists_339 ho
  · exact exists_340 ho
private theorem exists_block_341_360 (n : ℕ) (hlo : 341 ≤ n) (hhi : n ≤ 360) (ho : n % 2 = 1) :
    ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) := by
  interval_cases n
  · exact exists_341 ho
  · exact exists_342 ho
  · exact exists_343 ho
  · exact exists_344 ho
  · exact exists_345 ho
  · exact exists_346 ho
  · exact exists_347 ho
  · exact exists_348 ho
  · exact exists_349 ho
  · exact exists_350 ho
  · exact exists_351 ho
  · exact exists_352 ho
  · exact exists_353 ho
  · exact exists_354 ho
  · exact exists_355 ho
  · exact exists_356 ho
  · exact exists_357 ho
  · exact exists_358 ho
  · exact exists_359 ho
  · exact exists_360 ho
private theorem exists_block_361_380 (n : ℕ) (hlo : 361 ≤ n) (hhi : n ≤ 380) (ho : n % 2 = 1) :
    ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) := by
  interval_cases n
  · exact exists_361 ho
  · exact exists_362 ho
  · exact exists_363 ho
  · exact exists_364 ho
  · exact exists_365 ho
  · exact exists_366 ho
  · exact exists_367 ho
  · exact exists_368 ho
  · exact exists_369 ho
  · exact exists_370 ho
  · exact exists_371 ho
  · exact exists_372 ho
  · exact exists_373 ho
  · exact exists_374 ho
  · exact exists_375 ho
  · exact exists_376 ho
  · exact exists_377 ho
  · exact exists_378 ho
  · exact exists_379 ho
  · exact exists_380 ho
private theorem exists_block_381_400 (n : ℕ) (hlo : 381 ≤ n) (hhi : n ≤ 400) (ho : n % 2 = 1) :
    ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) := by
  interval_cases n
  · exact exists_381 ho
  · exact exists_382 ho
  · exact exists_383 ho
  · exact exists_384 ho
  · exact exists_385 ho
  · exact exists_386 ho
  · exact exists_387 ho
  · exact exists_388 ho
  · exact exists_389 ho
  · exact exists_390 ho
  · exact exists_391 ho
  · exact exists_392 ho
  · exact exists_393 ho
  · exact exists_394 ho
  · exact exists_395 ho
  · exact exists_396 ho
  · exact exists_397 ho
  · exact exists_398 ho
  · exact exists_399 ho
  · exact exists_400 ho
private theorem exists_block_401_420 (n : ℕ) (hlo : 401 ≤ n) (hhi : n ≤ 420) (ho : n % 2 = 1) :
    ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) := by
  interval_cases n
  · exact exists_401 ho
  · exact exists_402 ho
  · exact exists_403 ho
  · exact exists_404 ho
  · exact exists_405 ho
  · exact exists_406 ho
  · exact exists_407 ho
  · exact exists_408 ho
  · exact exists_409 ho
  · exact exists_410 ho
  · exact exists_411 ho
  · exact exists_412 ho
  · exact exists_413 ho
  · exact exists_414 ho
  · exact exists_415 ho
  · exact exists_416 ho
  · exact exists_417 ho
  · exact exists_418 ho
  · exact exists_419 ho
  · exact exists_420 ho
private theorem exists_block_421_440 (n : ℕ) (hlo : 421 ≤ n) (hhi : n ≤ 440) (ho : n % 2 = 1) :
    ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) := by
  interval_cases n
  · exact exists_421 ho
  · exact exists_422 ho
  · exact exists_423 ho
  · exact exists_424 ho
  · exact exists_425 ho
  · exact exists_426 ho
  · exact exists_427 ho
  · exact exists_428 ho
  · exact exists_429 ho
  · exact exists_430 ho
  · exact exists_431 ho
  · exact exists_432 ho
  · exact exists_433 ho
  · exact exists_434 ho
  · exact exists_435 ho
  · exact exists_436 ho
  · exact exists_437 ho
  · exact exists_438 ho
  · exact exists_439 ho
  · exact exists_440 ho
private theorem exists_block_441_460 (n : ℕ) (hlo : 441 ≤ n) (hhi : n ≤ 460) (ho : n % 2 = 1) :
    ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) := by
  interval_cases n
  · exact exists_441 ho
  · exact exists_442 ho
  · exact exists_443 ho
  · exact exists_444 ho
  · exact exists_445 ho
  · exact exists_446 ho
  · exact exists_447 ho
  · exact exists_448 ho
  · exact exists_449 ho
  · exact exists_450 ho
  · exact exists_451 ho
  · exact exists_452 ho
  · exact exists_453 ho
  · exact exists_454 ho
  · exact exists_455 ho
  · exact exists_456 ho
  · exact exists_457 ho
  · exact exists_458 ho
  · exact exists_459 ho
  · exact exists_460 ho
private theorem exists_block_461_480 (n : ℕ) (hlo : 461 ≤ n) (hhi : n ≤ 480) (ho : n % 2 = 1) :
    ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) := by
  interval_cases n
  · exact exists_461 ho
  · exact exists_462 ho
  · exact exists_463 ho
  · exact exists_464 ho
  · exact exists_465 ho
  · exact exists_466 ho
  · exact exists_467 ho
  · exact exists_468 ho
  · exact exists_469 ho
  · exact exists_470 ho
  · exact exists_471 ho
  · exact exists_472 ho
  · exact exists_473 ho
  · exact exists_474 ho
  · exact exists_475 ho
  · exact exists_476 ho
  · exact exists_477 ho
  · exact exists_478 ho
  · exact exists_479 ho
  · exact exists_480 ho
private theorem exists_block_481_500 (n : ℕ) (hlo : 481 ≤ n) (hhi : n ≤ 500) (ho : n % 2 = 1) :
    ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) := by
  interval_cases n
  · exact exists_481 ho
  · exact exists_482 ho
  · exact exists_483 ho
  · exact exists_484 ho
  · exact exists_485 ho
  · exact exists_486 ho
  · exact exists_487 ho
  · exact exists_488 ho
  · exact exists_489 ho
  · exact exists_490 ho
  · exact exists_491 ho
  · exact exists_492 ho
  · exact exists_493 ho
  · exact exists_494 ho
  · exact exists_495 ho
  · exact exists_496 ho
  · exact exists_497 ho
  · exact exists_498 ho
  · exact exists_499 ho
  · exact exists_500 ho
private theorem exists_block_501_520 (n : ℕ) (hlo : 501 ≤ n) (hhi : n ≤ 520) (ho : n % 2 = 1) :
    ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) := by
  interval_cases n
  · exact exists_501 ho
  · exact exists_502 ho
  · exact exists_503 ho
  · exact exists_504 ho
  · exact exists_505 ho
  · exact exists_506 ho
  · exact exists_507 ho
  · exact exists_508 ho
  · exact exists_509 ho
  · exact exists_510 ho
  · exact exists_511 ho
  · exact exists_512 ho
  · exact exists_513 ho
  · exact exists_514 ho
  · exact exists_515 ho
  · exact exists_516 ho
  · exact exists_517 ho
  · exact exists_518 ho
  · exact exists_519 ho
  · exact exists_520 ho
private theorem exists_block_521_540 (n : ℕ) (hlo : 521 ≤ n) (hhi : n ≤ 540) (ho : n % 2 = 1) :
    ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) := by
  interval_cases n
  · exact exists_521 ho
  · exact exists_522 ho
  · exact exists_523 ho
  · exact exists_524 ho
  · exact exists_525 ho
  · exact exists_526 ho
  · exact exists_527 ho
  · exact exists_528 ho
  · exact exists_529 ho
  · exact exists_530 ho
  · exact exists_531 ho
  · exact exists_532 ho
  · exact exists_533 ho
  · exact exists_534 ho
  · exact exists_535 ho
  · exact exists_536 ho
  · exact exists_537 ho
  · exact exists_538 ho
  · exact exists_539 ho
  · exact exists_540 ho
private theorem exists_block_541_560 (n : ℕ) (hlo : 541 ≤ n) (hhi : n ≤ 560) (ho : n % 2 = 1) :
    ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) := by
  interval_cases n
  · exact exists_541 ho
  · exact exists_542 ho
  · exact exists_543 ho
  · exact exists_544 ho
  · exact exists_545 ho
  · exact exists_546 ho
  · exact exists_547 ho
  · exact exists_548 ho
  · exact exists_549 ho
  · exact exists_550 ho
  · exact exists_551 ho
  · exact exists_552 ho
  · exact exists_553 ho
  · exact exists_554 ho
  · exact exists_555 ho
  · exact exists_556 ho
  · exact exists_557 ho
  · exact exists_558 ho
  · exact exists_559 ho
  · exact exists_560 ho
private theorem exists_block_561_580 (n : ℕ) (hlo : 561 ≤ n) (hhi : n ≤ 580) (ho : n % 2 = 1) :
    ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) := by
  interval_cases n
  · exact exists_561 ho
  · exact exists_562 ho
  · exact exists_563 ho
  · exact exists_564 ho
  · exact exists_565 ho
  · exact exists_566 ho
  · exact exists_567 ho
  · exact exists_568 ho
  · exact exists_569 ho
  · exact exists_570 ho
  · exact exists_571 ho
  · exact exists_572 ho
  · exact exists_573 ho
  · exact exists_574 ho
  · exact exists_575 ho
  · exact exists_576 ho
  · exact exists_577 ho
  · exact exists_578 ho
  · exact exists_579 ho
  · exact exists_580 ho
private theorem exists_block_581_600 (n : ℕ) (hlo : 581 ≤ n) (hhi : n ≤ 600) (ho : n % 2 = 1) :
    ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) := by
  interval_cases n
  · exact exists_581 ho
  · exact exists_582 ho
  · exact exists_583 ho
  · exact exists_584 ho
  · exact exists_585 ho
  · exact exists_586 ho
  · exact exists_587 ho
  · exact exists_588 ho
  · exact exists_589 ho
  · exact exists_590 ho
  · exact exists_591 ho
  · exact exists_592 ho
  · exact exists_593 ho
  · exact exists_594 ho
  · exact exists_595 ho
  · exact exists_596 ho
  · exact exists_597 ho
  · exact exists_598 ho
  · exact exists_599 ho
  · exact exists_600 ho

private theorem exists_of_range (n : ℕ) (hn : 300 < n) (hN : n ≤ 600) (ho : n % 2 = 1) :
    ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) := by
  rcases Nat.lt_or_ge n 321 with h321 | h321
  · exact exists_block_301_320 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h321) ho
  rcases Nat.lt_or_ge n 341 with h341 | h341
  · exact exists_block_321_340 n h321 (Nat.lt_succ_iff.mp h341) ho
  rcases Nat.lt_or_ge n 361 with h361 | h361
  · exact exists_block_341_360 n h341 (Nat.lt_succ_iff.mp h361) ho
  rcases Nat.lt_or_ge n 381 with h381 | h381
  · exact exists_block_361_380 n h361 (Nat.lt_succ_iff.mp h381) ho
  rcases Nat.lt_or_ge n 401 with h401 | h401
  · exact exists_block_381_400 n h381 (Nat.lt_succ_iff.mp h401) ho
  rcases Nat.lt_or_ge n 421 with h421 | h421
  · exact exists_block_401_420 n h401 (Nat.lt_succ_iff.mp h421) ho
  rcases Nat.lt_or_ge n 441 with h441 | h441
  · exact exists_block_421_440 n h421 (Nat.lt_succ_iff.mp h441) ho
  rcases Nat.lt_or_ge n 461 with h461 | h461
  · exact exists_block_441_460 n h441 (Nat.lt_succ_iff.mp h461) ho
  rcases Nat.lt_or_ge n 481 with h481 | h481
  · exact exists_block_461_480 n h461 (Nat.lt_succ_iff.mp h481) ho
  rcases Nat.lt_or_ge n 501 with h501 | h501
  · exact exists_block_481_500 n h481 (Nat.lt_succ_iff.mp h501) ho
  rcases Nat.lt_or_ge n 521 with h521 | h521
  · exact exists_block_501_520 n h501 (Nat.lt_succ_iff.mp h521) ho
  rcases Nat.lt_or_ge n 541 with h541 | h541
  · exact exists_block_521_540 n h521 (Nat.lt_succ_iff.mp h541) ho
  rcases Nat.lt_or_ge n 561 with h561 | h561
  · exact exists_block_541_560 n h541 (Nat.lt_succ_iff.mp h561) ho
  rcases Nat.lt_or_ge n 581 with h581 | h581
  · exact exists_block_561_580 n h561 (Nat.lt_succ_iff.mp h581) ho
  exact exists_block_581_600 n h581 hN ho

def H1 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 600 → n % 2 = 1 →
    ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ)

def H2 : Prop :=
  ∀ n : ℕ, 600 < n → n % 2 = 1 →
    ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ)

theorem H1_holds : H1 := by
  intro n hn hN ho
  exact exists_of_range n hn hN ho

theorem main : H1 → H2 → OMA.R_oeis_a271778_R1_H2_R1.H1 := by
  intro h1 h2 n hn ho
  rcases Nat.lt_or_ge 600 n with h | h
  · exact h2 n h ho
  · exact h1 n hn h ho

end OMA.R_oeis_a271778_R1_H2_R1_H1_R1
