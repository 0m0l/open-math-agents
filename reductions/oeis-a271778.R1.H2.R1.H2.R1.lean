import OMAReductions.R_oeis_a271778_R1_H2_R1
import Mathlib

/-
  Every n with 300 < n ≤ 900 satisfies the leftover claim H2 of oeis-a271778.R1.H2.R1, by explicit witnesses.
  The leftover is every n > 900.
-/

namespace OMA.R_oeis_a271778_R1_H2_R1_H2_R1

private theorem exists_301 (ho : 301 % 4 = 2) :
    ∃ x y z w : ℕ, 301 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_302 (ho : 302 % 4 = 2) :
    ∃ x y z w : ℕ, 302 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨4, 14, 3, 9, by norm_num, ⟨1, by norm_num⟩⟩
private theorem exists_303 (ho : 303 % 4 = 2) :
    ∃ x y z w : ℕ, 303 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_304 (ho : 304 % 4 = 2) :
    ∃ x y z w : ℕ, 304 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_305 (ho : 305 % 4 = 2) :
    ∃ x y z w : ℕ, 305 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_306 (ho : 306 % 4 = 2) :
    ∃ x y z w : ℕ, 306 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 3, 17, 2, by norm_num, ⟨38, by norm_num⟩⟩
private theorem exists_307 (ho : 307 % 4 = 2) :
    ∃ x y z w : ℕ, 307 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_308 (ho : 308 % 4 = 2) :
    ∃ x y z w : ℕ, 308 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_309 (ho : 309 % 4 = 2) :
    ∃ x y z w : ℕ, 309 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_310 (ho : 310 % 4 = 2) :
    ∃ x y z w : ℕ, 310 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 6, 15, 7, by norm_num, ⟨29, by norm_num⟩⟩
private theorem exists_311 (ho : 311 % 4 = 2) :
    ∃ x y z w : ℕ, 311 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_312 (ho : 312 % 4 = 2) :
    ∃ x y z w : ℕ, 312 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_313 (ho : 313 % 4 = 2) :
    ∃ x y z w : ℕ, 313 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_314 (ho : 314 % 4 = 2) :
    ∃ x y z w : ℕ, 314 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 9, 13, 8, by norm_num, ⟨24, by norm_num⟩⟩
private theorem exists_315 (ho : 315 % 4 = 2) :
    ∃ x y z w : ℕ, 315 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_316 (ho : 316 % 4 = 2) :
    ∃ x y z w : ℕ, 316 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_317 (ho : 317 % 4 = 2) :
    ∃ x y z w : ℕ, 317 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_318 (ho : 318 % 4 = 2) :
    ∃ x y z w : ℕ, 318 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨4, 9, 11, 10, by norm_num, ⟨8, by norm_num⟩⟩
private theorem exists_319 (ho : 319 % 4 = 2) :
    ∃ x y z w : ℕ, 319 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_320 (ho : 320 % 4 = 2) :
    ∃ x y z w : ℕ, 320 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_321 (ho : 321 % 4 = 2) :
    ∃ x y z w : ℕ, 321 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_322 (ho : 322 % 4 = 2) :
    ∃ x y z w : ℕ, 322 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 2, 14, 11, by norm_num, ⟨5, by norm_num⟩⟩
private theorem exists_323 (ho : 323 % 4 = 2) :
    ∃ x y z w : ℕ, 323 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_324 (ho : 324 % 4 = 2) :
    ∃ x y z w : ℕ, 324 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_325 (ho : 325 % 4 = 2) :
    ∃ x y z w : ℕ, 325 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_326 (ho : 326 % 4 = 2) :
    ∃ x y z w : ℕ, 326 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 4, 15, 9, by norm_num, ⟨23, by norm_num⟩⟩
private theorem exists_327 (ho : 327 % 4 = 2) :
    ∃ x y z w : ℕ, 327 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_328 (ho : 328 % 4 = 2) :
    ∃ x y z w : ℕ, 328 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_329 (ho : 329 % 4 = 2) :
    ∃ x y z w : ℕ, 329 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_330 (ho : 330 % 4 = 2) :
    ∃ x y z w : ℕ, 330 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨3, 10, 14, 5, by norm_num, ⟨33, by norm_num⟩⟩
private theorem exists_331 (ho : 331 % 4 = 2) :
    ∃ x y z w : ℕ, 331 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_332 (ho : 332 % 4 = 2) :
    ∃ x y z w : ℕ, 332 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_333 (ho : 333 % 4 = 2) :
    ∃ x y z w : ℕ, 333 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_334 (ho : 334 % 4 = 2) :
    ∃ x y z w : ℕ, 334 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨5, 17, 2, 4, by norm_num, ⟨28, by norm_num⟩⟩
private theorem exists_335 (ho : 335 % 4 = 2) :
    ∃ x y z w : ℕ, 335 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_336 (ho : 336 % 4 = 2) :
    ∃ x y z w : ℕ, 336 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_337 (ho : 337 % 4 = 2) :
    ∃ x y z w : ℕ, 337 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_338 (ho : 338 % 4 = 2) :
    ∃ x y z w : ℕ, 338 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 16, 0, 9, by norm_num, ⟨11, by norm_num⟩⟩
private theorem exists_339 (ho : 339 % 4 = 2) :
    ∃ x y z w : ℕ, 339 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_340 (ho : 340 % 4 = 2) :
    ∃ x y z w : ℕ, 340 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_341 (ho : 341 % 4 = 2) :
    ∃ x y z w : ℕ, 341 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_342 (ho : 342 % 4 = 2) :
    ∃ x y z w : ℕ, 342 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨3, 13, 8, 10, by norm_num, ⟨6, by norm_num⟩⟩
private theorem exists_343 (ho : 343 % 4 = 2) :
    ∃ x y z w : ℕ, 343 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_344 (ho : 344 % 4 = 2) :
    ∃ x y z w : ℕ, 344 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_345 (ho : 345 % 4 = 2) :
    ∃ x y z w : ℕ, 345 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_346 (ho : 346 % 4 = 2) :
    ∃ x y z w : ℕ, 346 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨5, 2, 14, 11, by norm_num, ⟨7, by norm_num⟩⟩
private theorem exists_347 (ho : 347 % 4 = 2) :
    ∃ x y z w : ℕ, 347 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_348 (ho : 348 % 4 = 2) :
    ∃ x y z w : ℕ, 348 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_349 (ho : 349 % 4 = 2) :
    ∃ x y z w : ℕ, 349 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_350 (ho : 350 % 4 = 2) :
    ∃ x y z w : ℕ, 350 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 2, 15, 11, by norm_num, ⟨13, by norm_num⟩⟩
private theorem exists_351 (ho : 351 % 4 = 2) :
    ∃ x y z w : ℕ, 351 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_352 (ho : 352 % 4 = 2) :
    ∃ x y z w : ℕ, 352 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_353 (ho : 353 % 4 = 2) :
    ∃ x y z w : ℕ, 353 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_354 (ho : 354 % 4 = 2) :
    ∃ x y z w : ℕ, 354 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 6, 14, 11, by norm_num, ⟨11, by norm_num⟩⟩
private theorem exists_355 (ho : 355 % 4 = 2) :
    ∃ x y z w : ℕ, 355 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_356 (ho : 356 % 4 = 2) :
    ∃ x y z w : ℕ, 356 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_357 (ho : 357 % 4 = 2) :
    ∃ x y z w : ℕ, 357 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_358 (ho : 358 % 4 = 2) :
    ∃ x y z w : ℕ, 358 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 1, 16, 10, by norm_num, ⟨22, by norm_num⟩⟩
private theorem exists_359 (ho : 359 % 4 = 2) :
    ∃ x y z w : ℕ, 359 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_360 (ho : 360 % 4 = 2) :
    ∃ x y z w : ℕ, 360 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_361 (ho : 361 % 4 = 2) :
    ∃ x y z w : ℕ, 361 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_362 (ho : 362 % 4 = 2) :
    ∃ x y z w : ℕ, 362 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 17, 3, 8, by norm_num, ⟨20, by norm_num⟩⟩
private theorem exists_363 (ho : 363 % 4 = 2) :
    ∃ x y z w : ℕ, 363 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_364 (ho : 364 % 4 = 2) :
    ∃ x y z w : ℕ, 364 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_365 (ho : 365 % 4 = 2) :
    ∃ x y z w : ℕ, 365 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_366 (ho : 366 % 4 = 2) :
    ∃ x y z w : ℕ, 366 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 15, 11, 4, by norm_num, ⟨34, by norm_num⟩⟩
private theorem exists_367 (ho : 367 % 4 = 2) :
    ∃ x y z w : ℕ, 367 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_368 (ho : 368 % 4 = 2) :
    ∃ x y z w : ℕ, 368 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_369 (ho : 369 % 4 = 2) :
    ∃ x y z w : ℕ, 369 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_370 (ho : 370 % 4 = 2) :
    ∃ x y z w : ℕ, 370 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨3, 15, 6, 10, by norm_num, ⟨8, by norm_num⟩⟩
private theorem exists_371 (ho : 371 % 4 = 2) :
    ∃ x y z w : ℕ, 371 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_372 (ho : 372 % 4 = 2) :
    ∃ x y z w : ℕ, 372 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_373 (ho : 373 % 4 = 2) :
    ∃ x y z w : ℕ, 373 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_374 (ho : 374 % 4 = 2) :
    ∃ x y z w : ℕ, 374 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨4, 14, 9, 9, by norm_num, ⟨19, by norm_num⟩⟩
private theorem exists_375 (ho : 375 % 4 = 2) :
    ∃ x y z w : ℕ, 375 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_376 (ho : 376 % 4 = 2) :
    ∃ x y z w : ℕ, 376 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_377 (ho : 377 % 4 = 2) :
    ∃ x y z w : ℕ, 377 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_378 (ho : 378 % 4 = 2) :
    ∃ x y z w : ℕ, 378 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 3, 15, 12, by norm_num, ⟨0, by norm_num⟩⟩
private theorem exists_379 (ho : 379 % 4 = 2) :
    ∃ x y z w : ℕ, 379 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_380 (ho : 380 % 4 = 2) :
    ∃ x y z w : ℕ, 380 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_381 (ho : 381 % 4 = 2) :
    ∃ x y z w : ℕ, 381 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_382 (ho : 382 % 4 = 2) :
    ∃ x y z w : ℕ, 382 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 18, 3, 7, by norm_num, ⟨25, by norm_num⟩⟩
private theorem exists_383 (ho : 383 % 4 = 2) :
    ∃ x y z w : ℕ, 383 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_384 (ho : 384 % 4 = 2) :
    ∃ x y z w : ℕ, 384 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_385 (ho : 385 % 4 = 2) :
    ∃ x y z w : ℕ, 385 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_386 (ho : 386 % 4 = 2) :
    ∃ x y z w : ℕ, 386 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨5, 17, 6, 6, by norm_num, ⟨28, by norm_num⟩⟩
private theorem exists_387 (ho : 387 % 4 = 2) :
    ∃ x y z w : ℕ, 387 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_388 (ho : 388 % 4 = 2) :
    ∃ x y z w : ℕ, 388 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_389 (ho : 389 % 4 = 2) :
    ∃ x y z w : ℕ, 389 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_390 (ho : 390 % 4 = 2) :
    ∃ x y z w : ℕ, 390 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 15, 8, 10, by norm_num, ⟨14, by norm_num⟩⟩
private theorem exists_391 (ho : 391 % 4 = 2) :
    ∃ x y z w : ℕ, 391 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_392 (ho : 392 % 4 = 2) :
    ∃ x y z w : ℕ, 392 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_393 (ho : 393 % 4 = 2) :
    ∃ x y z w : ℕ, 393 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_394 (ho : 394 % 4 = 2) :
    ∃ x y z w : ℕ, 394 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 4, 16, 11, by norm_num, ⟨19, by norm_num⟩⟩
private theorem exists_395 (ho : 395 % 4 = 2) :
    ∃ x y z w : ℕ, 395 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_396 (ho : 396 % 4 = 2) :
    ∃ x y z w : ℕ, 396 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_397 (ho : 397 % 4 = 2) :
    ∃ x y z w : ℕ, 397 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_398 (ho : 398 % 4 = 2) :
    ∃ x y z w : ℕ, 398 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 13, 15, 2, by norm_num, ⟨40, by norm_num⟩⟩
private theorem exists_399 (ho : 399 % 4 = 2) :
    ∃ x y z w : ℕ, 399 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_400 (ho : 400 % 4 = 2) :
    ∃ x y z w : ℕ, 400 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_401 (ho : 401 % 4 = 2) :
    ∃ x y z w : ℕ, 401 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_402 (ho : 402 % 4 = 2) :
    ∃ x y z w : ℕ, 402 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 16, 8, 9, by norm_num, ⟨21, by norm_num⟩⟩
private theorem exists_403 (ho : 403 % 4 = 2) :
    ∃ x y z w : ℕ, 403 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_404 (ho : 404 % 4 = 2) :
    ∃ x y z w : ℕ, 404 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_405 (ho : 405 % 4 = 2) :
    ∃ x y z w : ℕ, 405 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_406 (ho : 406 % 4 = 2) :
    ∃ x y z w : ℕ, 406 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 18, 9, 1, by norm_num, ⟨37, by norm_num⟩⟩
private theorem exists_407 (ho : 407 % 4 = 2) :
    ∃ x y z w : ℕ, 407 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_408 (ho : 408 % 4 = 2) :
    ∃ x y z w : ℕ, 408 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_409 (ho : 409 % 4 = 2) :
    ∃ x y z w : ℕ, 409 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_410 (ho : 410 % 4 = 2) :
    ∃ x y z w : ℕ, 410 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨4, 5, 15, 12, by norm_num, ⟨8, by norm_num⟩⟩
private theorem exists_411 (ho : 411 % 4 = 2) :
    ∃ x y z w : ℕ, 411 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_412 (ho : 412 % 4 = 2) :
    ∃ x y z w : ℕ, 412 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_413 (ho : 413 % 4 = 2) :
    ∃ x y z w : ℕ, 413 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_414 (ho : 414 % 4 = 2) :
    ∃ x y z w : ℕ, 414 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 19, 7, 2, by norm_num, ⟨36, by norm_num⟩⟩
private theorem exists_415 (ho : 415 % 4 = 2) :
    ∃ x y z w : ℕ, 415 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_416 (ho : 416 % 4 = 2) :
    ∃ x y z w : ℕ, 416 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_417 (ho : 417 % 4 = 2) :
    ∃ x y z w : ℕ, 417 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_418 (ho : 418 % 4 = 2) :
    ∃ x y z w : ℕ, 418 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 14, 10, 11, by norm_num, ⟨11, by norm_num⟩⟩
private theorem exists_419 (ho : 419 % 4 = 2) :
    ∃ x y z w : ℕ, 419 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_420 (ho : 420 % 4 = 2) :
    ∃ x y z w : ℕ, 420 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_421 (ho : 421 % 4 = 2) :
    ∃ x y z w : ℕ, 421 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_422 (ho : 422 % 4 = 2) :
    ∃ x y z w : ℕ, 422 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 16, 9, 9, by norm_num, ⟨23, by norm_num⟩⟩
private theorem exists_423 (ho : 423 % 4 = 2) :
    ∃ x y z w : ℕ, 423 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_424 (ho : 424 % 4 = 2) :
    ∃ x y z w : ℕ, 424 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_425 (ho : 425 % 4 = 2) :
    ∃ x y z w : ℕ, 425 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_426 (ho : 426 % 4 = 2) :
    ∃ x y z w : ℕ, 426 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 1, 19, 8, by norm_num, ⟨36, by norm_num⟩⟩
private theorem exists_427 (ho : 427 % 4 = 2) :
    ∃ x y z w : ℕ, 427 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_428 (ho : 428 % 4 = 2) :
    ∃ x y z w : ℕ, 428 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_429 (ho : 429 % 4 = 2) :
    ∃ x y z w : ℕ, 429 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_430 (ho : 430 % 4 = 2) :
    ∃ x y z w : ℕ, 430 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 4, 17, 11, by norm_num, ⟨23, by norm_num⟩⟩
private theorem exists_431 (ho : 431 % 4 = 2) :
    ∃ x y z w : ℕ, 431 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_432 (ho : 432 % 4 = 2) :
    ∃ x y z w : ℕ, 432 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_433 (ho : 433 % 4 = 2) :
    ∃ x y z w : ℕ, 433 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_434 (ho : 434 % 4 = 2) :
    ∃ x y z w : ℕ, 434 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 10, 18, 3, by norm_num, ⟨43, by norm_num⟩⟩
private theorem exists_435 (ho : 435 % 4 = 2) :
    ∃ x y z w : ℕ, 435 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_436 (ho : 436 % 4 = 2) :
    ∃ x y z w : ℕ, 436 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_437 (ho : 437 % 4 = 2) :
    ∃ x y z w : ℕ, 437 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_438 (ho : 438 % 4 = 2) :
    ∃ x y z w : ℕ, 438 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 14, 11, 11, by norm_num, ⟨15, by norm_num⟩⟩
private theorem exists_439 (ho : 439 % 4 = 2) :
    ∃ x y z w : ℕ, 439 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_440 (ho : 440 % 4 = 2) :
    ∃ x y z w : ℕ, 440 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_441 (ho : 441 % 4 = 2) :
    ∃ x y z w : ℕ, 441 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_442 (ho : 442 % 4 = 2) :
    ∃ x y z w : ℕ, 442 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 4, 20, 5, by norm_num, ⟨43, by norm_num⟩⟩
private theorem exists_443 (ho : 443 % 4 = 2) :
    ∃ x y z w : ℕ, 443 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_444 (ho : 444 % 4 = 2) :
    ∃ x y z w : ℕ, 444 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_445 (ho : 445 % 4 = 2) :
    ∃ x y z w : ℕ, 445 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_446 (ho : 446 % 4 = 2) :
    ∃ x y z w : ℕ, 446 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 2, 21, 1, by norm_num, ⟨47, by norm_num⟩⟩
private theorem exists_447 (ho : 447 % 4 = 2) :
    ∃ x y z w : ℕ, 447 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_448 (ho : 448 % 4 = 2) :
    ∃ x y z w : ℕ, 448 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_449 (ho : 449 % 4 = 2) :
    ∃ x y z w : ℕ, 449 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_450 (ho : 450 % 4 = 2) :
    ∃ x y z w : ℕ, 450 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 18, 2, 11, by norm_num, ⟨5, by norm_num⟩⟩
private theorem exists_451 (ho : 451 % 4 = 2) :
    ∃ x y z w : ℕ, 451 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_452 (ho : 452 % 4 = 2) :
    ∃ x y z w : ℕ, 452 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_453 (ho : 453 % 4 = 2) :
    ∃ x y z w : ℕ, 453 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_454 (ho : 454 % 4 = 2) :
    ∃ x y z w : ℕ, 454 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 18, 3, 11, by norm_num, ⟨7, by norm_num⟩⟩
private theorem exists_455 (ho : 455 % 4 = 2) :
    ∃ x y z w : ℕ, 455 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_456 (ho : 456 % 4 = 2) :
    ∃ x y z w : ℕ, 456 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_457 (ho : 457 % 4 = 2) :
    ∃ x y z w : ℕ, 457 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_458 (ho : 458 % 4 = 2) :
    ∃ x y z w : ℕ, 458 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨8, 9, 13, 12, by norm_num, ⟨0, by norm_num⟩⟩
private theorem exists_459 (ho : 459 % 4 = 2) :
    ∃ x y z w : ℕ, 459 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_460 (ho : 460 % 4 = 2) :
    ∃ x y z w : ℕ, 460 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_461 (ho : 461 % 4 = 2) :
    ∃ x y z w : ℕ, 461 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_462 (ho : 462 % 4 = 2) :
    ∃ x y z w : ℕ, 462 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 12, 17, 5, by norm_num, ⟨41, by norm_num⟩⟩
private theorem exists_463 (ho : 463 % 4 = 2) :
    ∃ x y z w : ℕ, 463 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_464 (ho : 464 % 4 = 2) :
    ∃ x y z w : ℕ, 464 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_465 (ho : 465 % 4 = 2) :
    ∃ x y z w : ℕ, 465 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_466 (ho : 466 % 4 = 2) :
    ∃ x y z w : ℕ, 466 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨5, 4, 16, 13, by norm_num, ⟨1, by norm_num⟩⟩
private theorem exists_467 (ho : 467 % 4 = 2) :
    ∃ x y z w : ℕ, 467 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_468 (ho : 468 % 4 = 2) :
    ∃ x y z w : ℕ, 468 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_469 (ho : 469 % 4 = 2) :
    ∃ x y z w : ℕ, 469 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_470 (ho : 470 % 4 = 2) :
    ∃ x y z w : ℕ, 470 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨4, 18, 11, 3, by norm_num, ⟨39, by norm_num⟩⟩
private theorem exists_471 (ho : 471 % 4 = 2) :
    ∃ x y z w : ℕ, 471 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_472 (ho : 472 % 4 = 2) :
    ∃ x y z w : ℕ, 472 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_473 (ho : 473 % 4 = 2) :
    ∃ x y z w : ℕ, 473 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_474 (ho : 474 % 4 = 2) :
    ∃ x y z w : ℕ, 474 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 11, 17, 8, by norm_num, ⟨36, by norm_num⟩⟩
private theorem exists_475 (ho : 475 % 4 = 2) :
    ∃ x y z w : ℕ, 475 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_476 (ho : 476 % 4 = 2) :
    ∃ x y z w : ℕ, 476 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_477 (ho : 477 % 4 = 2) :
    ∃ x y z w : ℕ, 477 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_478 (ho : 478 % 4 = 2) :
    ∃ x y z w : ℕ, 478 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 7, 19, 8, by norm_num, ⟨38, by norm_num⟩⟩
private theorem exists_479 (ho : 479 % 4 = 2) :
    ∃ x y z w : ℕ, 479 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_480 (ho : 480 % 4 = 2) :
    ∃ x y z w : ℕ, 480 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_481 (ho : 481 % 4 = 2) :
    ∃ x y z w : ℕ, 481 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_482 (ho : 482 % 4 = 2) :
    ∃ x y z w : ℕ, 482 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 16, 12, 9, by norm_num, ⟨29, by norm_num⟩⟩
private theorem exists_483 (ho : 483 % 4 = 2) :
    ∃ x y z w : ℕ, 483 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_484 (ho : 484 % 4 = 2) :
    ∃ x y z w : ℕ, 484 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_485 (ho : 485 % 4 = 2) :
    ∃ x y z w : ℕ, 485 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_486 (ho : 486 % 4 = 2) :
    ∃ x y z w : ℕ, 486 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 14, 17, 1, by norm_num, ⟨45, by norm_num⟩⟩
private theorem exists_487 (ho : 487 % 4 = 2) :
    ∃ x y z w : ℕ, 487 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_488 (ho : 488 % 4 = 2) :
    ∃ x y z w : ℕ, 488 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_489 (ho : 489 % 4 = 2) :
    ∃ x y z w : ℕ, 489 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_490 (ho : 490 % 4 = 2) :
    ∃ x y z w : ℕ, 490 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 8, 16, 13, by norm_num, ⟨11, by norm_num⟩⟩
private theorem exists_491 (ho : 491 % 4 = 2) :
    ∃ x y z w : ℕ, 491 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_492 (ho : 492 % 4 = 2) :
    ∃ x y z w : ℕ, 492 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_493 (ho : 493 % 4 = 2) :
    ∃ x y z w : ℕ, 493 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_494 (ho : 494 % 4 = 2) :
    ∃ x y z w : ℕ, 494 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨4, 1, 21, 6, by norm_num, ⟨44, by norm_num⟩⟩
private theorem exists_495 (ho : 495 % 4 = 2) :
    ∃ x y z w : ℕ, 495 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_496 (ho : 496 % 4 = 2) :
    ∃ x y z w : ℕ, 496 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_497 (ho : 497 % 4 = 2) :
    ∃ x y z w : ℕ, 497 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_498 (ho : 498 % 4 = 2) :
    ∃ x y z w : ℕ, 498 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 9, 20, 4, by norm_num, ⟨46, by norm_num⟩⟩
private theorem exists_499 (ho : 499 % 4 = 2) :
    ∃ x y z w : ℕ, 499 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_500 (ho : 500 % 4 = 2) :
    ∃ x y z w : ℕ, 500 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_501 (ho : 501 % 4 = 2) :
    ∃ x y z w : ℕ, 501 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_502 (ho : 502 % 4 = 2) :
    ∃ x y z w : ℕ, 502 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨8, 14, 11, 11, by norm_num, ⟨17, by norm_num⟩⟩
private theorem exists_503 (ho : 503 % 4 = 2) :
    ∃ x y z w : ℕ, 503 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_504 (ho : 504 % 4 = 2) :
    ∃ x y z w : ℕ, 504 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_505 (ho : 505 % 4 = 2) :
    ∃ x y z w : ℕ, 505 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_506 (ho : 506 % 4 = 2) :
    ∃ x y z w : ℕ, 506 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨3, 2, 18, 13, by norm_num, ⟨17, by norm_num⟩⟩
private theorem exists_507 (ho : 507 % 4 = 2) :
    ∃ x y z w : ℕ, 507 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_508 (ho : 508 % 4 = 2) :
    ∃ x y z w : ℕ, 508 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_509 (ho : 509 % 4 = 2) :
    ∃ x y z w : ℕ, 509 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_510 (ho : 510 % 4 = 2) :
    ∃ x y z w : ℕ, 510 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 21, 7, 4, by norm_num, ⟨38, by norm_num⟩⟩
private theorem exists_511 (ho : 511 % 4 = 2) :
    ∃ x y z w : ℕ, 511 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_512 (ho : 512 % 4 = 2) :
    ∃ x y z w : ℕ, 512 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_513 (ho : 513 % 4 = 2) :
    ∃ x y z w : ℕ, 513 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_514 (ho : 514 % 4 = 2) :
    ∃ x y z w : ℕ, 514 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 7, 19, 10, by norm_num, ⟨34, by norm_num⟩⟩
private theorem exists_515 (ho : 515 % 4 = 2) :
    ∃ x y z w : ℕ, 515 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_516 (ho : 516 % 4 = 2) :
    ∃ x y z w : ℕ, 516 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_517 (ho : 517 % 4 = 2) :
    ∃ x y z w : ℕ, 517 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_518 (ho : 518 % 4 = 2) :
    ∃ x y z w : ℕ, 518 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨6, 12, 17, 7, by norm_num, ⟨39, by norm_num⟩⟩
private theorem exists_519 (ho : 519 % 4 = 2) :
    ∃ x y z w : ℕ, 519 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_520 (ho : 520 % 4 = 2) :
    ∃ x y z w : ℕ, 520 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_521 (ho : 521 % 4 = 2) :
    ∃ x y z w : ℕ, 521 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_522 (ho : 522 % 4 = 2) :
    ∃ x y z w : ℕ, 522 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨12, 3, 15, 12, by norm_num, ⟨12, by norm_num⟩⟩
private theorem exists_523 (ho : 523 % 4 = 2) :
    ∃ x y z w : ℕ, 523 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_524 (ho : 524 % 4 = 2) :
    ∃ x y z w : ℕ, 524 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_525 (ho : 525 % 4 = 2) :
    ∃ x y z w : ℕ, 525 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_526 (ho : 526 % 4 = 2) :
    ∃ x y z w : ℕ, 526 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 8, 17, 13, by norm_num, ⟨17, by norm_num⟩⟩
private theorem exists_527 (ho : 527 % 4 = 2) :
    ∃ x y z w : ℕ, 527 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_528 (ho : 528 % 4 = 2) :
    ∃ x y z w : ℕ, 528 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_529 (ho : 529 % 4 = 2) :
    ∃ x y z w : ℕ, 529 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_530 (ho : 530 % 4 = 2) :
    ∃ x y z w : ℕ, 530 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨3, 1, 18, 14, by norm_num, ⟨8, by norm_num⟩⟩
private theorem exists_531 (ho : 531 % 4 = 2) :
    ∃ x y z w : ℕ, 531 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_532 (ho : 532 % 4 = 2) :
    ∃ x y z w : ℕ, 532 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_533 (ho : 533 % 4 = 2) :
    ∃ x y z w : ℕ, 533 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_534 (ho : 534 % 4 = 2) :
    ∃ x y z w : ℕ, 534 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 14, 13, 13, by norm_num, ⟨9, by norm_num⟩⟩
private theorem exists_535 (ho : 535 % 4 = 2) :
    ∃ x y z w : ℕ, 535 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_536 (ho : 536 % 4 = 2) :
    ∃ x y z w : ℕ, 536 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_537 (ho : 537 % 4 = 2) :
    ∃ x y z w : ℕ, 537 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_538 (ho : 538 % 4 = 2) :
    ∃ x y z w : ℕ, 538 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 21, 9, 4, by norm_num, ⟨40, by norm_num⟩⟩
private theorem exists_539 (ho : 539 % 4 = 2) :
    ∃ x y z w : ℕ, 539 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_540 (ho : 540 % 4 = 2) :
    ∃ x y z w : ℕ, 540 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_541 (ho : 541 % 4 = 2) :
    ∃ x y z w : ℕ, 541 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_542 (ho : 542 % 4 = 2) :
    ∃ x y z w : ℕ, 542 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 23, 3, 2, by norm_num, ⟨40, by norm_num⟩⟩
private theorem exists_543 (ho : 543 % 4 = 2) :
    ∃ x y z w : ℕ, 543 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_544 (ho : 544 % 4 = 2) :
    ∃ x y z w : ℕ, 544 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_545 (ho : 545 % 4 = 2) :
    ∃ x y z w : ℕ, 545 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_546 (ho : 546 % 4 = 2) :
    ∃ x y z w : ℕ, 546 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 15, 16, 8, by norm_num, ⟨38, by norm_num⟩⟩
private theorem exists_547 (ho : 547 % 4 = 2) :
    ∃ x y z w : ℕ, 547 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_548 (ho : 548 % 4 = 2) :
    ∃ x y z w : ℕ, 548 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_549 (ho : 549 % 4 = 2) :
    ∃ x y z w : ℕ, 549 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_550 (ho : 550 % 4 = 2) :
    ∃ x y z w : ℕ, 550 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 17, 16, 2, by norm_num, ⟨46, by norm_num⟩⟩
private theorem exists_551 (ho : 551 % 4 = 2) :
    ∃ x y z w : ℕ, 551 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_552 (ho : 552 % 4 = 2) :
    ∃ x y z w : ℕ, 552 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_553 (ho : 553 % 4 = 2) :
    ∃ x y z w : ℕ, 553 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_554 (ho : 554 % 4 = 2) :
    ∃ x y z w : ℕ, 554 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 20, 12, 3, by norm_num, ⟨43, by norm_num⟩⟩
private theorem exists_555 (ho : 555 % 4 = 2) :
    ∃ x y z w : ℕ, 555 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_556 (ho : 556 % 4 = 2) :
    ∃ x y z w : ℕ, 556 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_557 (ho : 557 % 4 = 2) :
    ∃ x y z w : ℕ, 557 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_558 (ho : 558 % 4 = 2) :
    ∃ x y z w : ℕ, 558 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 18, 15, 3, by norm_num, ⟨45, by norm_num⟩⟩
private theorem exists_559 (ho : 559 % 4 = 2) :
    ∃ x y z w : ℕ, 559 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_560 (ho : 560 % 4 = 2) :
    ∃ x y z w : ℕ, 560 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_561 (ho : 561 % 4 = 2) :
    ∃ x y z w : ℕ, 561 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_562 (ho : 562 % 4 = 2) :
    ∃ x y z w : ℕ, 562 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 19, 10, 10, by norm_num, ⟨28, by norm_num⟩⟩
private theorem exists_563 (ho : 563 % 4 = 2) :
    ∃ x y z w : ℕ, 563 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_564 (ho : 564 % 4 = 2) :
    ∃ x y z w : ℕ, 564 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_565 (ho : 565 % 4 = 2) :
    ∃ x y z w : ℕ, 565 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_566 (ho : 566 % 4 = 2) :
    ∃ x y z w : ℕ, 566 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 22, 9, 1, by norm_num, ⟨43, by norm_num⟩⟩
private theorem exists_567 (ho : 567 % 4 = 2) :
    ∃ x y z w : ℕ, 567 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_568 (ho : 568 % 4 = 2) :
    ∃ x y z w : ℕ, 568 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_569 (ho : 569 % 4 = 2) :
    ∃ x y z w : ℕ, 569 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_570 (ho : 570 % 4 = 2) :
    ∃ x y z w : ℕ, 570 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 12, 16, 13, by norm_num, ⟨19, by norm_num⟩⟩
private theorem exists_571 (ho : 571 % 4 = 2) :
    ∃ x y z w : ℕ, 571 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_572 (ho : 572 % 4 = 2) :
    ∃ x y z w : ℕ, 572 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_573 (ho : 573 % 4 = 2) :
    ∃ x y z w : ℕ, 573 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_574 (ho : 574 % 4 = 2) :
    ∃ x y z w : ℕ, 574 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 18, 9, 13, by norm_num, ⟨5, by norm_num⟩⟩
private theorem exists_575 (ho : 575 % 4 = 2) :
    ∃ x y z w : ℕ, 575 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_576 (ho : 576 % 4 = 2) :
    ∃ x y z w : ℕ, 576 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_577 (ho : 577 % 4 = 2) :
    ∃ x y z w : ℕ, 577 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_578 (ho : 578 % 4 = 2) :
    ∃ x y z w : ℕ, 578 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨5, 3, 20, 12, by norm_num, ⟨30, by norm_num⟩⟩
private theorem exists_579 (ho : 579 % 4 = 2) :
    ∃ x y z w : ℕ, 579 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_580 (ho : 580 % 4 = 2) :
    ∃ x y z w : ℕ, 580 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_581 (ho : 581 % 4 = 2) :
    ∃ x y z w : ℕ, 581 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_582 (ho : 582 % 4 = 2) :
    ∃ x y z w : ℕ, 582 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 9, 20, 10, by norm_num, ⟨38, by norm_num⟩⟩
private theorem exists_583 (ho : 583 % 4 = 2) :
    ∃ x y z w : ℕ, 583 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_584 (ho : 584 % 4 = 2) :
    ∃ x y z w : ℕ, 584 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_585 (ho : 585 % 4 = 2) :
    ∃ x y z w : ℕ, 585 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_586 (ho : 586 % 4 = 2) :
    ∃ x y z w : ℕ, 586 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 9, 21, 8, by norm_num, ⟨44, by norm_num⟩⟩
private theorem exists_587 (ho : 587 % 4 = 2) :
    ∃ x y z w : ℕ, 587 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_588 (ho : 588 % 4 = 2) :
    ∃ x y z w : ℕ, 588 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_589 (ho : 589 % 4 = 2) :
    ∃ x y z w : ℕ, 589 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_590 (ho : 590 % 4 = 2) :
    ∃ x y z w : ℕ, 590 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 13, 15, 14, by norm_num, ⟨8, by norm_num⟩⟩
private theorem exists_591 (ho : 591 % 4 = 2) :
    ∃ x y z w : ℕ, 591 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_592 (ho : 592 % 4 = 2) :
    ∃ x y z w : ℕ, 592 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_593 (ho : 593 % 4 = 2) :
    ∃ x y z w : ℕ, 593 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_594 (ho : 594 % 4 = 2) :
    ∃ x y z w : ℕ, 594 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 18, 10, 13, by norm_num, ⟨11, by norm_num⟩⟩
private theorem exists_595 (ho : 595 % 4 = 2) :
    ∃ x y z w : ℕ, 595 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_596 (ho : 596 % 4 = 2) :
    ∃ x y z w : ℕ, 596 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_597 (ho : 597 % 4 = 2) :
    ∃ x y z w : ℕ, 597 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_598 (ho : 598 % 4 = 2) :
    ∃ x y z w : ℕ, 598 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 20, 13, 5, by norm_num, ⟨43, by norm_num⟩⟩
private theorem exists_599 (ho : 599 % 4 = 2) :
    ∃ x y z w : ℕ, 599 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_600 (ho : 600 % 4 = 2) :
    ∃ x y z w : ℕ, 600 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_601 (ho : 601 % 4 = 2) :
    ∃ x y z w : ℕ, 601 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_602 (ho : 602 % 4 = 2) :
    ∃ x y z w : ℕ, 602 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨9, 6, 22, 1, by norm_num, ⟨51, by norm_num⟩⟩
private theorem exists_603 (ho : 603 % 4 = 2) :
    ∃ x y z w : ℕ, 603 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_604 (ho : 604 % 4 = 2) :
    ∃ x y z w : ℕ, 604 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_605 (ho : 605 % 4 = 2) :
    ∃ x y z w : ℕ, 605 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_606 (ho : 606 % 4 = 2) :
    ∃ x y z w : ℕ, 606 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 12, 17, 13, by norm_num, ⟨23, by norm_num⟩⟩
private theorem exists_607 (ho : 607 % 4 = 2) :
    ∃ x y z w : ℕ, 607 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_608 (ho : 608 % 4 = 2) :
    ∃ x y z w : ℕ, 608 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_609 (ho : 609 % 4 = 2) :
    ∃ x y z w : ℕ, 609 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_610 (ho : 610 % 4 = 2) :
    ∃ x y z w : ℕ, 610 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 23, 4, 8, by norm_num, ⟨34, by norm_num⟩⟩
private theorem exists_611 (ho : 611 % 4 = 2) :
    ∃ x y z w : ℕ, 611 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_612 (ho : 612 % 4 = 2) :
    ∃ x y z w : ℕ, 612 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_613 (ho : 613 % 4 = 2) :
    ∃ x y z w : ℕ, 613 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_614 (ho : 614 % 4 = 2) :
    ∃ x y z w : ℕ, 614 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 18, 11, 13, by norm_num, ⟨15, by norm_num⟩⟩
private theorem exists_615 (ho : 615 % 4 = 2) :
    ∃ x y z w : ℕ, 615 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_616 (ho : 616 % 4 = 2) :
    ∃ x y z w : ℕ, 616 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_617 (ho : 617 % 4 = 2) :
    ∃ x y z w : ℕ, 617 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_618 (ho : 618 % 4 = 2) :
    ∃ x y z w : ℕ, 618 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨4, 17, 13, 12, by norm_num, ⟨24, by norm_num⟩⟩
private theorem exists_619 (ho : 619 % 4 = 2) :
    ∃ x y z w : ℕ, 619 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_620 (ho : 620 % 4 = 2) :
    ∃ x y z w : ℕ, 620 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_621 (ho : 621 % 4 = 2) :
    ∃ x y z w : ℕ, 621 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_622 (ho : 622 % 4 = 2) :
    ∃ x y z w : ℕ, 622 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨4, 7, 19, 14, by norm_num, ⟨20, by norm_num⟩⟩
private theorem exists_623 (ho : 623 % 4 = 2) :
    ∃ x y z w : ℕ, 623 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_624 (ho : 624 % 4 = 2) :
    ∃ x y z w : ℕ, 624 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_625 (ho : 625 % 4 = 2) :
    ∃ x y z w : ℕ, 625 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_626 (ho : 626 % 4 = 2) :
    ∃ x y z w : ℕ, 626 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨6, 13, 15, 14, by norm_num, ⟨10, by norm_num⟩⟩
private theorem exists_627 (ho : 627 % 4 = 2) :
    ∃ x y z w : ℕ, 627 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_628 (ho : 628 % 4 = 2) :
    ∃ x y z w : ℕ, 628 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_629 (ho : 629 % 4 = 2) :
    ∃ x y z w : ℕ, 629 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_630 (ho : 630 % 4 = 2) :
    ∃ x y z w : ℕ, 630 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨3, 21, 12, 6, by norm_num, ⟨42, by norm_num⟩⟩
private theorem exists_631 (ho : 631 % 4 = 2) :
    ∃ x y z w : ℕ, 631 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_632 (ho : 632 % 4 = 2) :
    ∃ x y z w : ℕ, 632 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_633 (ho : 633 % 4 = 2) :
    ∃ x y z w : ℕ, 633 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_634 (ho : 634 % 4 = 2) :
    ∃ x y z w : ℕ, 634 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 8, 20, 13, by norm_num, ⟨29, by norm_num⟩⟩
private theorem exists_635 (ho : 635 % 4 = 2) :
    ∃ x y z w : ℕ, 635 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_636 (ho : 636 % 4 = 2) :
    ∃ x y z w : ℕ, 636 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_637 (ho : 637 % 4 = 2) :
    ∃ x y z w : ℕ, 637 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_638 (ho : 638 % 4 = 2) :
    ∃ x y z w : ℕ, 638 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 3, 22, 12, by norm_num, ⟨36, by norm_num⟩⟩
private theorem exists_639 (ho : 639 % 4 = 2) :
    ∃ x y z w : ℕ, 639 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_640 (ho : 640 % 4 = 2) :
    ∃ x y z w : ℕ, 640 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_641 (ho : 641 % 4 = 2) :
    ∃ x y z w : ℕ, 641 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_642 (ho : 642 % 4 = 2) :
    ∃ x y z w : ℕ, 642 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 21, 10, 10, by norm_num, ⟨32, by norm_num⟩⟩
private theorem exists_643 (ho : 643 % 4 = 2) :
    ∃ x y z w : ℕ, 643 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_644 (ho : 644 % 4 = 2) :
    ∃ x y z w : ℕ, 644 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_645 (ho : 645 % 4 = 2) :
    ∃ x y z w : ℕ, 645 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_646 (ho : 646 % 4 = 2) :
    ∃ x y z w : ℕ, 646 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 6, 21, 13, by norm_num, ⟨31, by norm_num⟩⟩
private theorem exists_647 (ho : 647 % 4 = 2) :
    ∃ x y z w : ℕ, 647 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_648 (ho : 648 % 4 = 2) :
    ∃ x y z w : ℕ, 648 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_649 (ho : 649 % 4 = 2) :
    ∃ x y z w : ℕ, 649 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_650 (ho : 650 % 4 = 2) :
    ∃ x y z w : ℕ, 650 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 10, 18, 15, by norm_num, ⟨11, by norm_num⟩⟩
private theorem exists_651 (ho : 651 % 4 = 2) :
    ∃ x y z w : ℕ, 651 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_652 (ho : 652 % 4 = 2) :
    ∃ x y z w : ℕ, 652 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_653 (ho : 653 % 4 = 2) :
    ∃ x y z w : ℕ, 653 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_654 (ho : 654 % 4 = 2) :
    ∃ x y z w : ℕ, 654 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 17, 13, 14, by norm_num, ⟨12, by norm_num⟩⟩
private theorem exists_655 (ho : 655 % 4 = 2) :
    ∃ x y z w : ℕ, 655 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_656 (ho : 656 % 4 = 2) :
    ∃ x y z w : ℕ, 656 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_657 (ho : 657 % 4 = 2) :
    ∃ x y z w : ℕ, 657 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_658 (ho : 658 % 4 = 2) :
    ∃ x y z w : ℕ, 658 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 19, 10, 14, by norm_num, ⟨4, by norm_num⟩⟩
private theorem exists_659 (ho : 659 % 4 = 2) :
    ∃ x y z w : ℕ, 659 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_660 (ho : 660 % 4 = 2) :
    ∃ x y z w : ℕ, 660 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_661 (ho : 661 % 4 = 2) :
    ∃ x y z w : ℕ, 661 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_662 (ho : 662 % 4 = 2) :
    ∃ x y z w : ℕ, 662 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 18, 17, 7, by norm_num, ⟨45, by norm_num⟩⟩
private theorem exists_663 (ho : 663 % 4 = 2) :
    ∃ x y z w : ℕ, 663 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_664 (ho : 664 % 4 = 2) :
    ∃ x y z w : ℕ, 664 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_665 (ho : 665 % 4 = 2) :
    ∃ x y z w : ℕ, 665 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_666 (ho : 666 % 4 = 2) :
    ∃ x y z w : ℕ, 666 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 9, 21, 12, by norm_num, ⟨36, by norm_num⟩⟩
private theorem exists_667 (ho : 667 % 4 = 2) :
    ∃ x y z w : ℕ, 667 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_668 (ho : 668 % 4 = 2) :
    ∃ x y z w : ℕ, 668 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_669 (ho : 669 % 4 = 2) :
    ∃ x y z w : ℕ, 669 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_670 (ho : 670 % 4 = 2) :
    ∃ x y z w : ℕ, 670 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨4, 5, 23, 10, by norm_num, ⟨44, by norm_num⟩⟩
private theorem exists_671 (ho : 671 % 4 = 2) :
    ∃ x y z w : ℕ, 671 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_672 (ho : 672 % 4 = 2) :
    ∃ x y z w : ℕ, 672 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_673 (ho : 673 % 4 = 2) :
    ∃ x y z w : ℕ, 673 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_674 (ho : 674 % 4 = 2) :
    ∃ x y z w : ℕ, 674 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨3, 20, 12, 11, by norm_num, ⟨31, by norm_num⟩⟩
private theorem exists_675 (ho : 675 % 4 = 2) :
    ∃ x y z w : ℕ, 675 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_676 (ho : 676 % 4 = 2) :
    ∃ x y z w : ℕ, 676 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_677 (ho : 677 % 4 = 2) :
    ∃ x y z w : ℕ, 677 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_678 (ho : 678 % 4 = 2) :
    ∃ x y z w : ℕ, 678 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 22, 5, 13, by norm_num, ⟨15, by norm_num⟩⟩
private theorem exists_679 (ho : 679 % 4 = 2) :
    ∃ x y z w : ℕ, 679 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_680 (ho : 680 % 4 = 2) :
    ∃ x y z w : ℕ, 680 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_681 (ho : 681 % 4 = 2) :
    ∃ x y z w : ℕ, 681 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_682 (ho : 682 % 4 = 2) :
    ∃ x y z w : ℕ, 682 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨3, 18, 18, 5, by norm_num, ⟨49, by norm_num⟩⟩
private theorem exists_683 (ho : 683 % 4 = 2) :
    ∃ x y z w : ℕ, 683 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_684 (ho : 684 % 4 = 2) :
    ∃ x y z w : ℕ, 684 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_685 (ho : 685 % 4 = 2) :
    ∃ x y z w : ℕ, 685 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_686 (ho : 686 % 4 = 2) :
    ∃ x y z w : ℕ, 686 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 7, 21, 14, by norm_num, ⟨28, by norm_num⟩⟩
private theorem exists_687 (ho : 687 % 4 = 2) :
    ∃ x y z w : ℕ, 687 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_688 (ho : 688 % 4 = 2) :
    ∃ x y z w : ℕ, 688 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_689 (ho : 689 % 4 = 2) :
    ∃ x y z w : ℕ, 689 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_690 (ho : 690 % 4 = 2) :
    ∃ x y z w : ℕ, 690 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 5, 25, 6, by norm_num, ⟨54, by norm_num⟩⟩
private theorem exists_691 (ho : 691 % 4 = 2) :
    ∃ x y z w : ℕ, 691 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_692 (ho : 692 % 4 = 2) :
    ∃ x y z w : ℕ, 692 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_693 (ho : 693 % 4 = 2) :
    ∃ x y z w : ℕ, 693 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_694 (ho : 694 % 4 = 2) :
    ∃ x y z w : ℕ, 694 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨3, 3, 24, 10, by norm_num, ⟨46, by norm_num⟩⟩
private theorem exists_695 (ho : 695 % 4 = 2) :
    ∃ x y z w : ℕ, 695 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_696 (ho : 696 % 4 = 2) :
    ∃ x y z w : ℕ, 696 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_697 (ho : 697 % 4 = 2) :
    ∃ x y z w : ℕ, 697 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_698 (ho : 698 % 4 = 2) :
    ∃ x y z w : ℕ, 698 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 9, 19, 16, by norm_num, ⟨0, by norm_num⟩⟩
private theorem exists_699 (ho : 699 % 4 = 2) :
    ∃ x y z w : ℕ, 699 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_700 (ho : 700 % 4 = 2) :
    ∃ x y z w : ℕ, 700 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_701 (ho : 701 % 4 = 2) :
    ∃ x y z w : ℕ, 701 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_702 (ho : 702 % 4 = 2) :
    ∃ x y z w : ℕ, 702 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 8, 25, 3, by norm_num, ⟨57, by norm_num⟩⟩
private theorem exists_703 (ho : 703 % 4 = 2) :
    ∃ x y z w : ℕ, 703 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_704 (ho : 704 % 4 = 2) :
    ∃ x y z w : ℕ, 704 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_705 (ho : 705 % 4 = 2) :
    ∃ x y z w : ℕ, 705 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_706 (ho : 706 % 4 = 2) :
    ∃ x y z w : ℕ, 706 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 7, 20, 16, by norm_num, ⟨10, by norm_num⟩⟩
private theorem exists_707 (ho : 707 % 4 = 2) :
    ∃ x y z w : ℕ, 707 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_708 (ho : 708 % 4 = 2) :
    ∃ x y z w : ℕ, 708 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_709 (ho : 709 % 4 = 2) :
    ∃ x y z w : ℕ, 709 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_710 (ho : 710 % 4 = 2) :
    ∃ x y z w : ℕ, 710 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 20, 15, 9, by norm_num, ⟨41, by norm_num⟩⟩
private theorem exists_711 (ho : 711 % 4 = 2) :
    ∃ x y z w : ℕ, 711 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_712 (ho : 712 % 4 = 2) :
    ∃ x y z w : ℕ, 712 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_713 (ho : 713 % 4 = 2) :
    ∃ x y z w : ℕ, 713 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_714 (ho : 714 % 4 = 2) :
    ∃ x y z w : ℕ, 714 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 23, 13, 4, by norm_num, ⟨48, by norm_num⟩⟩
private theorem exists_715 (ho : 715 % 4 = 2) :
    ∃ x y z w : ℕ, 715 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_716 (ho : 716 % 4 = 2) :
    ∃ x y z w : ℕ, 716 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_717 (ho : 717 % 4 = 2) :
    ∃ x y z w : ℕ, 717 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_718 (ho : 718 % 4 = 2) :
    ∃ x y z w : ℕ, 718 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 11, 23, 8, by norm_num, ⟨50, by norm_num⟩⟩
private theorem exists_719 (ho : 719 % 4 = 2) :
    ∃ x y z w : ℕ, 719 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_720 (ho : 720 % 4 = 2) :
    ∃ x y z w : ℕ, 720 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_721 (ho : 721 % 4 = 2) :
    ∃ x y z w : ℕ, 721 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_722 (ho : 722 % 4 = 2) :
    ∃ x y z w : ℕ, 722 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨3, 12, 20, 13, by norm_num, ⟨33, by norm_num⟩⟩
private theorem exists_723 (ho : 723 % 4 = 2) :
    ∃ x y z w : ℕ, 723 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_724 (ho : 724 % 4 = 2) :
    ∃ x y z w : ℕ, 724 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_725 (ho : 725 % 4 = 2) :
    ∃ x y z w : ℕ, 725 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_726 (ho : 726 % 4 = 2) :
    ∃ x y z w : ℕ, 726 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 22, 11, 11, by norm_num, ⟨33, by norm_num⟩⟩
private theorem exists_727 (ho : 727 % 4 = 2) :
    ∃ x y z w : ℕ, 727 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_728 (ho : 728 % 4 = 2) :
    ∃ x y z w : ℕ, 728 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_729 (ho : 729 % 4 = 2) :
    ∃ x y z w : ℕ, 729 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_730 (ho : 730 % 4 = 2) :
    ∃ x y z w : ℕ, 730 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 21, 15, 8, by norm_num, ⟨44, by norm_num⟩⟩
private theorem exists_731 (ho : 731 % 4 = 2) :
    ∃ x y z w : ℕ, 731 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_732 (ho : 732 % 4 = 2) :
    ∃ x y z w : ℕ, 732 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_733 (ho : 733 % 4 = 2) :
    ∃ x y z w : ℕ, 733 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_734 (ho : 734 % 4 = 2) :
    ∃ x y z w : ℕ, 734 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 23, 3, 14, by norm_num, ⟨8, by norm_num⟩⟩
private theorem exists_735 (ho : 735 % 4 = 2) :
    ∃ x y z w : ℕ, 735 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_736 (ho : 736 % 4 = 2) :
    ∃ x y z w : ℕ, 736 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_737 (ho : 737 % 4 = 2) :
    ∃ x y z w : ℕ, 737 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_738 (ho : 738 % 4 = 2) :
    ∃ x y z w : ℕ, 738 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 9, 20, 16, by norm_num, ⟨14, by norm_num⟩⟩
private theorem exists_739 (ho : 739 % 4 = 2) :
    ∃ x y z w : ℕ, 739 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_740 (ho : 740 % 4 = 2) :
    ∃ x y z w : ℕ, 740 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_741 (ho : 741 % 4 = 2) :
    ∃ x y z w : ℕ, 741 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_742 (ho : 742 % 4 = 2) :
    ∃ x y z w : ℕ, 742 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 23, 4, 14, by norm_num, ⟨10, by norm_num⟩⟩
private theorem exists_743 (ho : 743 % 4 = 2) :
    ∃ x y z w : ℕ, 743 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_744 (ho : 744 % 4 = 2) :
    ∃ x y z w : ℕ, 744 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_745 (ho : 745 % 4 = 2) :
    ∃ x y z w : ℕ, 745 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_746 (ho : 746 % 4 = 2) :
    ∃ x y z w : ℕ, 746 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 6, 22, 15, by norm_num, ⟨27, by norm_num⟩⟩
private theorem exists_747 (ho : 747 % 4 = 2) :
    ∃ x y z w : ℕ, 747 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_748 (ho : 748 % 4 = 2) :
    ∃ x y z w : ℕ, 748 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_749 (ho : 749 % 4 = 2) :
    ∃ x y z w : ℕ, 749 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_750 (ho : 750 % 4 = 2) :
    ∃ x y z w : ℕ, 750 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 23, 5, 14, by norm_num, ⟨12, by norm_num⟩⟩
private theorem exists_751 (ho : 751 % 4 = 2) :
    ∃ x y z w : ℕ, 751 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_752 (ho : 752 % 4 = 2) :
    ∃ x y z w : ℕ, 752 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_753 (ho : 753 % 4 = 2) :
    ∃ x y z w : ℕ, 753 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_754 (ho : 754 % 4 = 2) :
    ∃ x y z w : ℕ, 754 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 10, 22, 13, by norm_num, ⟨37, by norm_num⟩⟩
private theorem exists_755 (ho : 755 % 4 = 2) :
    ∃ x y z w : ℕ, 755 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_756 (ho : 756 % 4 = 2) :
    ∃ x y z w : ℕ, 756 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_757 (ho : 757 % 4 = 2) :
    ∃ x y z w : ℕ, 757 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_758 (ho : 758 % 4 = 2) :
    ∃ x y z w : ℕ, 758 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨3, 13, 24, 2, by norm_num, ⟨58, by norm_num⟩⟩
private theorem exists_759 (ho : 759 % 4 = 2) :
    ∃ x y z w : ℕ, 759 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_760 (ho : 760 % 4 = 2) :
    ∃ x y z w : ℕ, 760 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_761 (ho : 761 % 4 = 2) :
    ∃ x y z w : ℕ, 761 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_762 (ho : 762 % 4 = 2) :
    ∃ x y z w : ℕ, 762 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨8, 3, 25, 8, by norm_num, ⟨52, by norm_num⟩⟩
private theorem exists_763 (ho : 763 % 4 = 2) :
    ∃ x y z w : ℕ, 763 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_764 (ho : 764 % 4 = 2) :
    ∃ x y z w : ℕ, 764 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_765 (ho : 765 % 4 = 2) :
    ∃ x y z w : ℕ, 765 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_766 (ho : 766 % 4 = 2) :
    ∃ x y z w : ℕ, 766 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 6, 21, 17, by norm_num, ⟨1, by norm_num⟩⟩
private theorem exists_767 (ho : 767 % 4 = 2) :
    ∃ x y z w : ℕ, 767 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_768 (ho : 768 % 4 = 2) :
    ∃ x y z w : ℕ, 768 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_769 (ho : 769 % 4 = 2) :
    ∃ x y z w : ℕ, 769 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_770 (ho : 770 % 4 = 2) :
    ∃ x y z w : ℕ, 770 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 20, 12, 15, by norm_num, ⟨11, by norm_num⟩⟩
private theorem exists_771 (ho : 771 % 4 = 2) :
    ∃ x y z w : ℕ, 771 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_772 (ho : 772 % 4 = 2) :
    ∃ x y z w : ℕ, 772 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_773 (ho : 773 % 4 = 2) :
    ∃ x y z w : ℕ, 773 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_774 (ho : 774 % 4 = 2) :
    ∃ x y z w : ℕ, 774 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨6, 20, 13, 13, by norm_num, ⟨27, by norm_num⟩⟩
private theorem exists_775 (ho : 775 % 4 = 2) :
    ∃ x y z w : ℕ, 775 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_776 (ho : 776 % 4 = 2) :
    ∃ x y z w : ℕ, 776 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_777 (ho : 777 % 4 = 2) :
    ∃ x y z w : ℕ, 777 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_778 (ho : 778 % 4 = 2) :
    ∃ x y z w : ℕ, 778 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 9, 21, 16, by norm_num, ⟨20, by norm_num⟩⟩
private theorem exists_779 (ho : 779 % 4 = 2) :
    ∃ x y z w : ℕ, 779 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_780 (ho : 780 % 4 = 2) :
    ∃ x y z w : ℕ, 780 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_781 (ho : 781 % 4 = 2) :
    ∃ x y z w : ℕ, 781 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_782 (ho : 782 % 4 = 2) :
    ∃ x y z w : ℕ, 782 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨6, 4, 27, 1, by norm_num, ⟨61, by norm_num⟩⟩
private theorem exists_783 (ho : 783 % 4 = 2) :
    ∃ x y z w : ℕ, 783 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_784 (ho : 784 % 4 = 2) :
    ∃ x y z w : ℕ, 784 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_785 (ho : 785 % 4 = 2) :
    ∃ x y z w : ℕ, 785 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_786 (ho : 786 % 4 = 2) :
    ∃ x y z w : ℕ, 786 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨3, 11, 20, 16, by norm_num, ⟨18, by norm_num⟩⟩
private theorem exists_787 (ho : 787 % 4 = 2) :
    ∃ x y z w : ℕ, 787 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_788 (ho : 788 % 4 = 2) :
    ∃ x y z w : ℕ, 788 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_789 (ho : 789 % 4 = 2) :
    ∃ x y z w : ℕ, 789 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_790 (ho : 790 % 4 = 2) :
    ∃ x y z w : ℕ, 790 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 16, 19, 13, by norm_num, ⟨35, by norm_num⟩⟩
private theorem exists_791 (ho : 791 % 4 = 2) :
    ∃ x y z w : ℕ, 791 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_792 (ho : 792 % 4 = 2) :
    ∃ x y z w : ℕ, 792 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_793 (ho : 793 % 4 = 2) :
    ∃ x y z w : ℕ, 793 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_794 (ho : 794 % 4 = 2) :
    ∃ x y z w : ℕ, 794 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 1, 27, 8, by norm_num, ⟨56, by norm_num⟩⟩
private theorem exists_795 (ho : 795 % 4 = 2) :
    ∃ x y z w : ℕ, 795 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_796 (ho : 796 % 4 = 2) :
    ∃ x y z w : ℕ, 796 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_797 (ho : 797 % 4 = 2) :
    ∃ x y z w : ℕ, 797 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_798 (ho : 798 % 4 = 2) :
    ∃ x y z w : ℕ, 798 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 13, 25, 2, by norm_num, ⟨60, by norm_num⟩⟩
private theorem exists_799 (ho : 799 % 4 = 2) :
    ∃ x y z w : ℕ, 799 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_800 (ho : 800 % 4 = 2) :
    ∃ x y z w : ℕ, 800 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_801 (ho : 801 % 4 = 2) :
    ∃ x y z w : ℕ, 801 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_802 (ho : 802 % 4 = 2) :
    ∃ x y z w : ℕ, 802 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 10, 26, 5, by norm_num, ⟨59, by norm_num⟩⟩
private theorem exists_803 (ho : 803 % 4 = 2) :
    ∃ x y z w : ℕ, 803 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_804 (ho : 804 % 4 = 2) :
    ∃ x y z w : ℕ, 804 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_805 (ho : 805 % 4 = 2) :
    ∃ x y z w : ℕ, 805 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_806 (ho : 806 % 4 = 2) :
    ∃ x y z w : ℕ, 806 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨9, 23, 0, 14, by norm_num, ⟨10, by norm_num⟩⟩
private theorem exists_807 (ho : 807 % 4 = 2) :
    ∃ x y z w : ℕ, 807 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_808 (ho : 808 % 4 = 2) :
    ∃ x y z w : ℕ, 808 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_809 (ho : 809 % 4 = 2) :
    ∃ x y z w : ℕ, 809 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_810 (ho : 810 % 4 = 2) :
    ∃ x y z w : ℕ, 810 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 21, 15, 12, by norm_num, ⟨36, by norm_num⟩⟩
private theorem exists_811 (ho : 811 % 4 = 2) :
    ∃ x y z w : ℕ, 811 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_812 (ho : 812 % 4 = 2) :
    ∃ x y z w : ℕ, 812 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_813 (ho : 813 % 4 = 2) :
    ∃ x y z w : ℕ, 813 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_814 (ho : 814 % 4 = 2) :
    ∃ x y z w : ℕ, 814 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 19, 14, 16, by norm_num, ⟨4, by norm_num⟩⟩
private theorem exists_815 (ho : 815 % 4 = 2) :
    ∃ x y z w : ℕ, 815 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_816 (ho : 816 % 4 = 2) :
    ∃ x y z w : ℕ, 816 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_817 (ho : 817 % 4 = 2) :
    ∃ x y z w : ℕ, 817 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_818 (ho : 818 % 4 = 2) :
    ∃ x y z w : ℕ, 818 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 23, 12, 12, by norm_num, ⟨34, by norm_num⟩⟩
private theorem exists_819 (ho : 819 % 4 = 2) :
    ∃ x y z w : ℕ, 819 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_820 (ho : 820 % 4 = 2) :
    ∃ x y z w : ℕ, 820 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_821 (ho : 821 % 4 = 2) :
    ∃ x y z w : ℕ, 821 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_822 (ho : 822 % 4 = 2) :
    ∃ x y z w : ℕ, 822 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 24, 11, 11, by norm_num, ⟨37, by norm_num⟩⟩
private theorem exists_823 (ho : 823 % 4 = 2) :
    ∃ x y z w : ℕ, 823 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_824 (ho : 824 % 4 = 2) :
    ∃ x y z w : ℕ, 824 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_825 (ho : 825 % 4 = 2) :
    ∃ x y z w : ℕ, 825 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_826 (ho : 826 % 4 = 2) :
    ∃ x y z w : ℕ, 826 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨7, 2, 22, 17, by norm_num, ⟨13, by norm_num⟩⟩
private theorem exists_827 (ho : 827 % 4 = 2) :
    ∃ x y z w : ℕ, 827 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_828 (ho : 828 % 4 = 2) :
    ∃ x y z w : ℕ, 828 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_829 (ho : 829 % 4 = 2) :
    ∃ x y z w : ℕ, 829 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_830 (ho : 830 % 4 = 2) :
    ∃ x y z w : ℕ, 830 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨4, 2, 27, 9, by norm_num, ⟨55, by norm_num⟩⟩
private theorem exists_831 (ho : 831 % 4 = 2) :
    ∃ x y z w : ℕ, 831 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_832 (ho : 832 % 4 = 2) :
    ∃ x y z w : ℕ, 832 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_833 (ho : 833 % 4 = 2) :
    ∃ x y z w : ℕ, 833 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_834 (ho : 834 % 4 = 2) :
    ∃ x y z w : ℕ, 834 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 12, 20, 17, by norm_num, ⟨11, by norm_num⟩⟩
private theorem exists_835 (ho : 835 % 4 = 2) :
    ∃ x y z w : ℕ, 835 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_836 (ho : 836 % 4 = 2) :
    ∃ x y z w : ℕ, 836 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_837 (ho : 837 % 4 = 2) :
    ∃ x y z w : ℕ, 837 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_838 (ho : 838 % 4 = 2) :
    ∃ x y z w : ℕ, 838 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 16, 23, 7, by norm_num, ⟨55, by norm_num⟩⟩
private theorem exists_839 (ho : 839 % 4 = 2) :
    ∃ x y z w : ℕ, 839 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_840 (ho : 840 % 4 = 2) :
    ∃ x y z w : ℕ, 840 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_841 (ho : 841 % 4 = 2) :
    ∃ x y z w : ℕ, 841 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_842 (ho : 842 % 4 = 2) :
    ∃ x y z w : ℕ, 842 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨5, 22, 18, 3, by norm_num, ⟨55, by norm_num⟩⟩
private theorem exists_843 (ho : 843 % 4 = 2) :
    ∃ x y z w : ℕ, 843 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_844 (ho : 844 % 4 = 2) :
    ∃ x y z w : ℕ, 844 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_845 (ho : 845 % 4 = 2) :
    ∃ x y z w : ℕ, 845 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_846 (ho : 846 % 4 = 2) :
    ∃ x y z w : ℕ, 846 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 9, 27, 6, by norm_num, ⟨60, by norm_num⟩⟩
private theorem exists_847 (ho : 847 % 4 = 2) :
    ∃ x y z w : ℕ, 847 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_848 (ho : 848 % 4 = 2) :
    ∃ x y z w : ℕ, 848 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_849 (ho : 849 % 4 = 2) :
    ∃ x y z w : ℕ, 849 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_850 (ho : 850 % 4 = 2) :
    ∃ x y z w : ℕ, 850 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 20, 20, 7, by norm_num, ⟨53, by norm_num⟩⟩
private theorem exists_851 (ho : 851 % 4 = 2) :
    ∃ x y z w : ℕ, 851 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_852 (ho : 852 % 4 = 2) :
    ∃ x y z w : ℕ, 852 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_853 (ho : 853 % 4 = 2) :
    ∃ x y z w : ℕ, 853 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_854 (ho : 854 % 4 = 2) :
    ∃ x y z w : ℕ, 854 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 6, 23, 17, by norm_num, ⟨21, by norm_num⟩⟩
private theorem exists_855 (ho : 855 % 4 = 2) :
    ∃ x y z w : ℕ, 855 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_856 (ho : 856 % 4 = 2) :
    ∃ x y z w : ℕ, 856 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_857 (ho : 857 % 4 = 2) :
    ∃ x y z w : ℕ, 857 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_858 (ho : 858 % 4 = 2) :
    ∃ x y z w : ℕ, 858 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 24, 16, 5, by norm_num, ⟨53, by norm_num⟩⟩
private theorem exists_859 (ho : 859 % 4 = 2) :
    ∃ x y z w : ℕ, 859 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_860 (ho : 860 % 4 = 2) :
    ∃ x y z w : ℕ, 860 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_861 (ho : 861 % 4 = 2) :
    ∃ x y z w : ℕ, 861 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_862 (ho : 862 % 4 = 2) :
    ∃ x y z w : ℕ, 862 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 28, 7, 5, by norm_num, ⟨49, by norm_num⟩⟩
private theorem exists_863 (ho : 863 % 4 = 2) :
    ∃ x y z w : ℕ, 863 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_864 (ho : 864 % 4 = 2) :
    ∃ x y z w : ℕ, 864 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_865 (ho : 865 % 4 = 2) :
    ∃ x y z w : ℕ, 865 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_866 (ho : 866 % 4 = 2) :
    ∃ x y z w : ℕ, 866 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨5, 11, 24, 12, by norm_num, ⟨46, by norm_num⟩⟩
private theorem exists_867 (ho : 867 % 4 = 2) :
    ∃ x y z w : ℕ, 867 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_868 (ho : 868 % 4 = 2) :
    ∃ x y z w : ℕ, 868 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_869 (ho : 869 % 4 = 2) :
    ∃ x y z w : ℕ, 869 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_870 (ho : 870 % 4 = 2) :
    ∃ x y z w : ℕ, 870 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨7, 15, 20, 14, by norm_num, ⟨34, by norm_num⟩⟩
private theorem exists_871 (ho : 871 % 4 = 2) :
    ∃ x y z w : ℕ, 871 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_872 (ho : 872 % 4 = 2) :
    ∃ x y z w : ℕ, 872 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_873 (ho : 873 % 4 = 2) :
    ∃ x y z w : ℕ, 873 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_874 (ho : 874 % 4 = 2) :
    ∃ x y z w : ℕ, 874 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨4, 1, 29, 4, by norm_num, ⟨64, by norm_num⟩⟩
private theorem exists_875 (ho : 875 % 4 = 2) :
    ∃ x y z w : ℕ, 875 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_876 (ho : 876 % 4 = 2) :
    ∃ x y z w : ℕ, 876 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_877 (ho : 877 % 4 = 2) :
    ∃ x y z w : ℕ, 877 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_878 (ho : 878 % 4 = 2) :
    ∃ x y z w : ℕ, 878 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 22, 15, 13, by norm_num, ⟨35, by norm_num⟩⟩
private theorem exists_879 (ho : 879 % 4 = 2) :
    ∃ x y z w : ℕ, 879 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_880 (ho : 880 % 4 = 2) :
    ∃ x y z w : ℕ, 880 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_881 (ho : 881 % 4 = 2) :
    ∃ x y z w : ℕ, 881 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_882 (ho : 882 % 4 = 2) :
    ∃ x y z w : ℕ, 882 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 13, 26, 6, by norm_num, ⟨60, by norm_num⟩⟩
private theorem exists_883 (ho : 883 % 4 = 2) :
    ∃ x y z w : ℕ, 883 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_884 (ho : 884 % 4 = 2) :
    ∃ x y z w : ℕ, 884 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_885 (ho : 885 % 4 = 2) :
    ∃ x y z w : ℕ, 885 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_886 (ho : 886 % 4 = 2) :
    ∃ x y z w : ℕ, 886 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 18, 21, 11, by norm_num, ⟨47, by norm_num⟩⟩
private theorem exists_887 (ho : 887 % 4 = 2) :
    ∃ x y z w : ℕ, 887 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_888 (ho : 888 % 4 = 2) :
    ∃ x y z w : ℕ, 888 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_889 (ho : 889 % 4 = 2) :
    ∃ x y z w : ℕ, 889 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_890 (ho : 890 % 4 = 2) :
    ∃ x y z w : ℕ, 890 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨3, 4, 24, 17, by norm_num, ⟨25, by norm_num⟩⟩
private theorem exists_891 (ho : 891 % 4 = 2) :
    ∃ x y z w : ℕ, 891 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_892 (ho : 892 % 4 = 2) :
    ∃ x y z w : ℕ, 892 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_893 (ho : 893 % 4 = 2) :
    ∃ x y z w : ℕ, 893 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_894 (ho : 894 % 4 = 2) :
    ∃ x y z w : ℕ, 894 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 21, 14, 16, by norm_num, ⟨16, by norm_num⟩⟩
private theorem exists_895 (ho : 895 % 4 = 2) :
    ∃ x y z w : ℕ, 895 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_896 (ho : 896 % 4 = 2) :
    ∃ x y z w : ℕ, 896 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_897 (ho : 897 % 4 = 2) :
    ∃ x y z w : ℕ, 897 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_898 (ho : 898 % 4 = 2) :
    ∃ x y z w : ℕ, 898 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 8, 28, 7, by norm_num, ⟨61, by norm_num⟩⟩
private theorem exists_899 (ho : 899 % 4 = 2) :
    ∃ x y z w : ℕ, 899 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_900 (ho : 900 % 4 = 2) :
    ∃ x y z w : ℕ, 900 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_block_301_320 (n : ℕ) (hlo : 301 ≤ n) (hhi : n ≤ 320) (ho : n % 4 = 2) :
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
private theorem exists_block_321_340 (n : ℕ) (hlo : 321 ≤ n) (hhi : n ≤ 340) (ho : n % 4 = 2) :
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
private theorem exists_block_341_360 (n : ℕ) (hlo : 341 ≤ n) (hhi : n ≤ 360) (ho : n % 4 = 2) :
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
private theorem exists_block_361_380 (n : ℕ) (hlo : 361 ≤ n) (hhi : n ≤ 380) (ho : n % 4 = 2) :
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
private theorem exists_block_381_400 (n : ℕ) (hlo : 381 ≤ n) (hhi : n ≤ 400) (ho : n % 4 = 2) :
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
private theorem exists_block_401_420 (n : ℕ) (hlo : 401 ≤ n) (hhi : n ≤ 420) (ho : n % 4 = 2) :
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
private theorem exists_block_421_440 (n : ℕ) (hlo : 421 ≤ n) (hhi : n ≤ 440) (ho : n % 4 = 2) :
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
private theorem exists_block_441_460 (n : ℕ) (hlo : 441 ≤ n) (hhi : n ≤ 460) (ho : n % 4 = 2) :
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
private theorem exists_block_461_480 (n : ℕ) (hlo : 461 ≤ n) (hhi : n ≤ 480) (ho : n % 4 = 2) :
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
private theorem exists_block_481_500 (n : ℕ) (hlo : 481 ≤ n) (hhi : n ≤ 500) (ho : n % 4 = 2) :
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
private theorem exists_block_501_520 (n : ℕ) (hlo : 501 ≤ n) (hhi : n ≤ 520) (ho : n % 4 = 2) :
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
private theorem exists_block_521_540 (n : ℕ) (hlo : 521 ≤ n) (hhi : n ≤ 540) (ho : n % 4 = 2) :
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
private theorem exists_block_541_560 (n : ℕ) (hlo : 541 ≤ n) (hhi : n ≤ 560) (ho : n % 4 = 2) :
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
private theorem exists_block_561_580 (n : ℕ) (hlo : 561 ≤ n) (hhi : n ≤ 580) (ho : n % 4 = 2) :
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
private theorem exists_block_581_600 (n : ℕ) (hlo : 581 ≤ n) (hhi : n ≤ 600) (ho : n % 4 = 2) :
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
private theorem exists_block_601_620 (n : ℕ) (hlo : 601 ≤ n) (hhi : n ≤ 620) (ho : n % 4 = 2) :
    ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) := by
  interval_cases n
  · exact exists_601 ho
  · exact exists_602 ho
  · exact exists_603 ho
  · exact exists_604 ho
  · exact exists_605 ho
  · exact exists_606 ho
  · exact exists_607 ho
  · exact exists_608 ho
  · exact exists_609 ho
  · exact exists_610 ho
  · exact exists_611 ho
  · exact exists_612 ho
  · exact exists_613 ho
  · exact exists_614 ho
  · exact exists_615 ho
  · exact exists_616 ho
  · exact exists_617 ho
  · exact exists_618 ho
  · exact exists_619 ho
  · exact exists_620 ho
private theorem exists_block_621_640 (n : ℕ) (hlo : 621 ≤ n) (hhi : n ≤ 640) (ho : n % 4 = 2) :
    ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) := by
  interval_cases n
  · exact exists_621 ho
  · exact exists_622 ho
  · exact exists_623 ho
  · exact exists_624 ho
  · exact exists_625 ho
  · exact exists_626 ho
  · exact exists_627 ho
  · exact exists_628 ho
  · exact exists_629 ho
  · exact exists_630 ho
  · exact exists_631 ho
  · exact exists_632 ho
  · exact exists_633 ho
  · exact exists_634 ho
  · exact exists_635 ho
  · exact exists_636 ho
  · exact exists_637 ho
  · exact exists_638 ho
  · exact exists_639 ho
  · exact exists_640 ho
private theorem exists_block_641_660 (n : ℕ) (hlo : 641 ≤ n) (hhi : n ≤ 660) (ho : n % 4 = 2) :
    ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) := by
  interval_cases n
  · exact exists_641 ho
  · exact exists_642 ho
  · exact exists_643 ho
  · exact exists_644 ho
  · exact exists_645 ho
  · exact exists_646 ho
  · exact exists_647 ho
  · exact exists_648 ho
  · exact exists_649 ho
  · exact exists_650 ho
  · exact exists_651 ho
  · exact exists_652 ho
  · exact exists_653 ho
  · exact exists_654 ho
  · exact exists_655 ho
  · exact exists_656 ho
  · exact exists_657 ho
  · exact exists_658 ho
  · exact exists_659 ho
  · exact exists_660 ho
private theorem exists_block_661_680 (n : ℕ) (hlo : 661 ≤ n) (hhi : n ≤ 680) (ho : n % 4 = 2) :
    ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) := by
  interval_cases n
  · exact exists_661 ho
  · exact exists_662 ho
  · exact exists_663 ho
  · exact exists_664 ho
  · exact exists_665 ho
  · exact exists_666 ho
  · exact exists_667 ho
  · exact exists_668 ho
  · exact exists_669 ho
  · exact exists_670 ho
  · exact exists_671 ho
  · exact exists_672 ho
  · exact exists_673 ho
  · exact exists_674 ho
  · exact exists_675 ho
  · exact exists_676 ho
  · exact exists_677 ho
  · exact exists_678 ho
  · exact exists_679 ho
  · exact exists_680 ho
private theorem exists_block_681_700 (n : ℕ) (hlo : 681 ≤ n) (hhi : n ≤ 700) (ho : n % 4 = 2) :
    ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) := by
  interval_cases n
  · exact exists_681 ho
  · exact exists_682 ho
  · exact exists_683 ho
  · exact exists_684 ho
  · exact exists_685 ho
  · exact exists_686 ho
  · exact exists_687 ho
  · exact exists_688 ho
  · exact exists_689 ho
  · exact exists_690 ho
  · exact exists_691 ho
  · exact exists_692 ho
  · exact exists_693 ho
  · exact exists_694 ho
  · exact exists_695 ho
  · exact exists_696 ho
  · exact exists_697 ho
  · exact exists_698 ho
  · exact exists_699 ho
  · exact exists_700 ho
private theorem exists_block_701_720 (n : ℕ) (hlo : 701 ≤ n) (hhi : n ≤ 720) (ho : n % 4 = 2) :
    ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) := by
  interval_cases n
  · exact exists_701 ho
  · exact exists_702 ho
  · exact exists_703 ho
  · exact exists_704 ho
  · exact exists_705 ho
  · exact exists_706 ho
  · exact exists_707 ho
  · exact exists_708 ho
  · exact exists_709 ho
  · exact exists_710 ho
  · exact exists_711 ho
  · exact exists_712 ho
  · exact exists_713 ho
  · exact exists_714 ho
  · exact exists_715 ho
  · exact exists_716 ho
  · exact exists_717 ho
  · exact exists_718 ho
  · exact exists_719 ho
  · exact exists_720 ho
private theorem exists_block_721_740 (n : ℕ) (hlo : 721 ≤ n) (hhi : n ≤ 740) (ho : n % 4 = 2) :
    ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) := by
  interval_cases n
  · exact exists_721 ho
  · exact exists_722 ho
  · exact exists_723 ho
  · exact exists_724 ho
  · exact exists_725 ho
  · exact exists_726 ho
  · exact exists_727 ho
  · exact exists_728 ho
  · exact exists_729 ho
  · exact exists_730 ho
  · exact exists_731 ho
  · exact exists_732 ho
  · exact exists_733 ho
  · exact exists_734 ho
  · exact exists_735 ho
  · exact exists_736 ho
  · exact exists_737 ho
  · exact exists_738 ho
  · exact exists_739 ho
  · exact exists_740 ho
private theorem exists_block_741_760 (n : ℕ) (hlo : 741 ≤ n) (hhi : n ≤ 760) (ho : n % 4 = 2) :
    ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) := by
  interval_cases n
  · exact exists_741 ho
  · exact exists_742 ho
  · exact exists_743 ho
  · exact exists_744 ho
  · exact exists_745 ho
  · exact exists_746 ho
  · exact exists_747 ho
  · exact exists_748 ho
  · exact exists_749 ho
  · exact exists_750 ho
  · exact exists_751 ho
  · exact exists_752 ho
  · exact exists_753 ho
  · exact exists_754 ho
  · exact exists_755 ho
  · exact exists_756 ho
  · exact exists_757 ho
  · exact exists_758 ho
  · exact exists_759 ho
  · exact exists_760 ho
private theorem exists_block_761_780 (n : ℕ) (hlo : 761 ≤ n) (hhi : n ≤ 780) (ho : n % 4 = 2) :
    ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) := by
  interval_cases n
  · exact exists_761 ho
  · exact exists_762 ho
  · exact exists_763 ho
  · exact exists_764 ho
  · exact exists_765 ho
  · exact exists_766 ho
  · exact exists_767 ho
  · exact exists_768 ho
  · exact exists_769 ho
  · exact exists_770 ho
  · exact exists_771 ho
  · exact exists_772 ho
  · exact exists_773 ho
  · exact exists_774 ho
  · exact exists_775 ho
  · exact exists_776 ho
  · exact exists_777 ho
  · exact exists_778 ho
  · exact exists_779 ho
  · exact exists_780 ho
private theorem exists_block_781_800 (n : ℕ) (hlo : 781 ≤ n) (hhi : n ≤ 800) (ho : n % 4 = 2) :
    ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) := by
  interval_cases n
  · exact exists_781 ho
  · exact exists_782 ho
  · exact exists_783 ho
  · exact exists_784 ho
  · exact exists_785 ho
  · exact exists_786 ho
  · exact exists_787 ho
  · exact exists_788 ho
  · exact exists_789 ho
  · exact exists_790 ho
  · exact exists_791 ho
  · exact exists_792 ho
  · exact exists_793 ho
  · exact exists_794 ho
  · exact exists_795 ho
  · exact exists_796 ho
  · exact exists_797 ho
  · exact exists_798 ho
  · exact exists_799 ho
  · exact exists_800 ho
private theorem exists_block_801_820 (n : ℕ) (hlo : 801 ≤ n) (hhi : n ≤ 820) (ho : n % 4 = 2) :
    ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) := by
  interval_cases n
  · exact exists_801 ho
  · exact exists_802 ho
  · exact exists_803 ho
  · exact exists_804 ho
  · exact exists_805 ho
  · exact exists_806 ho
  · exact exists_807 ho
  · exact exists_808 ho
  · exact exists_809 ho
  · exact exists_810 ho
  · exact exists_811 ho
  · exact exists_812 ho
  · exact exists_813 ho
  · exact exists_814 ho
  · exact exists_815 ho
  · exact exists_816 ho
  · exact exists_817 ho
  · exact exists_818 ho
  · exact exists_819 ho
  · exact exists_820 ho
private theorem exists_block_821_840 (n : ℕ) (hlo : 821 ≤ n) (hhi : n ≤ 840) (ho : n % 4 = 2) :
    ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) := by
  interval_cases n
  · exact exists_821 ho
  · exact exists_822 ho
  · exact exists_823 ho
  · exact exists_824 ho
  · exact exists_825 ho
  · exact exists_826 ho
  · exact exists_827 ho
  · exact exists_828 ho
  · exact exists_829 ho
  · exact exists_830 ho
  · exact exists_831 ho
  · exact exists_832 ho
  · exact exists_833 ho
  · exact exists_834 ho
  · exact exists_835 ho
  · exact exists_836 ho
  · exact exists_837 ho
  · exact exists_838 ho
  · exact exists_839 ho
  · exact exists_840 ho
private theorem exists_block_841_860 (n : ℕ) (hlo : 841 ≤ n) (hhi : n ≤ 860) (ho : n % 4 = 2) :
    ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) := by
  interval_cases n
  · exact exists_841 ho
  · exact exists_842 ho
  · exact exists_843 ho
  · exact exists_844 ho
  · exact exists_845 ho
  · exact exists_846 ho
  · exact exists_847 ho
  · exact exists_848 ho
  · exact exists_849 ho
  · exact exists_850 ho
  · exact exists_851 ho
  · exact exists_852 ho
  · exact exists_853 ho
  · exact exists_854 ho
  · exact exists_855 ho
  · exact exists_856 ho
  · exact exists_857 ho
  · exact exists_858 ho
  · exact exists_859 ho
  · exact exists_860 ho
private theorem exists_block_861_880 (n : ℕ) (hlo : 861 ≤ n) (hhi : n ≤ 880) (ho : n % 4 = 2) :
    ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) := by
  interval_cases n
  · exact exists_861 ho
  · exact exists_862 ho
  · exact exists_863 ho
  · exact exists_864 ho
  · exact exists_865 ho
  · exact exists_866 ho
  · exact exists_867 ho
  · exact exists_868 ho
  · exact exists_869 ho
  · exact exists_870 ho
  · exact exists_871 ho
  · exact exists_872 ho
  · exact exists_873 ho
  · exact exists_874 ho
  · exact exists_875 ho
  · exact exists_876 ho
  · exact exists_877 ho
  · exact exists_878 ho
  · exact exists_879 ho
  · exact exists_880 ho
private theorem exists_block_881_900 (n : ℕ) (hlo : 881 ≤ n) (hhi : n ≤ 900) (ho : n % 4 = 2) :
    ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) := by
  interval_cases n
  · exact exists_881 ho
  · exact exists_882 ho
  · exact exists_883 ho
  · exact exists_884 ho
  · exact exists_885 ho
  · exact exists_886 ho
  · exact exists_887 ho
  · exact exists_888 ho
  · exact exists_889 ho
  · exact exists_890 ho
  · exact exists_891 ho
  · exact exists_892 ho
  · exact exists_893 ho
  · exact exists_894 ho
  · exact exists_895 ho
  · exact exists_896 ho
  · exact exists_897 ho
  · exact exists_898 ho
  · exact exists_899 ho
  · exact exists_900 ho

private theorem exists_of_range (n : ℕ) (hn : 300 < n) (hN : n ≤ 900) (ho : n % 4 = 2) :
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
  rcases Nat.lt_or_ge n 601 with h601 | h601
  · exact exists_block_581_600 n h581 (Nat.lt_succ_iff.mp h601) ho
  rcases Nat.lt_or_ge n 621 with h621 | h621
  · exact exists_block_601_620 n h601 (Nat.lt_succ_iff.mp h621) ho
  rcases Nat.lt_or_ge n 641 with h641 | h641
  · exact exists_block_621_640 n h621 (Nat.lt_succ_iff.mp h641) ho
  rcases Nat.lt_or_ge n 661 with h661 | h661
  · exact exists_block_641_660 n h641 (Nat.lt_succ_iff.mp h661) ho
  rcases Nat.lt_or_ge n 681 with h681 | h681
  · exact exists_block_661_680 n h661 (Nat.lt_succ_iff.mp h681) ho
  rcases Nat.lt_or_ge n 701 with h701 | h701
  · exact exists_block_681_700 n h681 (Nat.lt_succ_iff.mp h701) ho
  rcases Nat.lt_or_ge n 721 with h721 | h721
  · exact exists_block_701_720 n h701 (Nat.lt_succ_iff.mp h721) ho
  rcases Nat.lt_or_ge n 741 with h741 | h741
  · exact exists_block_721_740 n h721 (Nat.lt_succ_iff.mp h741) ho
  rcases Nat.lt_or_ge n 761 with h761 | h761
  · exact exists_block_741_760 n h741 (Nat.lt_succ_iff.mp h761) ho
  rcases Nat.lt_or_ge n 781 with h781 | h781
  · exact exists_block_761_780 n h761 (Nat.lt_succ_iff.mp h781) ho
  rcases Nat.lt_or_ge n 801 with h801 | h801
  · exact exists_block_781_800 n h781 (Nat.lt_succ_iff.mp h801) ho
  rcases Nat.lt_or_ge n 821 with h821 | h821
  · exact exists_block_801_820 n h801 (Nat.lt_succ_iff.mp h821) ho
  rcases Nat.lt_or_ge n 841 with h841 | h841
  · exact exists_block_821_840 n h821 (Nat.lt_succ_iff.mp h841) ho
  rcases Nat.lt_or_ge n 861 with h861 | h861
  · exact exists_block_841_860 n h841 (Nat.lt_succ_iff.mp h861) ho
  rcases Nat.lt_or_ge n 881 with h881 | h881
  · exact exists_block_861_880 n h861 (Nat.lt_succ_iff.mp h881) ho
  exact exists_block_881_900 n h881 hN ho

def H1 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 900 → n % 4 = 2 →
    ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ)

def H2 : Prop :=
  ∀ n : ℕ, 900 < n → n % 4 = 2 →
    ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ)

theorem H1_holds : H1 := by
  intro n hn hN ho
  exact exists_of_range n hn hN ho

theorem main : H1 → H2 → OMA.R_oeis_a271778_R1_H2_R1.H2 := by
  intro h1 h2 n hn ho
  rcases Nat.lt_or_ge 900 n with h | h
  · exact h2 n h ho
  · exact h1 n hn h ho

end OMA.R_oeis_a271778_R1_H2_R1_H2_R1
