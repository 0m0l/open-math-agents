import OMAReductions.R_oeis_a282863_R1
import Mathlib

/-
  Every n with 300 < n ≤ 400 is an explicit sum of four squares such that
  72 x ^ 3 + (y - z) ^ 3 is four times a square. The leftover is the same
  claim for every n > 400.
-/

namespace OMA.R_oeis_a282863_R1_H2_R1

private theorem exists_301 :
    ∃ x y z w : ℕ, 301 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ ∃ m : ℤ, (72 * x ^ 3 + (y - z) ^ 3 : ℤ) = (2 * m) ^ 2 :=
  ⟨2, 2, 2, 17, by decide, ⟨(12 : ℤ), by decide⟩⟩
private theorem exists_302 :
    ∃ x y z w : ℕ, 302 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ ∃ m : ℤ, (72 * x ^ 3 + (y - z) ^ 3 : ℤ) = (2 * m) ^ 2 :=
  ⟨0, 9, 5, 14, by decide, ⟨(4 : ℤ), by decide⟩⟩
private theorem exists_303 :
    ∃ x y z w : ℕ, 303 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ ∃ m : ℤ, (72 * x ^ 3 + (y - z) ^ 3 : ℤ) = (2 * m) ^ 2 :=
  ⟨1, 9, 11, 10, by decide, ⟨(4 : ℤ), by decide⟩⟩
private theorem exists_304 :
    ∃ x y z w : ℕ, 304 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ ∃ m : ℤ, (72 * x ^ 3 + (y - z) ^ 3 : ℤ) = (2 * m) ^ 2 :=
  ⟨0, 12, 12, 4, by decide, ⟨(0 : ℤ), by decide⟩⟩
private theorem exists_305 :
    ∃ x y z w : ℕ, 305 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ ∃ m : ℤ, (72 * x ^ 3 + (y - z) ^ 3 : ℤ) = (2 * m) ^ 2 :=
  ⟨0, 4, 0, 17, by decide, ⟨(4 : ℤ), by decide⟩⟩
private theorem exists_306 :
    ∃ x y z w : ℕ, 306 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ ∃ m : ℤ, (72 * x ^ 3 + (y - z) ^ 3 : ℤ) = (2 * m) ^ 2 :=
  ⟨0, 5, 5, 16, by decide, ⟨(0 : ℤ), by decide⟩⟩
private theorem exists_307 :
    ∃ x y z w : ℕ, 307 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ ∃ m : ℤ, (72 * x ^ 3 + (y - z) ^ 3 : ℤ) = (2 * m) ^ 2 :=
  ⟨0, 3, 3, 17, by decide, ⟨(0 : ℤ), by decide⟩⟩
private theorem exists_308 :
    ∃ x y z w : ℕ, 308 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ ∃ m : ℤ, (72 * x ^ 3 + (y - z) ^ 3 : ℤ) = (2 * m) ^ 2 :=
  ⟨0, 12, 8, 10, by decide, ⟨(4 : ℤ), by decide⟩⟩
private theorem exists_309 :
    ∃ x y z w : ℕ, 309 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ ∃ m : ℤ, (72 * x ^ 3 + (y - z) ^ 3 : ℤ) = (2 * m) ^ 2 :=
  ⟨1, 4, 6, 16, by decide, ⟨(4 : ℤ), by decide⟩⟩
private theorem exists_310 :
    ∃ x y z w : ℕ, 310 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ ∃ m : ℤ, (72 * x ^ 3 + (y - z) ^ 3 : ℤ) = (2 * m) ^ 2 :=
  ⟨1, 2, 4, 17, by decide, ⟨(4 : ℤ), by decide⟩⟩
private theorem exists_311 :
    ∃ x y z w : ℕ, 311 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ ∃ m : ℤ, (72 * x ^ 3 + (y - z) ^ 3 : ℤ) = (2 * m) ^ 2 :=
  ⟨2, 1, 9, 15, by decide, ⟨(4 : ℤ), by decide⟩⟩
private theorem exists_312 :
    ∃ x y z w : ℕ, 312 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ ∃ m : ℤ, (72 * x ^ 3 + (y - z) ^ 3 : ℤ) = (2 * m) ^ 2 :=
  ⟨0, 14, 10, 4, by decide, ⟨(4 : ℤ), by decide⟩⟩
private theorem exists_313 :
    ∃ x y z w : ℕ, 313 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ ∃ m : ℤ, (72 * x ^ 3 + (y - z) ^ 3 : ℤ) = (2 * m) ^ 2 :=
  ⟨0, 12, 12, 5, by decide, ⟨(0 : ℤ), by decide⟩⟩
private theorem exists_314 :
    ∃ x y z w : ℕ, 314 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ ∃ m : ℤ, (72 * x ^ 3 + (y - z) ^ 3 : ℤ) = (2 * m) ^ 2 :=
  ⟨0, 7, 3, 16, by decide, ⟨(4 : ℤ), by decide⟩⟩
private theorem exists_315 :
    ∃ x y z w : ℕ, 315 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ ∃ m : ℤ, (72 * x ^ 3 + (y - z) ^ 3 : ℤ) = (2 * m) ^ 2 :=
  ⟨0, 5, 1, 17, by decide, ⟨(4 : ℤ), by decide⟩⟩
private theorem exists_316 :
    ∃ x y z w : ℕ, 316 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ ∃ m : ℤ, (72 * x ^ 3 + (y - z) ^ 3 : ℤ) = (2 * m) ^ 2 :=
  ⟨1, 11, 13, 5, by decide, ⟨(4 : ℤ), by decide⟩⟩
private theorem exists_317 :
    ∃ x y z w : ℕ, 317 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ ∃ m : ℤ, (72 * x ^ 3 + (y - z) ^ 3 : ℤ) = (2 * m) ^ 2 :=
  ⟨2, 6, 14, 9, by decide, ⟨(4 : ℤ), by decide⟩⟩
private theorem exists_318 :
    ∃ x y z w : ℕ, 318 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ ∃ m : ℤ, (72 * x ^ 3 + (y - z) ^ 3 : ℤ) = (2 * m) ^ 2 :=
  ⟨2, 13, 1, 12, by decide, ⟨(24 : ℤ), by decide⟩⟩
private theorem exists_319 :
    ∃ x y z w : ℕ, 319 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ ∃ m : ℤ, (72 * x ^ 3 + (y - z) ^ 3 : ℤ) = (2 * m) ^ 2 :=
  ⟨2, 5, 13, 11, by decide, ⟨(4 : ℤ), by decide⟩⟩
private theorem exists_320 :
    ∃ x y z w : ℕ, 320 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ ∃ m : ℤ, (72 * x ^ 3 + (y - z) ^ 3 : ℤ) = (2 * m) ^ 2 :=
  ⟨0, 16, 0, 8, by decide, ⟨(32 : ℤ), by decide⟩⟩
private theorem exists_321 :
    ∃ x y z w : ℕ, 321 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ ∃ m : ℤ, (72 * x ^ 3 + (y - z) ^ 3 : ℤ) = (2 * m) ^ 2 :=
  ⟨0, 4, 4, 17, by decide, ⟨(0 : ℤ), by decide⟩⟩
private theorem exists_322 :
    ∃ x y z w : ℕ, 322 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ ∃ m : ℤ, (72 * x ^ 3 + (y - z) ^ 3 : ℤ) = (2 * m) ^ 2 :=
  ⟨2, 17, 5, 2, by decide, ⟨(24 : ℤ), by decide⟩⟩
private theorem exists_323 :
    ∃ x y z w : ℕ, 323 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ ∃ m : ℤ, (72 * x ^ 3 + (y - z) ^ 3 : ℤ) = (2 * m) ^ 2 :=
  ⟨0, 7, 7, 15, by decide, ⟨(0 : ℤ), by decide⟩⟩
private theorem exists_324 :
    ∃ x y z w : ℕ, 324 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ ∃ m : ℤ, (72 * x ^ 3 + (y - z) ^ 3 : ℤ) = (2 * m) ^ 2 :=
  ⟨0, 0, 0, 18, by decide, ⟨(0 : ℤ), by decide⟩⟩
private theorem exists_325 :
    ∃ x y z w : ℕ, 325 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ ∃ m : ℤ, (72 * x ^ 3 + (y - z) ^ 3 : ℤ) = (2 * m) ^ 2 :=
  ⟨2, 4, 4, 17, by decide, ⟨(12 : ℤ), by decide⟩⟩
private theorem exists_326 :
    ∃ x y z w : ℕ, 326 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ ∃ m : ℤ, (72 * x ^ 3 + (y - z) ^ 3 : ℤ) = (2 * m) ^ 2 :=
  ⟨0, 1, 1, 18, by decide, ⟨(0 : ℤ), by decide⟩⟩
private theorem exists_327 :
    ∃ x y z w : ℕ, 327 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ ∃ m : ℤ, (72 * x ^ 3 + (y - z) ^ 3 : ℤ) = (2 * m) ^ 2 :=
  ⟨1, 7, 9, 14, by decide, ⟨(4 : ℤ), by decide⟩⟩
private theorem exists_328 :
    ∃ x y z w : ℕ, 328 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ ∃ m : ℤ, (72 * x ^ 3 + (y - z) ^ 3 : ℤ) = (2 * m) ^ 2 :=
  ⟨0, 6, 6, 16, by decide, ⟨(0 : ℤ), by decide⟩⟩
private theorem exists_329 :
    ∃ x y z w : ℕ, 329 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ ∃ m : ℤ, (72 * x ^ 3 + (y - z) ^ 3 : ℤ) = (2 * m) ^ 2 :=
  ⟨0, 6, 2, 17, by decide, ⟨(4 : ℤ), by decide⟩⟩
private theorem exists_330 :
    ∃ x y z w : ℕ, 330 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ ∃ m : ℤ, (72 * x ^ 3 + (y - z) ^ 3 : ℤ) = (2 * m) ^ 2 :=
  ⟨2, 1, 1, 18, by decide, ⟨(12 : ℤ), by decide⟩⟩
private theorem exists_331 :
    ∃ x y z w : ℕ, 331 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ ∃ m : ℤ, (72 * x ^ 3 + (y - z) ^ 3 : ℤ) = (2 * m) ^ 2 :=
  ⟨0, 9, 5, 15, by decide, ⟨(4 : ℤ), by decide⟩⟩
private theorem exists_332 :
    ∃ x y z w : ℕ, 332 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ ∃ m : ℤ, (72 * x ^ 3 + (y - z) ^ 3 : ℤ) = (2 * m) ^ 2 :=
  ⟨0, 2, 2, 18, by decide, ⟨(0 : ℤ), by decide⟩⟩
private theorem exists_333 :
    ∃ x y z w : ℕ, 333 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ ∃ m : ℤ, (72 * x ^ 3 + (y - z) ^ 3 : ℤ) = (2 * m) ^ 2 :=
  ⟨2, 2, 10, 15, by decide, ⟨(4 : ℤ), by decide⟩⟩
private theorem exists_334 :
    ∃ x y z w : ℕ, 334 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ ∃ m : ℤ, (72 * x ^ 3 + (y - z) ^ 3 : ℤ) = (2 * m) ^ 2 :=
  ⟨1, 8, 10, 13, by decide, ⟨(4 : ℤ), by decide⟩⟩
private theorem exists_335 :
    ∃ x y z w : ℕ, 335 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ ∃ m : ℤ, (72 * x ^ 3 + (y - z) ^ 3 : ℤ) = (2 * m) ^ 2 :=
  ⟨1, 1, 3, 18, by decide, ⟨(4 : ℤ), by decide⟩⟩
private theorem exists_336 :
    ∃ x y z w : ℕ, 336 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ ∃ m : ℤ, (72 * x ^ 3 + (y - z) ^ 3 : ℤ) = (2 * m) ^ 2 :=
  ⟨0, 8, 4, 16, by decide, ⟨(4 : ℤ), by decide⟩⟩
private theorem exists_337 :
    ∃ x y z w : ℕ, 337 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ ∃ m : ℤ, (72 * x ^ 3 + (y - z) ^ 3 : ℤ) = (2 * m) ^ 2 :=
  ⟨0, 12, 12, 7, by decide, ⟨(0 : ℤ), by decide⟩⟩
private theorem exists_338 :
    ∃ x y z w : ℕ, 338 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ ∃ m : ℤ, (72 * x ^ 3 + (y - z) ^ 3 : ℤ) = (2 * m) ^ 2 :=
  ⟨0, 13, 13, 0, by decide, ⟨(0 : ℤ), by decide⟩⟩
private theorem exists_339 :
    ∃ x y z w : ℕ, 339 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ ∃ m : ℤ, (72 * x ^ 3 + (y - z) ^ 3 : ℤ) = (2 * m) ^ 2 :=
  ⟨0, 5, 5, 17, by decide, ⟨(0 : ℤ), by decide⟩⟩
private theorem exists_340 :
    ∃ x y z w : ℕ, 340 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ ∃ m : ℤ, (72 * x ^ 3 + (y - z) ^ 3 : ℤ) = (2 * m) ^ 2 :=
  ⟨0, 4, 0, 18, by decide, ⟨(4 : ℤ), by decide⟩⟩
private theorem exists_341 :
    ∃ x y z w : ℕ, 341 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ ∃ m : ℤ, (72 * x ^ 3 + (y - z) ^ 3 : ℤ) = (2 * m) ^ 2 :=
  ⟨1, 12, 14, 0, by decide, ⟨(4 : ℤ), by decide⟩⟩
private theorem exists_342 :
    ∃ x y z w : ℕ, 342 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ ∃ m : ℤ, (72 * x ^ 3 + (y - z) ^ 3 : ℤ) = (2 * m) ^ 2 :=
  ⟨0, 3, 3, 18, by decide, ⟨(0 : ℤ), by decide⟩⟩
private theorem exists_343 :
    ∃ x y z w : ℕ, 343 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ ∃ m : ℤ, (72 * x ^ 3 + (y - z) ^ 3 : ℤ) = (2 * m) ^ 2 :=
  ⟨2, 5, 5, 17, by decide, ⟨(12 : ℤ), by decide⟩⟩
private theorem exists_344 :
    ∃ x y z w : ℕ, 344 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ ∃ m : ℤ, (72 * x ^ 3 + (y - z) ^ 3 : ℤ) = (2 * m) ^ 2 :=
  ⟨0, 10, 10, 12, by decide, ⟨(0 : ℤ), by decide⟩⟩
private theorem exists_345 :
    ∃ x y z w : ℕ, 345 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ ∃ m : ℤ, (72 * x ^ 3 + (y - z) ^ 3 : ℤ) = (2 * m) ^ 2 :=
  ⟨0, 14, 10, 7, by decide, ⟨(4 : ℤ), by decide⟩⟩
private theorem exists_346 :
    ∃ x y z w : ℕ, 346 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ ∃ m : ℤ, (72 * x ^ 3 + (y - z) ^ 3 : ℤ) = (2 * m) ^ 2 :=
  ⟨0, 15, 11, 0, by decide, ⟨(4 : ℤ), by decide⟩⟩
private theorem exists_347 :
    ∃ x y z w : ℕ, 347 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ ∃ m : ℤ, (72 * x ^ 3 + (y - z) ^ 3 : ℤ) = (2 * m) ^ 2 :=
  ⟨0, 7, 3, 17, by decide, ⟨(4 : ℤ), by decide⟩⟩
private theorem exists_348 :
    ∃ x y z w : ℕ, 348 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ ∃ m : ℤ, (72 * x ^ 3 + (y - z) ^ 3 : ℤ) = (2 * m) ^ 2 :=
  ⟨2, 10, 10, 12, by decide, ⟨(12 : ℤ), by decide⟩⟩
private theorem exists_349 :
    ∃ x y z w : ℕ, 349 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ ∃ m : ℤ, (72 * x ^ 3 + (y - z) ^ 3 : ℤ) = (2 * m) ^ 2 :=
  ⟨2, 8, 16, 5, by decide, ⟨(4 : ℤ), by decide⟩⟩
private theorem exists_350 :
    ∃ x y z w : ℕ, 350 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ ∃ m : ℤ, (72 * x ^ 3 + (y - z) ^ 3 : ℤ) = (2 * m) ^ 2 :=
  ⟨0, 5, 1, 18, by decide, ⟨(4 : ℤ), by decide⟩⟩
private theorem exists_351 :
    ∃ x y z w : ℕ, 351 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ ∃ m : ℤ, (72 * x ^ 3 + (y - z) ^ 3 : ℤ) = (2 * m) ^ 2 :=
  ⟨2, 13, 13, 3, by decide, ⟨(12 : ℤ), by decide⟩⟩
private theorem exists_352 :
    ∃ x y z w : ℕ, 352 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ ∃ m : ℤ, (72 * x ^ 3 + (y - z) ^ 3 : ℤ) = (2 * m) ^ 2 :=
  ⟨0, 12, 8, 12, by decide, ⟨(4 : ℤ), by decide⟩⟩
private theorem exists_353 :
    ∃ x y z w : ℕ, 353 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ ∃ m : ℤ, (72 * x ^ 3 + (y - z) ^ 3 : ℤ) = (2 * m) ^ 2 :=
  ⟨0, 8, 8, 15, by decide, ⟨(0 : ℤ), by decide⟩⟩
private theorem exists_354 :
    ∃ x y z w : ℕ, 354 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ ∃ m : ℤ, (72 * x ^ 3 + (y - z) ^ 3 : ℤ) = (2 * m) ^ 2 :=
  ⟨0, 7, 7, 16, by decide, ⟨(0 : ℤ), by decide⟩⟩
private theorem exists_355 :
    ∃ x y z w : ℕ, 355 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ ∃ m : ℤ, (72 * x ^ 3 + (y - z) ^ 3 : ℤ) = (2 * m) ^ 2 :=
  ⟨0, 15, 11, 3, by decide, ⟨(4 : ℤ), by decide⟩⟩
private theorem exists_356 :
    ∃ x y z w : ℕ, 356 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ ∃ m : ℤ, (72 * x ^ 3 + (y - z) ^ 3 : ℤ) = (2 * m) ^ 2 :=
  ⟨0, 4, 4, 18, by decide, ⟨(0 : ℤ), by decide⟩⟩
private theorem exists_357 :
    ∃ x y z w : ℕ, 357 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ ∃ m : ℤ, (72 * x ^ 3 + (y - z) ^ 3 : ℤ) = (2 * m) ^ 2 :=
  ⟨1, 6, 8, 16, by decide, ⟨(4 : ℤ), by decide⟩⟩
private theorem exists_358 :
    ∃ x y z w : ℕ, 358 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ ∃ m : ℤ, (72 * x ^ 3 + (y - z) ^ 3 : ℤ) = (2 * m) ^ 2 :=
  ⟨0, 9, 9, 14, by decide, ⟨(0 : ℤ), by decide⟩⟩
private theorem exists_359 :
    ∃ x y z w : ℕ, 359 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ ∃ m : ℤ, (72 * x ^ 3 + (y - z) ^ 3 : ℤ) = (2 * m) ^ 2 :=
  ⟨1, 3, 5, 18, by decide, ⟨(4 : ℤ), by decide⟩⟩
private theorem exists_360 :
    ∃ x y z w : ℕ, 360 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ ∃ m : ℤ, (72 * x ^ 3 + (y - z) ^ 3 : ℤ) = (2 * m) ^ 2 :=
  ⟨0, 14, 10, 8, by decide, ⟨(4 : ℤ), by decide⟩⟩
private theorem exists_361 :
    ∃ x y z w : ℕ, 361 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ ∃ m : ℤ, (72 * x ^ 3 + (y - z) ^ 3 : ℤ) = (2 * m) ^ 2 :=
  ⟨0, 0, 0, 19, by decide, ⟨(0 : ℤ), by decide⟩⟩
private theorem exists_362 :
    ∃ x y z w : ℕ, 362 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ ∃ m : ℤ, (72 * x ^ 3 + (y - z) ^ 3 : ℤ) = (2 * m) ^ 2 :=
  ⟨0, 9, 5, 16, by decide, ⟨(4 : ℤ), by decide⟩⟩
private theorem exists_363 :
    ∃ x y z w : ℕ, 363 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ ∃ m : ℤ, (72 * x ^ 3 + (y - z) ^ 3 : ℤ) = (2 * m) ^ 2 :=
  ⟨0, 1, 1, 19, by decide, ⟨(0 : ℤ), by decide⟩⟩
private theorem exists_364 :
    ∃ x y z w : ℕ, 364 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ ∃ m : ℤ, (72 * x ^ 3 + (y - z) ^ 3 : ℤ) = (2 * m) ^ 2 :=
  ⟨0, 6, 2, 18, by decide, ⟨(4 : ℤ), by decide⟩⟩
private theorem exists_365 :
    ∃ x y z w : ℕ, 365 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ ∃ m : ℤ, (72 * x ^ 3 + (y - z) ^ 3 : ℤ) = (2 * m) ^ 2 :=
  ⟨2, 0, 0, 19, by decide, ⟨(12 : ℤ), by decide⟩⟩
private theorem exists_366 :
    ∃ x y z w : ℕ, 366 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ ∃ m : ℤ, (72 * x ^ 3 + (y - z) ^ 3 : ℤ) = (2 * m) ^ 2 :=
  ⟨0, 11, 7, 14, by decide, ⟨(4 : ℤ), by decide⟩⟩
private theorem exists_367 :
    ∃ x y z w : ℕ, 367 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ ∃ m : ℤ, (72 * x ^ 3 + (y - z) ^ 3 : ℤ) = (2 * m) ^ 2 :=
  ⟨2, 1, 1, 19, by decide, ⟨(12 : ℤ), by decide⟩⟩
private theorem exists_368 :
    ∃ x y z w : ℕ, 368 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ ∃ m : ℤ, (72 * x ^ 3 + (y - z) ^ 3 : ℤ) = (2 * m) ^ 2 :=
  ⟨2, 18, 6, 2, by decide, ⟨(24 : ℤ), by decide⟩⟩
private theorem exists_369 :
    ∃ x y z w : ℕ, 369 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ ∃ m : ℤ, (72 * x ^ 3 + (y - z) ^ 3 : ℤ) = (2 * m) ^ 2 :=
  ⟨0, 2, 2, 19, by decide, ⟨(0 : ℤ), by decide⟩⟩
private theorem exists_370 :
    ∃ x y z w : ℕ, 370 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ ∃ m : ℤ, (72 * x ^ 3 + (y - z) ^ 3 : ℤ) = (2 * m) ^ 2 :=
  ⟨0, 19, 3, 0, by decide, ⟨(32 : ℤ), by decide⟩⟩
private theorem exists_371 :
    ∃ x y z w : ℕ, 371 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ ∃ m : ℤ, (72 * x ^ 3 + (y - z) ^ 3 : ℤ) = (2 * m) ^ 2 :=
  ⟨0, 13, 9, 11, by decide, ⟨(4 : ℤ), by decide⟩⟩
private theorem exists_372 :
    ∃ x y z w : ℕ, 372 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ ∃ m : ℤ, (72 * x ^ 3 + (y - z) ^ 3 : ℤ) = (2 * m) ^ 2 :=
  ⟨1, 1, 3, 19, by decide, ⟨(4 : ℤ), by decide⟩⟩
private theorem exists_373 :
    ∃ x y z w : ℕ, 373 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ ∃ m : ℤ, (72 * x ^ 3 + (y - z) ^ 3 : ℤ) = (2 * m) ^ 2 :=
  ⟨2, 2, 2, 19, by decide, ⟨(12 : ℤ), by decide⟩⟩
private theorem exists_374 :
    ∃ x y z w : ℕ, 374 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ ∃ m : ℤ, (72 * x ^ 3 + (y - z) ^ 3 : ℤ) = (2 * m) ^ 2 :=
  ⟨0, 5, 5, 18, by decide, ⟨(0 : ℤ), by decide⟩⟩
private theorem exists_375 :
    ∃ x y z w : ℕ, 375 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ ∃ m : ℤ, (72 * x ^ 3 + (y - z) ^ 3 : ℤ) = (2 * m) ^ 2 :=
  ⟨2, 1, 9, 17, by decide, ⟨(4 : ℤ), by decide⟩⟩
private theorem exists_376 :
    ∃ x y z w : ℕ, 376 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ ∃ m : ℤ, (72 * x ^ 3 + (y - z) ^ 3 : ℤ) = (2 * m) ^ 2 :=
  ⟨2, 16, 4, 10, by decide, ⟨(24 : ℤ), by decide⟩⟩
private theorem exists_377 :
    ∃ x y z w : ℕ, 377 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ ∃ m : ℤ, (72 * x ^ 3 + (y - z) ^ 3 : ℤ) = (2 * m) ^ 2 :=
  ⟨0, 4, 0, 19, by decide, ⟨(4 : ℤ), by decide⟩⟩
private theorem exists_378 :
    ∃ x y z w : ℕ, 378 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ ∃ m : ℤ, (72 * x ^ 3 + (y - z) ^ 3 : ℤ) = (2 * m) ^ 2 :=
  ⟨2, 5, 5, 18, by decide, ⟨(12 : ℤ), by decide⟩⟩
private theorem exists_379 :
    ∃ x y z w : ℕ, 379 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ ∃ m : ℤ, (72 * x ^ 3 + (y - z) ^ 3 : ℤ) = (2 * m) ^ 2 :=
  ⟨0, 3, 3, 19, by decide, ⟨(0 : ℤ), by decide⟩⟩
private theorem exists_380 :
    ∃ x y z w : ℕ, 380 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ ∃ m : ℤ, (72 * x ^ 3 + (y - z) ^ 3 : ℤ) = (2 * m) ^ 2 :=
  ⟨2, 6, 14, 12, by decide, ⟨(4 : ℤ), by decide⟩⟩
private theorem exists_381 :
    ∃ x y z w : ℕ, 381 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ ∃ m : ℤ, (72 * x ^ 3 + (y - z) ^ 3 : ℤ) = (2 * m) ^ 2 :=
  ⟨5, 10, 0, 16, by decide, ⟨(50 : ℤ), by decide⟩⟩
private theorem exists_382 :
    ∃ x y z w : ℕ, 382 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ ∃ m : ℤ, (72 * x ^ 3 + (y - z) ^ 3 : ℤ) = (2 * m) ^ 2 :=
  ⟨0, 7, 3, 18, by decide, ⟨(4 : ℤ), by decide⟩⟩
private theorem exists_383 :
    ∃ x y z w : ℕ, 383 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ ∃ m : ℤ, (72 * x ^ 3 + (y - z) ^ 3 : ℤ) = (2 * m) ^ 2 :=
  ⟨2, 3, 3, 19, by decide, ⟨(12 : ℤ), by decide⟩⟩
private theorem exists_384 :
    ∃ x y z w : ℕ, 384 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ ∃ m : ℤ, (72 * x ^ 3 + (y - z) ^ 3 : ℤ) = (2 * m) ^ 2 :=
  ⟨0, 8, 8, 16, by decide, ⟨(0 : ℤ), by decide⟩⟩
private theorem exists_385 :
    ∃ x y z w : ℕ, 385 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ ∃ m : ℤ, (72 * x ^ 3 + (y - z) ^ 3 : ℤ) = (2 * m) ^ 2 :=
  ⟨3, 4, 6, 18, by decide, ⟨(22 : ℤ), by decide⟩⟩
private theorem exists_386 :
    ∃ x y z w : ℕ, 386 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ ∃ m : ℤ, (72 * x ^ 3 + (y - z) ^ 3 : ℤ) = (2 * m) ^ 2 :=
  ⟨0, 11, 11, 12, by decide, ⟨(0 : ℤ), by decide⟩⟩
private theorem exists_387 :
    ∃ x y z w : ℕ, 387 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ ∃ m : ℤ, (72 * x ^ 3 + (y - z) ^ 3 : ℤ) = (2 * m) ^ 2 :=
  ⟨0, 5, 1, 19, by decide, ⟨(4 : ℤ), by decide⟩⟩
private theorem exists_388 :
    ∃ x y z w : ℕ, 388 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ ∃ m : ℤ, (72 * x ^ 3 + (y - z) ^ 3 : ℤ) = (2 * m) ^ 2 :=
  ⟨0, 12, 12, 10, by decide, ⟨(0 : ℤ), by decide⟩⟩
private theorem exists_389 :
    ∃ x y z w : ℕ, 389 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ ∃ m : ℤ, (72 * x ^ 3 + (y - z) ^ 3 : ℤ) = (2 * m) ^ 2 :=
  ⟨1, 10, 12, 12, by decide, ⟨(4 : ℤ), by decide⟩⟩
private theorem exists_390 :
    ∃ x y z w : ℕ, 390 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ ∃ m : ℤ, (72 * x ^ 3 + (y - z) ^ 3 : ℤ) = (2 * m) ^ 2 :=
  ⟨0, 17, 1, 10, by decide, ⟨(32 : ℤ), by decide⟩⟩
private theorem exists_391 :
    ∃ x y z w : ℕ, 391 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ ∃ m : ℤ, (72 * x ^ 3 + (y - z) ^ 3 : ℤ) = (2 * m) ^ 2 :=
  ⟨1, 11, 13, 10, by decide, ⟨(4 : ℤ), by decide⟩⟩
private theorem exists_392 :
    ∃ x y z w : ℕ, 392 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ ∃ m : ℤ, (72 * x ^ 3 + (y - z) ^ 3 : ℤ) = (2 * m) ^ 2 :=
  ⟨0, 10, 6, 16, by decide, ⟨(4 : ℤ), by decide⟩⟩
private theorem exists_393 :
    ∃ x y z w : ℕ, 393 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ ∃ m : ℤ, (72 * x ^ 3 + (y - z) ^ 3 : ℤ) = (2 * m) ^ 2 :=
  ⟨0, 4, 4, 19, by decide, ⟨(0 : ℤ), by decide⟩⟩
private theorem exists_394 :
    ∃ x y z w : ℕ, 394 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ ∃ m : ℤ, (72 * x ^ 3 + (y - z) ^ 3 : ℤ) = (2 * m) ^ 2 :=
  ⟨0, 13, 9, 12, by decide, ⟨(4 : ℤ), by decide⟩⟩
private theorem exists_395 :
    ∃ x y z w : ℕ, 395 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ ∃ m : ℤ, (72 * x ^ 3 + (y - z) ^ 3 : ℤ) = (2 * m) ^ 2 :=
  ⟨0, 9, 5, 17, by decide, ⟨(4 : ℤ), by decide⟩⟩
private theorem exists_396 :
    ∃ x y z w : ℕ, 396 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ ∃ m : ℤ, (72 * x ^ 3 + (y - z) ^ 3 : ℤ) = (2 * m) ^ 2 :=
  ⟨0, 6, 6, 18, by decide, ⟨(0 : ℤ), by decide⟩⟩
private theorem exists_397 :
    ∃ x y z w : ℕ, 397 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ ∃ m : ℤ, (72 * x ^ 3 + (y - z) ^ 3 : ℤ) = (2 * m) ^ 2 :=
  ⟨2, 2, 10, 17, by decide, ⟨(4 : ℤ), by decide⟩⟩
private theorem exists_398 :
    ∃ x y z w : ℕ, 398 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ ∃ m : ℤ, (72 * x ^ 3 + (y - z) ^ 3 : ℤ) = (2 * m) ^ 2 :=
  ⟨3, 6, 8, 17, by decide, ⟨(22 : ℤ), by decide⟩⟩
private theorem exists_399 :
    ∃ x y z w : ℕ, 399 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ ∃ m : ℤ, (72 * x ^ 3 + (y - z) ^ 3 : ℤ) = (2 * m) ^ 2 :=
  ⟨1, 5, 7, 18, by decide, ⟨(4 : ℤ), by decide⟩⟩
private theorem exists_400 :
    ∃ x y z w : ℕ, 400 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ ∃ m : ℤ, (72 * x ^ 3 + (y - z) ^ 3 : ℤ) = (2 * m) ^ 2 :=
  ⟨0, 0, 0, 20, by decide, ⟨(0 : ℤ), by decide⟩⟩

private theorem exists_block_301_320 (n : ℕ) (hlo : 301 ≤ n) (hhi : n ≤ 320) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ ∃ m : ℤ, (72 * x ^ 3 + (y - z) ^ 3 : ℤ) = (2 * m) ^ 2 := by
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
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ ∃ m : ℤ, (72 * x ^ 3 + (y - z) ^ 3 : ℤ) = (2 * m) ^ 2 := by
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
private theorem exists_block_341_360 (n : ℕ) (hlo : 341 ≤ n) (hhi : n ≤ 360) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ ∃ m : ℤ, (72 * x ^ 3 + (y - z) ^ 3 : ℤ) = (2 * m) ^ 2 := by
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
private theorem exists_block_361_380 (n : ℕ) (hlo : 361 ≤ n) (hhi : n ≤ 380) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ ∃ m : ℤ, (72 * x ^ 3 + (y - z) ^ 3 : ℤ) = (2 * m) ^ 2 := by
  interval_cases n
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
private theorem exists_block_381_400 (n : ℕ) (hlo : 381 ≤ n) (hhi : n ≤ 400) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ ∃ m : ℤ, (72 * x ^ 3 + (y - z) ^ 3 : ℤ) = (2 * m) ^ 2 := by
  interval_cases n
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

private theorem exists_of_range (n : ℕ) (hn : 300 < n) (hN : n ≤ 400) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ ∃ m : ℤ, (72 * x ^ 3 + (y - z) ^ 3 : ℤ) = (2 * m) ^ 2 := by
  have hlo : 301 ≤ n := Nat.succ_le_of_lt hn
  have hhi : n ≤ 400 := hN
  rcases Nat.lt_or_ge n 321 with hcut321 | hcut321
  · exact exists_block_301_320 n hlo (Nat.lt_succ_iff.mp hcut321)
  rcases Nat.lt_or_ge n 341 with hcut341 | hcut341
  · exact exists_block_321_340 n hcut321 (Nat.lt_succ_iff.mp hcut341)
  rcases Nat.lt_or_ge n 361 with hcut361 | hcut361
  · exact exists_block_341_360 n hcut341 (Nat.lt_succ_iff.mp hcut361)
  rcases Nat.lt_or_ge n 381 with hcut381 | hcut381
  · exact exists_block_361_380 n hcut361 (Nat.lt_succ_iff.mp hcut381)
  exact exists_block_381_400 n hcut381 hhi

def H1 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 400 →
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ ∃ m : ℤ, (72 * x ^ 3 + (y - z) ^ 3 : ℤ) = (2 * m) ^ 2

def H2 : Prop :=
  ∀ n : ℕ, 400 < n →
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ ∃ m : ℤ, (72 * x ^ 3 + (y - z) ^ 3 : ℤ) = (2 * m) ^ 2

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a282863_R1.H2 := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 400 n with h | h
  · exact h2 n h
  · exact h1 n hn h

end OMA.R_oeis_a282863_R1_H2_R1
