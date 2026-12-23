import OMAReductions.R_oeis_a338139_R1
import Mathlib

/-
  Every n with 300 < n ≤ 450 is a sum of four squares with z ≤ w and with
  x^2+26y^2-11xy a power of two. The leftover is the same claim for every n > 450.
-/

namespace OMA.R_oeis_a338139_R1_H2_R1

private theorem exists_301 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 301 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨2, 1, 10, 14, 3, by decide, by decide, by decide⟩
private theorem exists_302 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 302 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨2, 0, 3, 17, 2, by decide, by decide, by decide⟩
private theorem exists_303 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 303 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨2, 1, 3, 17, 3, by decide, by decide, by decide⟩
private theorem exists_304 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 304 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨2, 2, 10, 14, 6, by decide, by decide, by decide⟩
private theorem exists_305 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 305 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨4, 0, 0, 17, 4, by decide, by decide, by decide⟩
private theorem exists_306 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 306 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨1, 0, 4, 17, 0, by decide, by decide, by decide⟩
private theorem exists_307 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 307 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨1, 0, 9, 15, 0, by decide, by decide, by decide⟩
private theorem exists_308 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 308 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨1, 1, 9, 15, 4, by decide, by decide, by decide⟩
private theorem exists_309 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 309 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨2, 0, 4, 17, 2, by decide, by decide, by decide⟩
private theorem exists_310 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 310 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨2, 0, 9, 15, 2, by decide, by decide, by decide⟩
private theorem exists_311 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 311 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨2, 1, 9, 15, 3, by decide, by decide, by decide⟩
private theorem exists_312 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 312 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨4, 0, 10, 14, 4, by decide, by decide, by decide⟩
private theorem exists_313 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 313 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨2, 2, 4, 17, 6, by decide, by decide, by decide⟩
private theorem exists_314 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 314 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨1, 0, 12, 13, 0, by decide, by decide, by decide⟩
private theorem exists_315 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 315 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨1, 0, 5, 17, 0, by decide, by decide, by decide⟩
private theorem exists_316 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 316 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨1, 1, 5, 17, 4, by decide, by decide, by decide⟩
private theorem exists_317 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 317 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨2, 0, 12, 13, 2, by decide, by decide, by decide⟩
private theorem exists_318 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 318 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨1, 0, 11, 14, 0, by decide, by decide, by decide⟩
private theorem exists_319 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 319 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨1, 1, 11, 14, 4, by decide, by decide, by decide⟩
private theorem exists_320 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 320 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨4, 4, 12, 12, 8, by decide, by decide, by decide⟩
private theorem exists_321 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 321 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨1, 0, 8, 16, 0, by decide, by decide, by decide⟩
private theorem exists_322 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 322 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨1, 1, 8, 16, 4, by decide, by decide, by decide⟩
private theorem exists_323 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 323 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨3, 1, 12, 13, 1, by decide, by decide, by decide⟩
private theorem exists_324 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 324 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨2, 0, 8, 16, 2, by decide, by decide, by decide⟩
private theorem exists_325 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 325 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨1, 0, 0, 18, 0, by decide, by decide, by decide⟩
private theorem exists_326 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 326 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨1, 0, 1, 18, 0, by decide, by decide, by decide⟩
private theorem exists_327 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 327 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨1, 1, 1, 18, 4, by decide, by decide, by decide⟩
private theorem exists_328 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 328 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨2, 0, 0, 18, 2, by decide, by decide, by decide⟩
private theorem exists_329 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 329 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨1, 0, 2, 18, 0, by decide, by decide, by decide⟩
private theorem exists_330 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 330 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨1, 1, 2, 18, 4, by decide, by decide, by decide⟩
private theorem exists_331 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 331 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨17, 1, 4, 5, 7, by decide, by decide, by decide⟩
private theorem exists_332 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 332 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨2, 0, 2, 18, 2, by decide, by decide, by decide⟩
private theorem exists_333 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 333 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨2, 1, 2, 18, 3, by decide, by decide, by decide⟩
private theorem exists_334 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 334 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨1, 0, 3, 18, 0, by decide, by decide, by decide⟩
private theorem exists_335 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 335 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨1, 1, 3, 18, 4, by decide, by decide, by decide⟩
private theorem exists_336 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 336 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨2, 2, 2, 18, 6, by decide, by decide, by decide⟩
private theorem exists_337 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 337 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨2, 0, 3, 18, 2, by decide, by decide, by decide⟩
private theorem exists_338 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 338 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨1, 0, 9, 16, 0, by decide, by decide, by decide⟩
private theorem exists_339 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 339 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨1, 0, 7, 17, 0, by decide, by decide, by decide⟩
private theorem exists_340 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 340 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨1, 1, 7, 17, 4, by decide, by decide, by decide⟩
private theorem exists_341 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 341 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨1, 0, 4, 18, 0, by decide, by decide, by decide⟩
private theorem exists_342 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 342 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨1, 1, 4, 18, 4, by decide, by decide, by decide⟩
private theorem exists_343 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 343 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨2, 1, 7, 17, 3, by decide, by decide, by decide⟩
private theorem exists_344 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 344 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨2, 0, 4, 18, 2, by decide, by decide, by decide⟩
private theorem exists_345 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 345 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨2, 1, 4, 18, 3, by decide, by decide, by decide⟩
private theorem exists_346 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 346 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨2, 2, 7, 17, 6, by decide, by decide, by decide⟩
private theorem exists_347 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 347 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨1, 0, 11, 15, 0, by decide, by decide, by decide⟩
private theorem exists_348 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 348 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨1, 1, 11, 15, 4, by decide, by decide, by decide⟩
private theorem exists_349 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 349 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨4, 0, 3, 18, 4, by decide, by decide, by decide⟩
private theorem exists_350 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 350 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨1, 0, 5, 18, 0, by decide, by decide, by decide⟩
private theorem exists_351 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 351 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨1, 1, 5, 18, 4, by decide, by decide, by decide⟩
private theorem exists_352 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 352 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨4, 4, 8, 16, 8, by decide, by decide, by decide⟩
private theorem exists_353 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 353 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨2, 0, 5, 18, 2, by decide, by decide, by decide⟩
private theorem exists_354 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 354 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨1, 0, 8, 17, 0, by decide, by decide, by decide⟩
private theorem exists_355 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 355 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨1, 1, 8, 17, 4, by decide, by decide, by decide⟩
private theorem exists_356 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 356 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨3, 1, 11, 15, 1, by decide, by decide, by decide⟩
private theorem exists_357 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 357 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨1, 0, 10, 16, 0, by decide, by decide, by decide⟩
private theorem exists_358 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 358 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨1, 1, 10, 16, 4, by decide, by decide, by decide⟩
private theorem exists_359 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 359 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨3, 1, 5, 18, 1, by decide, by decide, by decide⟩
private theorem exists_360 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 360 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨2, 0, 10, 16, 2, by decide, by decide, by decide⟩
private theorem exists_361 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 361 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨1, 0, 6, 18, 0, by decide, by decide, by decide⟩
private theorem exists_362 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 362 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨1, 0, 0, 19, 0, by decide, by decide, by decide⟩
private theorem exists_363 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 363 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨1, 0, 1, 19, 0, by decide, by decide, by decide⟩
private theorem exists_364 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 364 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨1, 1, 1, 19, 4, by decide, by decide, by decide⟩
private theorem exists_365 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 365 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨2, 0, 0, 19, 2, by decide, by decide, by decide⟩
private theorem exists_366 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 366 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨1, 0, 2, 19, 0, by decide, by decide, by decide⟩
private theorem exists_367 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 367 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨1, 1, 2, 19, 4, by decide, by decide, by decide⟩
private theorem exists_368 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 368 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨2, 2, 6, 18, 6, by decide, by decide, by decide⟩
private theorem exists_369 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 369 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨2, 0, 2, 19, 2, by decide, by decide, by decide⟩
private theorem exists_370 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 370 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨1, 0, 12, 15, 0, by decide, by decide, by decide⟩
private theorem exists_371 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 371 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨1, 0, 3, 19, 0, by decide, by decide, by decide⟩
private theorem exists_372 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 372 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨1, 1, 3, 19, 4, by decide, by decide, by decide⟩
private theorem exists_373 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 373 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨2, 0, 12, 15, 2, by decide, by decide, by decide⟩
private theorem exists_374 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 374 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨1, 0, 7, 18, 0, by decide, by decide, by decide⟩
private theorem exists_375 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 375 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨1, 1, 7, 18, 4, by decide, by decide, by decide⟩
private theorem exists_376 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 376 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨4, 0, 6, 18, 4, by decide, by decide, by decide⟩
private theorem exists_377 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 377 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨2, 0, 7, 18, 2, by decide, by decide, by decide⟩
private theorem exists_378 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 378 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨1, 0, 4, 19, 0, by decide, by decide, by decide⟩
private theorem exists_379 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 379 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨1, 1, 4, 19, 4, by decide, by decide, by decide⟩
private theorem exists_380 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 380 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨3, 1, 3, 19, 1, by decide, by decide, by decide⟩
private theorem exists_381 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 381 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨2, 0, 4, 19, 2, by decide, by decide, by decide⟩
private theorem exists_382 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 382 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨2, 1, 4, 19, 3, by decide, by decide, by decide⟩
private theorem exists_383 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 383 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨3, 1, 7, 18, 1, by decide, by decide, by decide⟩
private theorem exists_384 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 384 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨8, 0, 8, 16, 6, by decide, by decide, by decide⟩
private theorem exists_385 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 385 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨2, 2, 4, 19, 6, by decide, by decide, by decide⟩
private theorem exists_386 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 386 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨4, 0, 3, 19, 4, by decide, by decide, by decide⟩
private theorem exists_387 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 387 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨1, 0, 5, 19, 0, by decide, by decide, by decide⟩
private theorem exists_388 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 388 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨1, 1, 5, 19, 4, by decide, by decide, by decide⟩
private theorem exists_389 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 389 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨1, 0, 8, 18, 0, by decide, by decide, by decide⟩
private theorem exists_390 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 390 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨1, 0, 10, 17, 0, by decide, by decide, by decide⟩
private theorem exists_391 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 391 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨1, 1, 10, 17, 4, by decide, by decide, by decide⟩
private theorem exists_392 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 392 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨2, 0, 8, 18, 2, by decide, by decide, by decide⟩
private theorem exists_393 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 393 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨1, 0, 14, 14, 0, by decide, by decide, by decide⟩
private theorem exists_394 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 394 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨1, 1, 14, 14, 4, by decide, by decide, by decide⟩
private theorem exists_395 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 395 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨1, 0, 13, 15, 0, by decide, by decide, by decide⟩
private theorem exists_396 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 396 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨1, 1, 13, 15, 4, by decide, by decide, by decide⟩
private theorem exists_397 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 397 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨2, 1, 14, 14, 3, by decide, by decide, by decide⟩
private theorem exists_398 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 398 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨1, 0, 6, 19, 0, by decide, by decide, by decide⟩
private theorem exists_399 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 399 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨1, 1, 6, 19, 4, by decide, by decide, by decide⟩
private theorem exists_400 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 400 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨2, 2, 14, 14, 6, by decide, by decide, by decide⟩
private theorem exists_401 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 401 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨1, 0, 0, 20, 0, by decide, by decide, by decide⟩
private theorem exists_402 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 402 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨1, 0, 1, 20, 0, by decide, by decide, by decide⟩
private theorem exists_403 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 403 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨1, 1, 1, 20, 4, by decide, by decide, by decide⟩
private theorem exists_404 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 404 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨2, 0, 0, 20, 2, by decide, by decide, by decide⟩
private theorem exists_405 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 405 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨1, 0, 2, 20, 0, by decide, by decide, by decide⟩
private theorem exists_406 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 406 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨1, 0, 9, 18, 0, by decide, by decide, by decide⟩
private theorem exists_407 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 407 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨1, 1, 9, 18, 4, by decide, by decide, by decide⟩
private theorem exists_408 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 408 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨2, 0, 2, 20, 2, by decide, by decide, by decide⟩
private theorem exists_409 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 409 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨2, 0, 9, 18, 2, by decide, by decide, by decide⟩
private theorem exists_410 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 410 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨1, 0, 3, 20, 0, by decide, by decide, by decide⟩
private theorem exists_411 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 411 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨1, 0, 7, 19, 0, by decide, by decide, by decide⟩
private theorem exists_412 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 412 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨1, 1, 7, 19, 4, by decide, by decide, by decide⟩
private theorem exists_413 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 413 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨2, 0, 3, 20, 2, by decide, by decide, by decide⟩
private theorem exists_414 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 414 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨2, 0, 7, 19, 2, by decide, by decide, by decide⟩
private theorem exists_415 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 415 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨2, 1, 7, 19, 3, by decide, by decide, by decide⟩
private theorem exists_416 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 416 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨4, 0, 0, 20, 4, by decide, by decide, by decide⟩
private theorem exists_417 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 417 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨1, 0, 4, 20, 0, by decide, by decide, by decide⟩
private theorem exists_418 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 418 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨1, 1, 4, 20, 4, by decide, by decide, by decide⟩
private theorem exists_419 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 419 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨3, 1, 3, 20, 1, by decide, by decide, by decide⟩
private theorem exists_420 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 420 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨2, 0, 4, 20, 2, by decide, by decide, by decide⟩
private theorem exists_421 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 421 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨2, 1, 4, 20, 3, by decide, by decide, by decide⟩
private theorem exists_422 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 422 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨1, 0, 14, 15, 0, by decide, by decide, by decide⟩
private theorem exists_423 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 423 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨1, 1, 14, 15, 4, by decide, by decide, by decide⟩
private theorem exists_424 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 424 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨2, 2, 4, 20, 6, by decide, by decide, by decide⟩
private theorem exists_425 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 425 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨1, 0, 10, 18, 0, by decide, by decide, by decide⟩
private theorem exists_426 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 426 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨1, 0, 5, 20, 0, by decide, by decide, by decide⟩
private theorem exists_427 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 427 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨1, 1, 5, 20, 4, by decide, by decide, by decide⟩
private theorem exists_428 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 428 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨2, 0, 10, 18, 2, by decide, by decide, by decide⟩
private theorem exists_429 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 429 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨2, 0, 5, 20, 2, by decide, by decide, by decide⟩
private theorem exists_430 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 430 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨2, 1, 5, 20, 3, by decide, by decide, by decide⟩
private theorem exists_431 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 431 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨3, 1, 14, 15, 1, by decide, by decide, by decide⟩
private theorem exists_432 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 432 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨2, 2, 10, 18, 6, by decide, by decide, by decide⟩
private theorem exists_433 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 433 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨2, 2, 5, 20, 6, by decide, by decide, by decide⟩
private theorem exists_434 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 434 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨1, 0, 12, 17, 0, by decide, by decide, by decide⟩
private theorem exists_435 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 435 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨1, 1, 12, 17, 4, by decide, by decide, by decide⟩
private theorem exists_436 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 436 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨4, 2, 4, 20, 5, by decide, by decide, by decide⟩
private theorem exists_437 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 437 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨1, 0, 6, 20, 0, by decide, by decide, by decide⟩
private theorem exists_438 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 438 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨1, 1, 6, 20, 4, by decide, by decide, by decide⟩
private theorem exists_439 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 439 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨10, 1, 7, 17, 4, by decide, by decide, by decide⟩
private theorem exists_440 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 440 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨2, 0, 6, 20, 2, by decide, by decide, by decide⟩
private theorem exists_441 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 441 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨2, 1, 6, 20, 3, by decide, by decide, by decide⟩
private theorem exists_442 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 442 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨1, 0, 0, 21, 0, by decide, by decide, by decide⟩
private theorem exists_443 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 443 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨1, 0, 1, 21, 0, by decide, by decide, by decide⟩
private theorem exists_444 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 444 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨1, 1, 1, 21, 4, by decide, by decide, by decide⟩
private theorem exists_445 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 445 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨2, 0, 0, 21, 2, by decide, by decide, by decide⟩
private theorem exists_446 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 446 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨1, 0, 2, 21, 0, by decide, by decide, by decide⟩
private theorem exists_447 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 447 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨1, 1, 2, 21, 4, by decide, by decide, by decide⟩
private theorem exists_448 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 448 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨4, 4, 4, 20, 8, by decide, by decide, by decide⟩
private theorem exists_449 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 449 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨2, 0, 2, 21, 2, by decide, by decide, by decide⟩
private theorem exists_450 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 450 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨1, 0, 7, 20, 0, by decide, by decide, by decide⟩

private theorem exists_block_301_320 (n : ℕ) (hlo : 301 ≤ n) (hhi : n ≤ 320) (hpos : 0 < n) :
    ∃ x y z w k : ℕ, z ≤ w ∧ n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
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
    ∃ x y z w k : ℕ, z ≤ w ∧ n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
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
private theorem exists_block_341_360 (n : ℕ) (hlo : 341 ≤ n) (hhi : n ≤ 360) (hpos : 0 < n) :
    ∃ x y z w k : ℕ, z ≤ w ∧ n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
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
private theorem exists_block_361_380 (n : ℕ) (hlo : 361 ≤ n) (hhi : n ≤ 380) (hpos : 0 < n) :
    ∃ x y z w k : ℕ, z ≤ w ∧ n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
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
private theorem exists_block_381_400 (n : ℕ) (hlo : 381 ≤ n) (hhi : n ≤ 400) (hpos : 0 < n) :
    ∃ x y z w k : ℕ, z ≤ w ∧ n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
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
private theorem exists_block_401_420 (n : ℕ) (hlo : 401 ≤ n) (hhi : n ≤ 420) (hpos : 0 < n) :
    ∃ x y z w k : ℕ, z ≤ w ∧ n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  interval_cases n
  · exact exists_401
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
private theorem exists_block_421_440 (n : ℕ) (hlo : 421 ≤ n) (hhi : n ≤ 440) (hpos : 0 < n) :
    ∃ x y z w k : ℕ, z ≤ w ∧ n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  interval_cases n
  · exact exists_421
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
private theorem exists_block_441_450 (n : ℕ) (hlo : 441 ≤ n) (hhi : n ≤ 450) (hpos : 0 < n) :
    ∃ x y z w k : ℕ, z ≤ w ∧ n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  interval_cases n
  · exact exists_441
  · exact exists_442
  · exact exists_443
  · exact exists_444
  · exact exists_445
  · exact exists_446
  · exact exists_447
  · exact exists_448
  · exact exists_449
  · exact exists_450

private theorem exists_of_range (n : ℕ) (hn : 300 < n) (hN : n ≤ 450) (hpos : 0 < n) :
    ∃ x y z w k : ℕ, z ≤ w ∧ n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  have hlo : 301 ≤ n := Nat.succ_le_of_lt hn
  have hhi : n ≤ 450 := hN
  rcases Nat.lt_or_ge n 321 with hcut321 | hcut321
  · exact exists_block_301_320 n hlo (Nat.lt_succ_iff.mp hcut321) hpos
  rcases Nat.lt_or_ge n 341 with hcut341 | hcut341
  · exact exists_block_321_340 n hcut321 (Nat.lt_succ_iff.mp hcut341) hpos
  rcases Nat.lt_or_ge n 361 with hcut361 | hcut361
  · exact exists_block_341_360 n hcut341 (Nat.lt_succ_iff.mp hcut361) hpos
  rcases Nat.lt_or_ge n 381 with hcut381 | hcut381
  · exact exists_block_361_380 n hcut361 (Nat.lt_succ_iff.mp hcut381) hpos
  rcases Nat.lt_or_ge n 401 with hcut401 | hcut401
  · exact exists_block_381_400 n hcut381 (Nat.lt_succ_iff.mp hcut401) hpos
  rcases Nat.lt_or_ge n 421 with hcut421 | hcut421
  · exact exists_block_401_420 n hcut401 (Nat.lt_succ_iff.mp hcut421) hpos
  rcases Nat.lt_or_ge n 441 with hcut441 | hcut441
  · exact exists_block_421_440 n hcut421 (Nat.lt_succ_iff.mp hcut441) hpos
  exact exists_block_441_450 n hcut441 hhi hpos

def H1 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 450 → 0 < n →
    ∃ x y z w k : ℕ, z ≤ w ∧ n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k

def H2 : Prop :=
  ∀ n : ℕ, 450 < n → 0 < n →
    ∃ x y z w k : ℕ, z ≤ w ∧ n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k

theorem H1_holds : H1 := by
  intro n hn hN hpos
  exact exists_of_range n hn hN hpos

theorem main : H1 → H2 → OMA.R_oeis_a338139_R1.H2 := by
  intro h1 h2 n hn hpos
  rcases Nat.lt_or_ge 450 n with h | h
  · exact h2 n h hpos
  · exact h1 n hn h hpos

end OMA.R_oeis_a338139_R1_H2_R1

