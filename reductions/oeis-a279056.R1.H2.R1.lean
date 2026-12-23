import OMAReductions.R_oeis_a279056_R1
import Mathlib

/-
  Every n with 300 < n ≤ 450 is a sum of four squares with a square side
  condition on x,y,z. The leftover is the same claim for every n > 450.
-/

namespace OMA.R_oeis_a279056_R1_H2_R1

private theorem exists_301 :
    ∃ w x y z : ℕ, 0 < w ∧ 301 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨3, 16, 0, 6, by decide, by decide, ⟨(64 : ℤ), by decide⟩⟩
private theorem exists_302 :
    ∃ w x y z : ℕ, 0 < w ∧ 302 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨5, 9, 0, 14, by decide, by decide, ⟨(27 : ℤ), by decide⟩⟩
private theorem exists_303 :
    ∃ w x y z : ℕ, 0 < w ∧ 303 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨1, 9, 10, 11, by decide, by decide, ⟨(17 : ℤ), by decide⟩⟩
private theorem exists_304 :
    ∃ w x y z : ℕ, 0 < w ∧ 304 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨4, 0, 12, 12, by decide, by decide, ⟨(0 : ℤ), by decide⟩⟩
private theorem exists_305 :
    ∃ w x y z : ℕ, 0 < w ∧ 305 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨1, 4, 12, 12, by decide, by decide, ⟨(8 : ℤ), by decide⟩⟩
private theorem exists_306 :
    ∃ w x y z : ℕ, 0 < w ∧ 306 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨1, 4, 0, 17, by decide, by decide, ⟨(8 : ℤ), by decide⟩⟩
private theorem exists_307 :
    ∃ w x y z : ℕ, 0 < w ∧ 307 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨1, 9, 0, 15, by decide, by decide, ⟨(27 : ℤ), by decide⟩⟩
private theorem exists_308 :
    ∃ w x y z : ℕ, 0 < w ∧ 308 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨2, 4, 12, 12, by decide, by decide, ⟨(8 : ℤ), by decide⟩⟩
private theorem exists_309 :
    ∃ w x y z : ℕ, 0 < w ∧ 309 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨2, 4, 0, 17, by decide, by decide, ⟨(8 : ℤ), by decide⟩⟩
private theorem exists_310 :
    ∃ w x y z : ℕ, 0 < w ∧ 310 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨2, 9, 0, 15, by decide, by decide, ⟨(27 : ℤ), by decide⟩⟩
private theorem exists_311 :
    ∃ w x y z : ℕ, 0 < w ∧ 311 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨3, 9, 10, 11, by decide, by decide, ⟨(17 : ℤ), by decide⟩⟩
private theorem exists_312 :
    ∃ w x y z : ℕ, 0 < w ∧ 312 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨10, 4, 0, 14, by decide, by decide, ⟨(8 : ℤ), by decide⟩⟩
private theorem exists_313 :
    ∃ w x y z : ℕ, 0 < w ∧ 313 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨1, 4, 14, 10, by decide, by decide, ⟨(48 : ℤ), by decide⟩⟩
private theorem exists_314 :
    ∃ w x y z : ℕ, 0 < w ∧ 314 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨3, 4, 0, 17, by decide, by decide, ⟨(8 : ℤ), by decide⟩⟩
private theorem exists_315 :
    ∃ w x y z : ℕ, 0 < w ∧ 315 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨1, 1, 13, 12, by decide, by decide, ⟨(25 : ℤ), by decide⟩⟩
private theorem exists_316 :
    ∃ w x y z : ℕ, 0 < w ∧ 316 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨2, 4, 14, 10, by decide, by decide, ⟨(48 : ℤ), by decide⟩⟩
private theorem exists_317 :
    ∃ w x y z : ℕ, 0 < w ∧ 317 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨5, 16, 0, 6, by decide, by decide, ⟨(64 : ℤ), by decide⟩⟩
private theorem exists_318 :
    ∃ w x y z : ℕ, 0 < w ∧ 318 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨2, 1, 13, 12, by decide, by decide, ⟨(25 : ℤ), by decide⟩⟩
private theorem exists_319 :
    ∃ w x y z : ℕ, 0 < w ∧ 319 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨1, 1, 14, 11, by decide, by decide, ⟨(43 : ℤ), by decide⟩⟩
private theorem exists_320 :
    ∃ w x y z : ℕ, 0 < w ∧ 320 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨4, 4, 12, 12, by decide, by decide, ⟨(8 : ℤ), by decide⟩⟩
private theorem exists_321 :
    ∃ w x y z : ℕ, 0 < w ∧ 321 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨1, 0, 16, 8, by decide, by decide, ⟨(64 : ℤ), by decide⟩⟩
private theorem exists_322 :
    ∃ w x y z : ℕ, 0 < w ∧ 322 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨1, 4, 16, 7, by decide, by decide, ⟨(64 : ℤ), by decide⟩⟩
private theorem exists_323 :
    ∃ w x y z : ℕ, 0 < w ∧ 323 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨3, 1, 13, 12, by decide, by decide, ⟨(25 : ℤ), by decide⟩⟩
private theorem exists_324 :
    ∃ w x y z : ℕ, 0 < w ∧ 324 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨1, 9, 11, 11, by decide, by decide, ⟨(27 : ℤ), by decide⟩⟩
private theorem exists_325 :
    ∃ w x y z : ℕ, 0 < w ∧ 325 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨1, 0, 0, 18, by decide, by decide, ⟨(0 : ℤ), by decide⟩⟩
private theorem exists_326 :
    ∃ w x y z : ℕ, 0 < w ∧ 326 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨1, 1, 0, 18, by decide, by decide, ⟨(1 : ℤ), by decide⟩⟩
private theorem exists_327 :
    ∃ w x y z : ℕ, 0 < w ∧ 327 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨1, 1, 17, 6, by decide, by decide, ⟨(67 : ℤ), by decide⟩⟩
private theorem exists_328 :
    ∃ w x y z : ℕ, 0 < w ∧ 328 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨2, 0, 0, 18, by decide, by decide, ⟨(0 : ℤ), by decide⟩⟩
private theorem exists_329 :
    ∃ w x y z : ℕ, 0 < w ∧ 329 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨1, 0, 18, 2, by decide, by decide, ⟨(48 : ℤ), by decide⟩⟩
private theorem exists_330 :
    ∃ w x y z : ℕ, 0 < w ∧ 330 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨1, 12, 13, 4, by decide, by decide, ⟨(60 : ℤ), by decide⟩⟩
private theorem exists_331 :
    ∃ w x y z : ℕ, 0 < w ∧ 331 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨5, 9, 0, 15, by decide, by decide, ⟨(27 : ℤ), by decide⟩⟩
private theorem exists_332 :
    ∃ w x y z : ℕ, 0 < w ∧ 332 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨1, 9, 13, 9, by decide, by decide, ⟨(51 : ℤ), by decide⟩⟩
private theorem exists_333 :
    ∃ w x y z : ℕ, 0 < w ∧ 333 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨2, 12, 13, 4, by decide, by decide, ⟨(60 : ℤ), by decide⟩⟩
private theorem exists_334 :
    ∃ w x y z : ℕ, 0 < w ∧ 334 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨3, 1, 0, 18, by decide, by decide, ⟨(1 : ℤ), by decide⟩⟩
private theorem exists_335 :
    ∃ w x y z : ℕ, 0 < w ∧ 335 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨2, 9, 13, 9, by decide, by decide, ⟨(51 : ℤ), by decide⟩⟩
private theorem exists_336 :
    ∃ w x y z : ℕ, 0 < w ∧ 336 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨4, 0, 16, 8, by decide, by decide, ⟨(64 : ℤ), by decide⟩⟩
private theorem exists_337 :
    ∃ w x y z : ℕ, 0 < w ∧ 337 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨3, 0, 18, 2, by decide, by decide, ⟨(48 : ℤ), by decide⟩⟩
private theorem exists_338 :
    ∃ w x y z : ℕ, 0 < w ∧ 338 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨1, 9, 0, 16, by decide, by decide, ⟨(27 : ℤ), by decide⟩⟩
private theorem exists_339 :
    ∃ w x y z : ℕ, 0 < w ∧ 339 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨1, 0, 13, 13, by decide, by decide, ⟨(0 : ℤ), by decide⟩⟩
private theorem exists_340 :
    ∃ w x y z : ℕ, 0 < w ∧ 340 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨1, 1, 13, 13, by decide, by decide, ⟨(1 : ℤ), by decide⟩⟩
private theorem exists_341 :
    ∃ w x y z : ℕ, 0 < w ∧ 341 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨1, 4, 0, 18, by decide, by decide, ⟨(8 : ℤ), by decide⟩⟩
private theorem exists_342 :
    ∃ w x y z : ℕ, 0 < w ∧ 342 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨2, 0, 13, 13, by decide, by decide, ⟨(0 : ℤ), by decide⟩⟩
private theorem exists_343 :
    ∃ w x y z : ℕ, 0 < w ∧ 343 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨1, 9, 15, 6, by decide, by decide, ⟨(63 : ℤ), by decide⟩⟩
private theorem exists_344 :
    ∃ w x y z : ℕ, 0 < w ∧ 344 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨2, 4, 0, 18, by decide, by decide, ⟨(8 : ℤ), by decide⟩⟩
private theorem exists_345 :
    ∃ w x y z : ℕ, 0 < w ∧ 345 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨4, 12, 13, 4, by decide, by decide, ⟨(60 : ℤ), by decide⟩⟩
private theorem exists_346 :
    ∃ w x y z : ℕ, 0 < w ∧ 346 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨2, 9, 15, 6, by decide, by decide, ⟨(63 : ℤ), by decide⟩⟩
private theorem exists_347 :
    ∃ w x y z : ℕ, 0 < w ∧ 347 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨3, 0, 13, 13, by decide, by decide, ⟨(0 : ℤ), by decide⟩⟩
private theorem exists_348 :
    ∃ w x y z : ℕ, 0 < w ∧ 348 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨3, 1, 13, 13, by decide, by decide, ⟨(1 : ℤ), by decide⟩⟩
private theorem exists_349 :
    ∃ w x y z : ℕ, 0 < w ∧ 349 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨3, 4, 0, 18, by decide, by decide, ⟨(8 : ℤ), by decide⟩⟩
private theorem exists_350 :
    ∃ w x y z : ℕ, 0 < w ∧ 350 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨5, 1, 0, 18, by decide, by decide, ⟨(1 : ℤ), by decide⟩⟩
private theorem exists_351 :
    ∃ w x y z : ℕ, 0 < w ∧ 351 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨3, 9, 15, 6, by decide, by decide, ⟨(63 : ℤ), by decide⟩⟩
private theorem exists_352 :
    ∃ w x y z : ℕ, 0 < w ∧ 352 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨8, 0, 12, 12, by decide, by decide, ⟨(0 : ℤ), by decide⟩⟩
private theorem exists_353 :
    ∃ w x y z : ℕ, 0 < w ∧ 353 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨4, 9, 0, 16, by decide, by decide, ⟨(27 : ℤ), by decide⟩⟩
private theorem exists_354 :
    ∃ w x y z : ℕ, 0 < w ∧ 354 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨1, 4, 16, 9, by decide, by decide, ⟨(64 : ℤ), by decide⟩⟩
private theorem exists_355 :
    ∃ w x y z : ℕ, 0 < w ∧ 355 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨1, 4, 13, 13, by decide, by decide, ⟨(8 : ℤ), by decide⟩⟩
private theorem exists_356 :
    ∃ w x y z : ℕ, 0 < w ∧ 356 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨4, 4, 0, 18, by decide, by decide, ⟨(8 : ℤ), by decide⟩⟩
private theorem exists_357 :
    ∃ w x y z : ℕ, 0 < w ∧ 357 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨1, 4, 18, 4, by decide, by decide, ⟨(64 : ℤ), by decide⟩⟩
private theorem exists_358 :
    ∃ w x y z : ℕ, 0 < w ∧ 358 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨2, 4, 13, 13, by decide, by decide, ⟨(8 : ℤ), by decide⟩⟩
private theorem exists_359 :
    ∃ w x y z : ℕ, 0 < w ∧ 359 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨1, 9, 14, 9, by decide, by decide, ⟨(57 : ℤ), by decide⟩⟩
private theorem exists_360 :
    ∃ w x y z : ℕ, 0 < w ∧ 360 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨2, 4, 18, 4, by decide, by decide, ⟨(64 : ℤ), by decide⟩⟩
private theorem exists_361 :
    ∃ w x y z : ℕ, 0 < w ∧ 361 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨1, 0, 18, 6, by decide, by decide, ⟨(72 : ℤ), by decide⟩⟩
private theorem exists_362 :
    ∃ w x y z : ℕ, 0 < w ∧ 362 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨1, 0, 0, 19, by decide, by decide, ⟨(0 : ℤ), by decide⟩⟩
private theorem exists_363 :
    ∃ w x y z : ℕ, 0 < w ∧ 363 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨1, 1, 0, 19, by decide, by decide, ⟨(1 : ℤ), by decide⟩⟩
private theorem exists_364 :
    ∃ w x y z : ℕ, 0 < w ∧ 364 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨1, 1, 19, 1, by decide, by decide, ⟨(37 : ℤ), by decide⟩⟩
private theorem exists_365 :
    ∃ w x y z : ℕ, 0 < w ∧ 365 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨2, 0, 0, 19, by decide, by decide, ⟨(0 : ℤ), by decide⟩⟩
private theorem exists_366 :
    ∃ w x y z : ℕ, 0 < w ∧ 366 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨2, 1, 0, 19, by decide, by decide, ⟨(1 : ℤ), by decide⟩⟩
private theorem exists_367 :
    ∃ w x y z : ℕ, 0 < w ∧ 367 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨1, 1, 14, 13, by decide, by decide, ⟨(27 : ℤ), by decide⟩⟩
private theorem exists_368 :
    ∃ w x y z : ℕ, 0 < w ∧ 368 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨8, 4, 12, 12, by decide, by decide, ⟨(8 : ℤ), by decide⟩⟩
private theorem exists_369 :
    ∃ w x y z : ℕ, 0 < w ∧ 369 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨3, 0, 18, 6, by decide, by decide, ⟨(72 : ℤ), by decide⟩⟩
private theorem exists_370 :
    ∃ w x y z : ℕ, 0 < w ∧ 370 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨1, 9, 12, 12, by decide, by decide, ⟨(27 : ℤ), by decide⟩⟩
private theorem exists_371 :
    ∃ w x y z : ℕ, 0 < w ∧ 371 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨1, 9, 0, 17, by decide, by decide, ⟨(27 : ℤ), by decide⟩⟩
private theorem exists_372 :
    ∃ w x y z : ℕ, 0 < w ∧ 372 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨3, 1, 19, 1, by decide, by decide, ⟨(37 : ℤ), by decide⟩⟩
private theorem exists_373 :
    ∃ w x y z : ℕ, 0 < w ∧ 373 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨1, 16, 4, 10, by decide, by decide, ⟨(56 : ℤ), by decide⟩⟩
private theorem exists_374 :
    ∃ w x y z : ℕ, 0 < w ∧ 374 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨2, 9, 0, 17, by decide, by decide, ⟨(27 : ℤ), by decide⟩⟩
private theorem exists_375 :
    ∃ w x y z : ℕ, 0 < w ∧ 375 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨3, 1, 14, 13, by decide, by decide, ⟨(27 : ℤ), by decide⟩⟩
private theorem exists_376 :
    ∃ w x y z : ℕ, 0 < w ∧ 376 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨2, 16, 4, 10, by decide, by decide, ⟨(56 : ℤ), by decide⟩⟩
private theorem exists_377 :
    ∃ w x y z : ℕ, 0 < w ∧ 377 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨4, 0, 0, 19, by decide, by decide, ⟨(0 : ℤ), by decide⟩⟩
private theorem exists_378 :
    ∃ w x y z : ℕ, 0 < w ∧ 378 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨1, 4, 0, 19, by decide, by decide, ⟨(8 : ℤ), by decide⟩⟩
private theorem exists_379 :
    ∃ w x y z : ℕ, 0 < w ∧ 379 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨3, 9, 0, 17, by decide, by decide, ⟨(27 : ℤ), by decide⟩⟩
private theorem exists_380 :
    ∃ w x y z : ℕ, 0 < w ∧ 380 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨7, 9, 13, 9, by decide, by decide, ⟨(51 : ℤ), by decide⟩⟩
private theorem exists_381 :
    ∃ w x y z : ℕ, 0 < w ∧ 381 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨2, 4, 0, 19, by decide, by decide, ⟨(8 : ℤ), by decide⟩⟩
private theorem exists_382 :
    ∃ w x y z : ℕ, 0 < w ∧ 382 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨4, 1, 14, 13, by decide, by decide, ⟨(27 : ℤ), by decide⟩⟩
private theorem exists_383 :
    ∃ w x y z : ℕ, 0 < w ∧ 383 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨5, 9, 14, 9, by decide, by decide, ⟨(57 : ℤ), by decide⟩⟩
private theorem exists_384 :
    ∃ w x y z : ℕ, 0 < w ∧ 384 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨8, 0, 16, 8, by decide, by decide, ⟨(64 : ℤ), by decide⟩⟩
private theorem exists_385 :
    ∃ w x y z : ℕ, 0 < w ∧ 385 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨1, 16, 8, 8, by decide, by decide, ⟨(64 : ℤ), by decide⟩⟩
private theorem exists_386 :
    ∃ w x y z : ℕ, 0 < w ∧ 386 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨3, 4, 0, 19, by decide, by decide, ⟨(8 : ℤ), by decide⟩⟩
private theorem exists_387 :
    ∃ w x y z : ℕ, 0 < w ∧ 387 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨1, 9, 16, 7, by decide, by decide, ⟨(69 : ℤ), by decide⟩⟩
private theorem exists_388 :
    ∃ w x y z : ℕ, 0 < w ∧ 388 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨1, 9, 15, 9, by decide, by decide, ⟨(63 : ℤ), by decide⟩⟩
private theorem exists_389 :
    ∃ w x y z : ℕ, 0 < w ∧ 389 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨6, 4, 16, 9, by decide, by decide, ⟨(64 : ℤ), by decide⟩⟩
private theorem exists_390 :
    ∃ w x y z : ℕ, 0 < w ∧ 390 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨2, 9, 16, 7, by decide, by decide, ⟨(69 : ℤ), by decide⟩⟩
private theorem exists_391 :
    ∃ w x y z : ℕ, 0 < w ∧ 391 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨1, 1, 17, 10, by decide, by decide, ⟨(69 : ℤ), by decide⟩⟩
private theorem exists_392 :
    ∃ w x y z : ℕ, 0 < w ∧ 392 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨6, 4, 18, 4, by decide, by decide, ⟨(64 : ℤ), by decide⟩⟩
private theorem exists_393 :
    ∃ w x y z : ℕ, 0 < w ∧ 393 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨1, 0, 14, 14, by decide, by decide, ⟨(0 : ℤ), by decide⟩⟩
private theorem exists_394 :
    ∃ w x y z : ℕ, 0 < w ∧ 394 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨1, 1, 14, 14, by decide, by decide, ⟨(1 : ℤ), by decide⟩⟩
private theorem exists_395 :
    ∃ w x y z : ℕ, 0 < w ∧ 395 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨1, 12, 13, 9, by decide, by decide, ⟨(60 : ℤ), by decide⟩⟩
private theorem exists_396 :
    ∃ w x y z : ℕ, 0 < w ∧ 396 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨2, 0, 14, 14, by decide, by decide, ⟨(0 : ℤ), by decide⟩⟩
private theorem exists_397 :
    ∃ w x y z : ℕ, 0 < w ∧ 397 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨2, 1, 14, 14, by decide, by decide, ⟨(1 : ℤ), by decide⟩⟩
private theorem exists_398 :
    ∃ w x y z : ℕ, 0 < w ∧ 398 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨2, 12, 13, 9, by decide, by decide, ⟨(60 : ℤ), by decide⟩⟩
private theorem exists_399 :
    ∃ w x y z : ℕ, 0 < w ∧ 399 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨1, 1, 19, 6, by decide, by decide, ⟨(77 : ℤ), by decide⟩⟩
private theorem exists_400 :
    ∃ w x y z : ℕ, 0 < w ∧ 400 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨4, 16, 8, 8, by decide, by decide, ⟨(64 : ℤ), by decide⟩⟩
private theorem exists_401 :
    ∃ w x y z : ℕ, 0 < w ∧ 401 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨1, 0, 0, 20, by decide, by decide, ⟨(0 : ℤ), by decide⟩⟩
private theorem exists_402 :
    ∃ w x y z : ℕ, 0 < w ∧ 402 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨1, 1, 0, 20, by decide, by decide, ⟨(1 : ℤ), by decide⟩⟩
private theorem exists_403 :
    ∃ w x y z : ℕ, 0 < w ∧ 403 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨1, 1, 20, 1, by decide, by decide, ⟨(39 : ℤ), by decide⟩⟩
private theorem exists_404 :
    ∃ w x y z : ℕ, 0 < w ∧ 404 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨2, 0, 0, 20, by decide, by decide, ⟨(0 : ℤ), by decide⟩⟩
private theorem exists_405 :
    ∃ w x y z : ℕ, 0 < w ∧ 405 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨1, 16, 2, 12, by decide, by decide, ⟨(56 : ℤ), by decide⟩⟩
private theorem exists_406 :
    ∃ w x y z : ℕ, 0 < w ∧ 406 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨1, 9, 0, 18, by decide, by decide, ⟨(27 : ℤ), by decide⟩⟩
private theorem exists_407 :
    ∃ w x y z : ℕ, 0 < w ∧ 407 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨3, 1, 19, 6, by decide, by decide, ⟨(77 : ℤ), by decide⟩⟩
private theorem exists_408 :
    ∃ w x y z : ℕ, 0 < w ∧ 408 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨2, 16, 2, 12, by decide, by decide, ⟨(56 : ℤ), by decide⟩⟩
private theorem exists_409 :
    ∃ w x y z : ℕ, 0 < w ∧ 409 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨1, 4, 14, 14, by decide, by decide, ⟨(8 : ℤ), by decide⟩⟩
private theorem exists_410 :
    ∃ w x y z : ℕ, 0 < w ∧ 410 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨3, 1, 0, 20, by decide, by decide, ⟨(1 : ℤ), by decide⟩⟩
private theorem exists_411 :
    ∃ w x y z : ℕ, 0 < w ∧ 411 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨3, 1, 20, 1, by decide, by decide, ⟨(39 : ℤ), by decide⟩⟩
private theorem exists_412 :
    ∃ w x y z : ℕ, 0 < w ∧ 412 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨1, 1, 17, 11, by decide, by decide, ⟨(67 : ℤ), by decide⟩⟩
private theorem exists_413 :
    ∃ w x y z : ℕ, 0 < w ∧ 413 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨3, 16, 2, 12, by decide, by decide, ⟨(56 : ℤ), by decide⟩⟩
private theorem exists_414 :
    ∃ w x y z : ℕ, 0 < w ∧ 414 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨3, 9, 0, 18, by decide, by decide, ⟨(27 : ℤ), by decide⟩⟩
private theorem exists_415 :
    ∃ w x y z : ℕ, 0 < w ∧ 415 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨1, 9, 18, 3, by decide, by decide, ⟨(63 : ℤ), by decide⟩⟩
private theorem exists_416 :
    ∃ w x y z : ℕ, 0 < w ∧ 416 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨4, 0, 0, 20, by decide, by decide, ⟨(0 : ℤ), by decide⟩⟩
private theorem exists_417 :
    ∃ w x y z : ℕ, 0 < w ∧ 417 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨1, 4, 0, 20, by decide, by decide, ⟨(8 : ℤ), by decide⟩⟩
private theorem exists_418 :
    ∃ w x y z : ℕ, 0 < w ∧ 418 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨1, 14, 10, 11, by decide, by decide, ⟨(48 : ℤ), by decide⟩⟩
private theorem exists_419 :
    ∃ w x y z : ℕ, 0 < w ∧ 419 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨1, 9, 16, 9, by decide, by decide, ⟨(69 : ℤ), by decide⟩⟩
private theorem exists_420 :
    ∃ w x y z : ℕ, 0 < w ∧ 420 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨1, 9, 13, 13, by decide, by decide, ⟨(27 : ℤ), by decide⟩⟩
private theorem exists_421 :
    ∃ w x y z : ℕ, 0 < w ∧ 421 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨2, 14, 10, 11, by decide, by decide, ⟨(48 : ℤ), by decide⟩⟩
private theorem exists_422 :
    ∃ w x y z : ℕ, 0 < w ∧ 422 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨1, 9, 18, 4, by decide, by decide, ⟨(69 : ℤ), by decide⟩⟩
private theorem exists_423 :
    ∃ w x y z : ℕ, 0 < w ∧ 423 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨1, 1, 15, 14, by decide, by decide, ⟨(29 : ℤ), by decide⟩⟩
private theorem exists_424 :
    ∃ w x y z : ℕ, 0 < w ∧ 424 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨4, 4, 14, 14, by decide, by decide, ⟨(8 : ℤ), by decide⟩⟩
private theorem exists_425 :
    ∃ w x y z : ℕ, 0 < w ∧ 425 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨2, 9, 18, 4, by decide, by decide, ⟨(69 : ℤ), by decide⟩⟩
private theorem exists_426 :
    ∃ w x y z : ℕ, 0 < w ∧ 426 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨1, 16, 0, 13, by decide, by decide, ⟨(64 : ℤ), by decide⟩⟩
private theorem exists_427 :
    ∃ w x y z : ℕ, 0 < w ∧ 427 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨3, 9, 16, 9, by decide, by decide, ⟨(69 : ℤ), by decide⟩⟩
private theorem exists_428 :
    ∃ w x y z : ℕ, 0 < w ∧ 428 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨3, 9, 13, 13, by decide, by decide, ⟨(27 : ℤ), by decide⟩⟩
private theorem exists_429 :
    ∃ w x y z : ℕ, 0 < w ∧ 429 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨2, 16, 0, 13, by decide, by decide, ⟨(64 : ℤ), by decide⟩⟩
private theorem exists_430 :
    ∃ w x y z : ℕ, 0 < w ∧ 430 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨3, 9, 18, 4, by decide, by decide, ⟨(69 : ℤ), by decide⟩⟩
private theorem exists_431 :
    ∃ w x y z : ℕ, 0 < w ∧ 431 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨3, 1, 15, 14, by decide, by decide, ⟨(29 : ℤ), by decide⟩⟩
private theorem exists_432 :
    ∃ w x y z : ℕ, 0 < w ∧ 432 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨4, 4, 0, 20, by decide, by decide, ⟨(8 : ℤ), by decide⟩⟩
private theorem exists_433 :
    ∃ w x y z : ℕ, 0 < w ∧ 433 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨1, 4, 20, 4, by decide, by decide, ⟨(72 : ℤ), by decide⟩⟩
private theorem exists_434 :
    ∃ w x y z : ℕ, 0 < w ∧ 434 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨3, 16, 0, 13, by decide, by decide, ⟨(64 : ℤ), by decide⟩⟩
private theorem exists_435 :
    ∃ w x y z : ℕ, 0 < w ∧ 435 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨1, 9, 17, 8, by decide, by decide, ⟨(75 : ℤ), by decide⟩⟩
private theorem exists_436 :
    ∃ w x y z : ℕ, 0 < w ∧ 436 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨2, 4, 20, 4, by decide, by decide, ⟨(72 : ℤ), by decide⟩⟩
private theorem exists_437 :
    ∃ w x y z : ℕ, 0 < w ∧ 437 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨4, 9, 18, 4, by decide, by decide, ⟨(69 : ℤ), by decide⟩⟩
private theorem exists_438 :
    ∃ w x y z : ℕ, 0 < w ∧ 438 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨2, 9, 17, 8, by decide, by decide, ⟨(75 : ℤ), by decide⟩⟩
private theorem exists_439 :
    ∃ w x y z : ℕ, 0 < w ∧ 439 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨5, 9, 18, 3, by decide, by decide, ⟨(63 : ℤ), by decide⟩⟩
private theorem exists_440 :
    ∃ w x y z : ℕ, 0 < w ∧ 440 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨6, 16, 2, 12, by decide, by decide, ⟨(56 : ℤ), by decide⟩⟩
private theorem exists_441 :
    ∃ w x y z : ℕ, 0 < w ∧ 441 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨3, 4, 20, 4, by decide, by decide, ⟨(72 : ℤ), by decide⟩⟩
private theorem exists_442 :
    ∃ w x y z : ℕ, 0 < w ∧ 442 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨1, 0, 0, 21, by decide, by decide, ⟨(0 : ℤ), by decide⟩⟩
private theorem exists_443 :
    ∃ w x y z : ℕ, 0 < w ∧ 443 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨1, 1, 0, 21, by decide, by decide, ⟨(1 : ℤ), by decide⟩⟩
private theorem exists_444 :
    ∃ w x y z : ℕ, 0 < w ∧ 444 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨1, 1, 21, 1, by decide, by decide, ⟨(41 : ℤ), by decide⟩⟩
private theorem exists_445 :
    ∃ w x y z : ℕ, 0 < w ∧ 445 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨2, 0, 0, 21, by decide, by decide, ⟨(0 : ℤ), by decide⟩⟩
private theorem exists_446 :
    ∃ w x y z : ℕ, 0 < w ∧ 446 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨2, 1, 0, 21, by decide, by decide, ⟨(1 : ℤ), by decide⟩⟩
private theorem exists_447 :
    ∃ w x y z : ℕ, 0 < w ∧ 447 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨1, 9, 13, 14, by decide, by decide, ⟨(1 : ℤ), by decide⟩⟩
private theorem exists_448 :
    ∃ w x y z : ℕ, 0 < w ∧ 448 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨4, 4, 20, 4, by decide, by decide, ⟨(72 : ℤ), by decide⟩⟩
private theorem exists_449 :
    ∃ w x y z : ℕ, 0 < w ∧ 449 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨7, 0, 0, 20, by decide, by decide, ⟨(0 : ℤ), by decide⟩⟩
private theorem exists_450 :
    ∃ w x y z : ℕ, 0 < w ∧ 450 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨1, 16, 12, 7, by decide, by decide, ⟨(76 : ℤ), by decide⟩⟩

private theorem exists_block_301_320 (n : ℕ) (hlo : 301 ≤ n) (hhi : n ≤ 320) (hpos : 0 < n) :
    ∃ w x y z : ℕ, 0 < w ∧ n = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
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
    ∃ w x y z : ℕ, 0 < w ∧ n = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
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
    ∃ w x y z : ℕ, 0 < w ∧ n = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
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
    ∃ w x y z : ℕ, 0 < w ∧ n = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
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
    ∃ w x y z : ℕ, 0 < w ∧ n = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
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
    ∃ w x y z : ℕ, 0 < w ∧ n = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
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
    ∃ w x y z : ℕ, 0 < w ∧ n = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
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
    ∃ w x y z : ℕ, 0 < w ∧ n = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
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
    ∃ w x y z : ℕ, 0 < w ∧ n = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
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
    ∃ w x y z : ℕ, 0 < w ∧ n = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ)

def H2 : Prop :=
  ∀ n : ℕ, 450 < n → 0 < n →
    ∃ w x y z : ℕ, 0 < w ∧ n = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ)

theorem H1_holds : H1 := by
  intro n hn hN hpos
  exact exists_of_range n hn hN hpos

theorem main : H1 → H2 → OMA.R_oeis_a279056_R1.H2 := by
  intro h1 h2 n hn hpos
  rcases Nat.lt_or_ge 450 n with h | h
  · exact h2 n h hpos
  · exact h1 n hn h hpos

end OMA.R_oeis_a279056_R1_H2_R1

