import OMAReductions.R_oeis_a270559_R1
import Mathlib

/-
  Every n with 300 < n ≤ 450 is x^4+x^3+y^2 plus a positive triangular number, with
  x a nonzero integer. The leftover is the same claim for every n > 450.
-/

namespace OMA.R_oeis_a270559_R1_H2_R1

private theorem exists_301 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (301 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(1 : ℤ), by decide, 17, 4, by decide, by decide⟩
private theorem exists_302 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (302 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(1 : ℤ), by decide, 0, 24, by decide, by decide⟩
private theorem exists_303 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (303 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(1 : ℤ), by decide, 1, 24, by decide, by decide⟩
private theorem exists_304 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (304 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(1 : ℤ), by decide, 7, 22, by decide, by decide⟩
private theorem exists_305 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (305 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(1 : ℤ), by decide, 15, 12, by decide, by decide⟩
private theorem exists_306 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (306 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(1 : ℤ), by decide, 2, 24, by decide, by decide⟩
private theorem exists_307 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (307 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(1 : ℤ), by decide, 13, 16, by decide, by decide⟩
private theorem exists_308 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (308 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(2 : ℤ), by decide, 16, 7, by decide, by decide⟩
private theorem exists_309 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (309 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(2 : ℤ), by decide, 3, 23, by decide, by decide⟩
private theorem exists_310 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (310 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(3 : ℤ), by decide, 7, 17, by decide, by decide⟩
private theorem exists_311 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (311 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(1 : ℤ), by decide, 3, 24, by decide, by decide⟩
private theorem exists_312 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (312 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(1 : ℤ), by decide, 10, 20, by decide, by decide⟩
private theorem exists_313 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (313 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(1 : ℤ), by decide, 11, 19, by decide, by decide⟩
private theorem exists_314 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (314 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(1 : ℤ), by decide, 6, 23, by decide, by decide⟩
private theorem exists_315 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (315 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(2 : ℤ), by decide, 9, 20, by decide, by decide⟩
private theorem exists_316 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (316 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(2 : ℤ), by decide, 4, 23, by decide, by decide⟩
private theorem exists_317 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (317 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(1 : ℤ), by decide, 12, 18, by decide, by decide⟩
private theorem exists_318 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (318 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(1 : ℤ), by decide, 4, 24, by decide, by decide⟩
private theorem exists_319 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (319 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(1 : ℤ), by decide, 8, 22, by decide, by decide⟩
private theorem exists_320 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (320 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(3 : ℤ), by decide, 11, 13, by decide, by decide⟩
private theorem exists_321 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (321 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(2 : ℤ), by decide, 12, 17, by decide, by decide⟩
private theorem exists_322 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (322 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(3 : ℤ), by decide, 2, 20, by decide, by decide⟩
private theorem exists_323 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (323 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(2 : ℤ), by decide, 17, 4, by decide, by decide⟩
private theorem exists_324 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (324 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(1 : ℤ), by decide, 13, 17, by decide, by decide⟩
private theorem exists_325 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (325 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(2 : ℤ), by decide, 1, 24, by decide, by decide⟩
private theorem exists_326 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (326 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(2 : ℤ), by decide, 7, 22, by decide, by decide⟩
private theorem exists_327 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (327 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(1 : ℤ), by decide, 0, 25, by decide, by decide⟩
private theorem exists_328 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (328 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(1 : ℤ), by decide, 1, 25, by decide, by decide⟩
private theorem exists_329 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (329 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(1 : ℤ), by decide, 18, 2, by decide, by decide⟩
private theorem exists_330 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (330 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(3 : ℤ), by decide, 12, 12, by decide, by decide⟩
private theorem exists_331 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (331 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(1 : ℤ), by decide, 2, 25, by decide, by decide⟩
private theorem exists_332 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (332 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(1 : ℤ), by decide, 15, 14, by decide, by decide⟩
private theorem exists_333 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (333 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(1 : ℤ), by decide, 10, 21, by decide, by decide⟩
private theorem exists_334 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (334 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(1 : ℤ), by decide, 14, 16, by decide, by decide⟩
private theorem exists_335 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (335 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(2 : ℤ), by decide, 11, 19, by decide, by decide⟩
private theorem exists_336 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (336 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(1 : ℤ), by decide, 3, 25, by decide, by decide⟩
private theorem exists_337 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (337 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(4 : ℤ), by decide, 4, 1, by decide, by decide⟩
private theorem exists_338 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (338 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(1 : ℤ), by decide, 6, 24, by decide, by decide⟩
private theorem exists_339 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (339 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(2 : ℤ), by decide, 12, 18, by decide, by decide⟩
private theorem exists_340 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (340 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(2 : ℤ), by decide, 4, 24, by decide, by decide⟩
private theorem exists_341 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (341 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(1 : ℤ), by decide, 18, 5, by decide, by decide⟩
private theorem exists_342 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (342 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(1 : ℤ), by decide, 8, 23, by decide, by decide⟩
private theorem exists_343 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (343 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(1 : ℤ), by decide, 4, 25, by decide, by decide⟩
private theorem exists_344 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (344 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(3 : ℤ), by decide, 10, 16, by decide, by decide⟩
private theorem exists_345 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (345 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(4 : ℤ), by decide, 2, 6, by decide, by decide⟩
private theorem exists_346 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (346 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(1 : ℤ), by decide, 17, 10, by decide, by decide⟩
private theorem exists_347 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (347 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(1 : ℤ), by decide, 15, 15, by decide, by decide⟩
private theorem exists_348 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (348 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(3 : ℤ), by decide, 3, 21, by decide, by decide⟩
private theorem exists_349 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (349 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(1 : ℤ), by decide, 16, 13, by decide, by decide⟩
private theorem exists_350 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (350 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(2 : ℤ), by decide, 1, 25, by decide, by decide⟩
private theorem exists_351 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (351 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(1 : ℤ), by decide, 7, 24, by decide, by decide⟩
private theorem exists_352 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (352 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(1 : ℤ), by decide, 5, 25, by decide, by decide⟩
private theorem exists_353 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (353 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(1 : ℤ), by decide, 0, 26, by decide, by decide⟩
private theorem exists_354 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (354 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(1 : ℤ), by decide, 1, 26, by decide, by decide⟩
private theorem exists_355 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (355 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(1 : ℤ), by decide, 10, 22, by decide, by decide⟩
private theorem exists_356 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (356 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(1 : ℤ), by decide, 12, 20, by decide, by decide⟩
private theorem exists_357 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (357 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(1 : ℤ), by decide, 2, 26, by decide, by decide⟩
private theorem exists_358 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (358 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(2 : ℤ), by decide, 3, 25, by decide, by decide⟩
private theorem exists_359 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (359 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(1 : ℤ), by decide, 9, 23, by decide, by decide⟩
private theorem exists_360 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (360 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(2 : ℤ), by decide, 6, 24, by decide, by decide⟩
private theorem exists_361 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (361 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(1 : ℤ), by decide, 13, 19, by decide, by decide⟩
private theorem exists_362 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (362 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(1 : ℤ), by decide, 3, 26, by decide, by decide⟩
private theorem exists_363 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (363 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(1 : ℤ), by decide, 6, 25, by decide, by decide⟩
private theorem exists_364 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (364 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(1 : ℤ), by decide, 19, 1, by decide, by decide⟩
private theorem exists_365 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (365 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(2 : ℤ), by decide, 4, 25, by decide, by decide⟩
private theorem exists_366 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (366 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(1 : ℤ), by decide, 8, 24, by decide, by decide⟩
private theorem exists_367 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (367 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(3 : ℤ), by decide, 7, 20, by decide, by decide⟩
private theorem exists_368 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (368 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(2 : ℤ), by decide, 17, 10, by decide, by decide⟩
private theorem exists_369 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (369 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(1 : ℤ), by decide, 4, 26, by decide, by decide⟩
private theorem exists_370 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (370 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(3 : ℤ), by decide, 3, 22, by decide, by decide⟩
private theorem exists_371 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (371 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(1 : ℤ), by decide, 18, 9, by decide, by decide⟩
private theorem exists_372 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (372 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(3 : ℤ), by decide, 12, 15, by decide, by decide⟩
private theorem exists_373 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (373 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(1 : ℤ), by decide, 19, 4, by decide, by decide⟩
private theorem exists_374 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (374 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(2 : ℤ), by decide, 5, 25, by decide, by decide⟩
private theorem exists_375 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (375 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(2 : ℤ), by decide, 0, 26, by decide, by decide⟩
private theorem exists_376 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (376 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(1 : ℤ), by decide, 7, 25, by decide, by decide⟩
private theorem exists_377 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (377 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(1 : ℤ), by decide, 12, 21, by decide, by decide⟩
private theorem exists_378 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (378 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(1 : ℤ), by decide, 5, 26, by decide, by decide⟩
private theorem exists_379 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (379 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(2 : ℤ), by decide, 2, 26, by decide, by decide⟩
private theorem exists_380 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (380 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(1 : ℤ), by decide, 0, 27, by decide, by decide⟩
private theorem exists_381 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (381 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(1 : ℤ), by decide, 1, 27, by decide, by decide⟩
private theorem exists_382 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (382 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(1 : ℤ), by decide, 17, 13, by decide, by decide⟩
private theorem exists_383 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (383 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(1 : ℤ), by decide, 9, 24, by decide, by decide⟩
private theorem exists_384 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (384 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(1 : ℤ), by decide, 2, 27, by decide, by decide⟩
private theorem exists_385 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (385 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(2 : ℤ), by decide, 6, 25, by decide, by decide⟩
private theorem exists_386 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (386 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(2 : ℤ), by decide, 19, 1, by decide, by decide⟩
private theorem exists_387 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (387 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(4 : ℤ), by decide, 1, 11, by decide, by decide⟩
private theorem exists_388 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (388 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(1 : ℤ), by decide, 14, 19, by decide, by decide⟩
private theorem exists_389 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (389 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(1 : ℤ), by decide, 3, 27, by decide, by decide⟩
private theorem exists_390 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (390 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(4 : ℤ), by decide, 2, 11, by decide, by decide⟩
private theorem exists_391 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (391 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(1 : ℤ), by decide, 8, 25, by decide, by decide⟩
private theorem exists_392 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (392 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(1 : ℤ), by decide, 18, 11, by decide, by decide⟩
private theorem exists_393 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (393 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(2 : ℤ), by decide, 18, 9, by decide, by decide⟩
private theorem exists_394 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (394 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(1 : ℤ), by decide, 16, 16, by decide, by decide⟩
private theorem exists_395 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (395 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(2 : ℤ), by decide, 19, 4, by decide, by decide⟩
private theorem exists_396 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (396 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(1 : ℤ), by decide, 4, 27, by decide, by decide⟩
private theorem exists_397 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (397 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(3 : ℤ), by decide, 6, 22, by decide, by decide⟩
private theorem exists_398 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (398 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(1 : ℤ), by decide, 15, 18, by decide, by decide⟩
private theorem exists_399 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (399 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(1 : ℤ), by decide, 11, 23, by decide, by decide⟩
private theorem exists_400 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (400 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(2 : ℤ), by decide, 5, 26, by decide, by decide⟩
private theorem exists_401 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (401 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(4 : ℤ), by decide, 6, 9, by decide, by decide⟩
private theorem exists_402 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (402 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(1 : ℤ), by decide, 7, 26, by decide, by decide⟩
private theorem exists_403 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (403 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(1 : ℤ), by decide, 20, 1, by decide, by decide⟩
private theorem exists_404 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (404 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(1 : ℤ), by decide, 18, 12, by decide, by decide⟩
private theorem exists_405 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (405 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(1 : ℤ), by decide, 5, 27, by decide, by decide⟩
private theorem exists_406 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (406 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(2 : ℤ), by decide, 2, 27, by decide, by decide⟩
private theorem exists_407 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (407 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(3 : ℤ), by decide, 17, 4, by decide, by decide⟩
private theorem exists_408 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (408 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(1 : ℤ), by decide, 0, 28, by decide, by decide⟩
private theorem exists_409 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (409 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(1 : ℤ), by decide, 1, 28, by decide, by decide⟩
private theorem exists_410 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (410 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(2 : ℤ), by decide, 14, 19, by decide, by decide⟩
private theorem exists_411 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (411 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(1 : ℤ), by decide, 16, 17, by decide, by decide⟩
private theorem exists_412 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (412 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(1 : ℤ), by decide, 2, 28, by decide, by decide⟩
private theorem exists_413 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (413 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(2 : ℤ), by decide, 8, 25, by decide, by decide⟩
private theorem exists_414 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (414 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(2 : ℤ), by decide, 18, 11, by decide, by decide⟩
private theorem exists_415 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (415 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(4 : ℤ), by decide, 2, 13, by decide, by decide⟩
private theorem exists_416 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (416 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(1 : ℤ), by decide, 6, 27, by decide, by decide⟩
private theorem exists_417 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (417 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(1 : ℤ), by decide, 3, 28, by decide, by decide⟩
private theorem exists_418 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (418 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(1 : ℤ), by decide, 19, 10, by decide, by decide⟩
private theorem exists_419 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (419 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(3 : ℤ), by decide, 11, 19, by decide, by decide⟩
private theorem exists_420 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (420 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(2 : ℤ), by decide, 15, 18, by decide, by decide⟩
private theorem exists_421 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (421 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(2 : ℤ), by decide, 11, 23, by decide, by decide⟩
private theorem exists_422 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (422 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(1 : ℤ), by decide, 12, 23, by decide, by decide⟩
private theorem exists_423 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (423 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(1 : ℤ), by decide, 11, 24, by decide, by decide⟩
private theorem exists_424 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (424 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(1 : ℤ), by decide, 4, 28, by decide, by decide⟩
private theorem exists_425 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (425 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(2 : ℤ), by decide, 20, 1, by decide, by decide⟩
private theorem exists_426 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (426 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(2 : ℤ), by decide, 18, 12, by decide, by decide⟩
private theorem exists_427 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (427 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(1 : ℤ), by decide, 10, 25, by decide, by decide⟩
private theorem exists_428 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (428 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(-1 : ℤ), by decide, 20, 7, by decide, by decide⟩
private theorem exists_429 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (429 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(1 : ℤ), by decide, 7, 27, by decide, by decide⟩
private theorem exists_430 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (430 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(1 : ℤ), by decide, 20, 7, by decide, by decide⟩
private theorem exists_431 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (431 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(1 : ℤ), by decide, 18, 14, by decide, by decide⟩
private theorem exists_432 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (432 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(-1 : ℤ), by decide, 9, 26, by decide, by decide⟩
private theorem exists_433 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (433 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(1 : ℤ), by decide, 5, 28, by decide, by decide⟩
private theorem exists_434 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (434 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(1 : ℤ), by decide, 9, 26, by decide, by decide⟩
private theorem exists_435 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (435 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(3 : ℤ), by decide, 18, 2, by decide, by decide⟩
private theorem exists_436 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (436 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(4 : ℤ), by decide, 5, 13, by decide, by decide⟩
private theorem exists_437 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (437 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(1 : ℤ), by decide, 0, 29, by decide, by decide⟩
private theorem exists_438 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (438 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(1 : ℤ), by decide, 1, 29, by decide, by decide⟩
private theorem exists_439 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (439 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(2 : ℤ), by decide, 3, 28, by decide, by decide⟩
private theorem exists_440 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (440 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(2 : ℤ), by decide, 19, 10, by decide, by decide⟩
private theorem exists_441 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (441 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(1 : ℤ), by decide, 2, 29, by decide, by decide⟩
private theorem exists_442 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (442 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(3 : ℤ), by decide, 3, 25, by decide, by decide⟩
private theorem exists_443 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (443 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(-2 : ℤ), by decide, 0, 29, by decide, by decide⟩
private theorem exists_444 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (444 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(1 : ℤ), by decide, 6, 28, by decide, by decide⟩
private theorem exists_445 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (445 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(2 : ℤ), by decide, 11, 24, by decide, by decide⟩
private theorem exists_446 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (446 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(1 : ℤ), by decide, 3, 29, by decide, by decide⟩
private theorem exists_447 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (447 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(1 : ℤ), by decide, 13, 23, by decide, by decide⟩
private theorem exists_448 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (448 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(1 : ℤ), by decide, 11, 25, by decide, by decide⟩
private theorem exists_449 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (449 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(1 : ℤ), by decide, 21, 3, by decide, by decide⟩
private theorem exists_450 :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (450 : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
  refine ⟨(4 : ℤ), by decide, 5, 14, by decide, by decide⟩

private theorem exists_block_301_320 (n : ℕ) (hlo : 301 ≤ n) (hhi : n ≤ 320) (hpos : 0 < n) :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧ (n : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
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
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧ (n : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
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
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧ (n : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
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
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧ (n : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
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
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧ (n : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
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
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧ (n : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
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
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧ (n : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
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
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧ (n : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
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
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧ (n : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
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
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (n : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ)

def H2 : Prop :=
  ∀ n : ℕ, 450 < n → 0 < n →
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (n : ℤ) = x ^ 4 + x ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ)

theorem H1_holds : H1 := by
  intro n hn hN hpos
  exact exists_of_range n hn hN hpos

theorem main : H1 → H2 → OMA.R_oeis_a270559_R1.H2 := by
  intro h1 h2 n hn hpos
  rcases Nat.lt_or_ge 450 n with h | h
  · exact h2 n h hpos
  · exact h1 n hn h hpos

end OMA.R_oeis_a270559_R1_H2_R1

