import OMAReductions.R_oeis_a306790_R1
import Mathlib

/-
  Every n with 300 < n ≤ 450 is a nonzero generalized pentagonal number plus the
  stated cubic binomial forms. The leftover is the same claim for every n > 450.
-/

namespace OMA.R_oeis_a306790_R1_H2_R1

private theorem exists_301 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (301 : ℤ) := by
  refine ⟨(3 : ℤ), 0, 11, by decide, by decide⟩
private theorem exists_302 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (302 : ℤ) := by
  refine ⟨(3 : ℤ), 7, 5, by decide, by decide⟩
private theorem exists_303 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (303 : ℤ) := by
  refine ⟨(3 : ℤ), 6, 8, by decide, by decide⟩
private theorem exists_304 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (304 : ℤ) := by
  refine ⟨(3 : ℤ), 1, 11, by decide, by decide⟩
private theorem exists_305 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (305 : ℤ) := by
  refine ⟨(2 : ℤ), 2, 11, by decide, by decide⟩
private theorem exists_306 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (306 : ℤ) := by
  refine ⟨(4 : ℤ), 4, 10, by decide, by decide⟩
private theorem exists_307 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (307 : ℤ) := by
  refine ⟨(6 : ℤ), 3, 10, by decide, by decide⟩
private theorem exists_308 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (308 : ℤ) := by
  refine ⟨(12 : ℤ), 3, 6, by decide, by decide⟩
private theorem exists_309 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (309 : ℤ) := by
  refine ⟨(6 : ℤ), 6, 7, by decide, by decide⟩
private theorem exists_310 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (310 : ℤ) := by
  refine ⟨(1 : ℤ), 7, 6, by decide, by decide⟩
private theorem exists_311 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (311 : ℤ) := by
  refine ⟨(14 : ℤ), 0, 3, by decide, by decide⟩
private theorem exists_312 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (312 : ℤ) := by
  refine ⟨(4 : ℤ), 0, 11, by decide, by decide⟩
private theorem exists_313 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (313 : ℤ) := by
  refine ⟨(3 : ℤ), 2, 11, by decide, by decide⟩
private theorem exists_314 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (314 : ℤ) := by
  refine ⟨(4 : ℤ), 6, 8, by decide, by decide⟩
private theorem exists_315 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (315 : ℤ) := by
  refine ⟨(2 : ℤ), 7, 6, by decide, by decide⟩
private theorem exists_316 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (316 : ℤ) := by
  refine ⟨(10 : ℤ), 5, 6, by decide, by decide⟩
private theorem exists_317 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (317 : ℤ) := by
  refine ⟨(12 : ℤ), 4, 5, by decide, by decide⟩
private theorem exists_318 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (318 : ℤ) := by
  refine ⟨(1 : ℤ), 3, 11, by decide, by decide⟩
private theorem exists_319 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (319 : ℤ) := by
  refine ⟨(6 : ℤ), 7, 3, by decide, by decide⟩
private theorem exists_320 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (320 : ℤ) := by
  refine ⟨(5 : ℤ), 4, 10, by decide, by decide⟩
private theorem exists_321 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (321 : ℤ) := by
  refine ⟨(9 : ℤ), 3, 9, by decide, by decide⟩
private theorem exists_322 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (322 : ℤ) := by
  refine ⟨(-5 : ℤ), 7, 5, by decide, by decide⟩
private theorem exists_323 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (323 : ℤ) := by
  refine ⟨(2 : ℤ), 3, 11, by decide, by decide⟩
private theorem exists_324 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (324 : ℤ) := by
  refine ⟨(4 : ℤ), 2, 11, by decide, by decide⟩
private theorem exists_325 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (325 : ℤ) := by
  refine ⟨(8 : ℤ), 4, 9, by decide, by decide⟩
private theorem exists_326 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (326 : ℤ) := by
  refine ⟨(5 : ℤ), 0, 11, by decide, by decide⟩
private theorem exists_327 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (327 : ℤ) := by
  refine ⟨(1 : ℤ), 5, 10, by decide, by decide⟩
private theorem exists_328 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (328 : ℤ) := by
  refine ⟨(5 : ℤ), 6, 8, by decide, by decide⟩
private theorem exists_329 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (329 : ℤ) := by
  refine ⟨(5 : ℤ), 1, 11, by decide, by decide⟩
private theorem exists_330 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (330 : ℤ) := by
  refine ⟨(7 : ℤ), 7, 1, by decide, by decide⟩
private theorem exists_331 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (331 : ℤ) := by
  refine ⟨(3 : ℤ), 3, 11, by decide, by decide⟩
private theorem exists_332 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (332 : ℤ) := by
  refine ⟨(2 : ℤ), 5, 10, by decide, by decide⟩
private theorem exists_333 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (333 : ℤ) := by
  refine ⟨(7 : ℤ), 7, 2, by decide, by decide⟩
private theorem exists_334 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (334 : ℤ) := by
  refine ⟨(4 : ℤ), 7, 6, by decide, by decide⟩
private theorem exists_335 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (335 : ℤ) := by
  refine ⟨(1 : ℤ), 6, 9, by decide, by decide⟩
private theorem exists_336 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (336 : ℤ) := by
  refine ⟨(12 : ℤ), 3, 7, by decide, by decide⟩
private theorem exists_337 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (337 : ℤ) := by
  refine ⟨(6 : ℤ), 4, 10, by decide, by decide⟩
private theorem exists_338 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (338 : ℤ) := by
  refine ⟨(1 : ℤ), 7, 7, by decide, by decide⟩
private theorem exists_339 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (339 : ℤ) := by
  refine ⟨(7 : ℤ), 7, 3, by decide, by decide⟩
private theorem exists_340 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (340 : ℤ) := by
  refine ⟨(2 : ℤ), 6, 9, by decide, by decide⟩
private theorem exists_341 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (341 : ℤ) := by
  refine ⟨(14 : ℤ), 3, 3, by decide, by decide⟩
private theorem exists_342 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (342 : ℤ) := by
  refine ⟨(4 : ℤ), 3, 11, by decide, by decide⟩
private theorem exists_343 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (343 : ℤ) := by
  refine ⟨(2 : ℤ), 7, 7, by decide, by decide⟩
private theorem exists_344 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (344 : ℤ) := by
  refine ⟨(6 : ℤ), 7, 5, by decide, by decide⟩
private theorem exists_345 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (345 : ℤ) := by
  refine ⟨(6 : ℤ), 6, 8, by decide, by decide⟩
private theorem exists_346 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (346 : ℤ) := by
  refine ⟨(6 : ℤ), 1, 11, by decide, by decide⟩
private theorem exists_347 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (347 : ℤ) := by
  refine ⟨(7 : ℤ), 5, 9, by decide, by decide⟩
private theorem exists_348 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (348 : ℤ) := by
  refine ⟨(1 : ℤ), 4, 11, by decide, by decide⟩
private theorem exists_349 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (349 : ℤ) := by
  refine ⟨(7 : ℤ), 7, 4, by decide, by decide⟩
private theorem exists_350 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (350 : ℤ) := by
  refine ⟨(8 : ℤ), 3, 10, by decide, by decide⟩
private theorem exists_351 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (351 : ℤ) := by
  refine ⟨(3 : ℤ), 7, 7, by decide, by decide⟩
private theorem exists_352 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (352 : ℤ) := by
  refine ⟨(8 : ℤ), 6, 7, by decide, by decide⟩
private theorem exists_353 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (353 : ℤ) := by
  refine ⟨(2 : ℤ), 4, 11, by decide, by decide⟩
private theorem exists_354 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (354 : ℤ) := by
  refine ⟨(12 : ℤ), 2, 8, by decide, by decide⟩
private theorem exists_355 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (355 : ℤ) := by
  refine ⟨(6 : ℤ), 2, 11, by decide, by decide⟩
private theorem exists_356 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (356 : ℤ) := by
  refine ⟨(5 : ℤ), 3, 11, by decide, by decide⟩
private theorem exists_357 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (357 : ℤ) := by
  refine ⟨(7 : ℤ), 4, 10, by decide, by decide⟩
private theorem exists_358 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (358 : ℤ) := by
  refine ⟨(9 : ℤ), 2, 10, by decide, by decide⟩
private theorem exists_359 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (359 : ℤ) := by
  refine ⟨(4 : ℤ), 6, 9, by decide, by decide⟩
private theorem exists_360 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (360 : ℤ) := by
  refine ⟨(14 : ℤ), 1, 6, by decide, by decide⟩
private theorem exists_361 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (361 : ℤ) := by
  refine ⟨(3 : ℤ), 4, 11, by decide, by decide⟩
private theorem exists_362 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (362 : ℤ) := by
  refine ⟨(1 : ℤ), 8, 0, by decide, by decide⟩
private theorem exists_363 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (363 : ℤ) := by
  refine ⟨(1 : ℤ), 8, 1, by decide, by decide⟩
private theorem exists_364 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (364 : ℤ) := by
  refine ⟨(7 : ℤ), 7, 5, by decide, by decide⟩
private theorem exists_365 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (365 : ℤ) := by
  refine ⟨(5 : ℤ), 5, 10, by decide, by decide⟩
private theorem exists_366 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (366 : ℤ) := by
  refine ⟨(1 : ℤ), 0, 12, by decide, by decide⟩
private theorem exists_367 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (367 : ℤ) := by
  refine ⟨(2 : ℤ), 8, 0, by decide, by decide⟩
private theorem exists_368 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (368 : ℤ) := by
  refine ⟨(2 : ℤ), 8, 1, by decide, by decide⟩
private theorem exists_369 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (369 : ℤ) := by
  refine ⟨(1 : ℤ), 1, 12, by decide, by decide⟩
private theorem exists_370 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (370 : ℤ) := by
  refine ⟨(8 : ℤ), 5, 9, by decide, by decide⟩
private theorem exists_371 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (371 : ℤ) := by
  refine ⟨(2 : ℤ), 0, 12, by decide, by decide⟩
private theorem exists_372 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (372 : ℤ) := by
  refine ⟨(1 : ℤ), 8, 3, by decide, by decide⟩
private theorem exists_373 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (373 : ℤ) := by
  refine ⟨(5 : ℤ), 6, 9, by decide, by decide⟩
private theorem exists_374 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (374 : ℤ) := by
  refine ⟨(1 : ℤ), 7, 8, by decide, by decide⟩
private theorem exists_375 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (375 : ℤ) := by
  refine ⟨(3 : ℤ), 8, 0, by decide, by decide⟩
private theorem exists_376 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (376 : ℤ) := by
  refine ⟨(3 : ℤ), 8, 1, by decide, by decide⟩
private theorem exists_377 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (377 : ℤ) := by
  refine ⟨(2 : ℤ), 8, 3, by decide, by decide⟩
private theorem exists_378 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (378 : ℤ) := by
  refine ⟨(1 : ℤ), 2, 12, by decide, by decide⟩
private theorem exists_379 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (379 : ℤ) := by
  refine ⟨(2 : ℤ), 7, 8, by decide, by decide⟩
private theorem exists_380 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (380 : ℤ) := by
  refine ⟨(8 : ℤ), 4, 10, by decide, by decide⟩
private theorem exists_381 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (381 : ℤ) := by
  refine ⟨(14 : ℤ), 4, 4, by decide, by decide⟩
private theorem exists_382 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (382 : ℤ) := by
  refine ⟨(1 : ℤ), 8, 4, by decide, by decide⟩
private theorem exists_383 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (383 : ℤ) := by
  refine ⟨(2 : ℤ), 2, 12, by decide, by decide⟩
private theorem exists_384 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (384 : ℤ) := by
  refine ⟨(-3 : ℤ), 7, 8, by decide, by decide⟩
private theorem exists_385 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (385 : ℤ) := by
  refine ⟨(3 : ℤ), 8, 3, by decide, by decide⟩
private theorem exists_386 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (386 : ℤ) := by
  refine ⟨(4 : ℤ), 8, 0, by decide, by decide⟩
private theorem exists_387 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (387 : ℤ) := by
  refine ⟨(2 : ℤ), 8, 4, by decide, by decide⟩
private theorem exists_388 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (388 : ℤ) := by
  refine ⟨(8 : ℤ), 6, 8, by decide, by decide⟩
private theorem exists_389 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (389 : ℤ) := by
  refine ⟨(8 : ℤ), 1, 11, by decide, by decide⟩
private theorem exists_390 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (390 : ℤ) := by
  refine ⟨(1 : ℤ), 6, 10, by decide, by decide⟩
private theorem exists_391 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (391 : ℤ) := by
  refine ⟨(3 : ℤ), 2, 12, by decide, by decide⟩
private theorem exists_392 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (392 : ℤ) := by
  refine ⟨(13 : ℤ), 2, 8, by decide, by decide⟩
private theorem exists_393 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (393 : ℤ) := by
  refine ⟨(1 : ℤ), 5, 11, by decide, by decide⟩
private theorem exists_394 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (394 : ℤ) := by
  refine ⟨(12 : ℤ), 6, 2, by decide, by decide⟩
private theorem exists_395 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (395 : ℤ) := by
  refine ⟨(2 : ℤ), 6, 10, by decide, by decide⟩
private theorem exists_396 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (396 : ℤ) := by
  refine ⟨(1 : ℤ), 3, 12, by decide, by decide⟩
private theorem exists_397 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (397 : ℤ) := by
  refine ⟨(1 : ℤ), 8, 5, by decide, by decide⟩
private theorem exists_398 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (398 : ℤ) := by
  refine ⟨(2 : ℤ), 5, 11, by decide, by decide⟩
private theorem exists_399 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (399 : ℤ) := by
  refine ⟨(12 : ℤ), 2, 9, by decide, by decide⟩
private theorem exists_400 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (400 : ℤ) := by
  refine ⟨(5 : ℤ), 8, 0, by decide, by decide⟩
private theorem exists_401 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (401 : ℤ) := by
  refine ⟨(2 : ℤ), 3, 12, by decide, by decide⟩
private theorem exists_402 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (402 : ℤ) := by
  refine ⟨(2 : ℤ), 8, 5, by decide, by decide⟩
private theorem exists_403 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (403 : ℤ) := by
  refine ⟨(3 : ℤ), 6, 10, by decide, by decide⟩
private theorem exists_404 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (404 : ℤ) := by
  refine ⟨(5 : ℤ), 0, 12, by decide, by decide⟩
private theorem exists_405 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (405 : ℤ) := by
  refine ⟨(10 : ℤ), 3, 10, by decide, by decide⟩
private theorem exists_406 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (406 : ℤ) := by
  refine ⟨(3 : ℤ), 5, 11, by decide, by decide⟩
private theorem exists_407 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (407 : ℤ) := by
  refine ⟨(5 : ℤ), 1, 12, by decide, by decide⟩
private theorem exists_408 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (408 : ℤ) := by
  refine ⟨(8 : ℤ), 7, 6, by decide, by decide⟩
private theorem exists_409 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (409 : ℤ) := by
  refine ⟨(3 : ℤ), 3, 12, by decide, by decide⟩
private theorem exists_410 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (410 : ℤ) := by
  refine ⟨(3 : ℤ), 8, 5, by decide, by decide⟩
private theorem exists_411 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (411 : ℤ) := by
  refine ⟨(10 : ℤ), 7, 2, by decide, by decide⟩
private theorem exists_412 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (412 : ℤ) := by
  refine ⟨(5 : ℤ), 7, 8, by decide, by decide⟩
private theorem exists_413 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (413 : ℤ) := by
  refine ⟨(7 : ℤ), 7, 7, by decide, by decide⟩
private theorem exists_414 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (414 : ℤ) := by
  refine ⟨(4 : ℤ), 6, 10, by decide, by decide⟩
private theorem exists_415 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (415 : ℤ) := by
  refine ⟨(9 : ℤ), 1, 11, by decide, by decide⟩
private theorem exists_416 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (416 : ℤ) := by
  refine ⟨(5 : ℤ), 2, 12, by decide, by decide⟩
private theorem exists_417 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (417 : ℤ) := by
  refine ⟨(4 : ℤ), 5, 11, by decide, by decide⟩
private theorem exists_418 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (418 : ℤ) := by
  refine ⟨(1 : ℤ), 8, 6, by decide, by decide⟩
private theorem exists_419 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (419 : ℤ) := by
  refine ⟨(1 : ℤ), 7, 9, by decide, by decide⟩
private theorem exists_420 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (420 : ℤ) := by
  refine ⟨(4 : ℤ), 3, 12, by decide, by decide⟩
private theorem exists_421 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (421 : ℤ) := by
  refine ⟨(4 : ℤ), 8, 5, by decide, by decide⟩
private theorem exists_422 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (422 : ℤ) := by
  refine ⟨(16 : ℤ), 3, 0, by decide, by decide⟩
private theorem exists_423 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (423 : ℤ) := by
  refine ⟨(2 : ℤ), 8, 6, by decide, by decide⟩
private theorem exists_424 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (424 : ℤ) := by
  refine ⟨(2 : ℤ), 7, 9, by decide, by decide⟩
private theorem exists_425 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (425 : ℤ) := by
  refine ⟨(8 : ℤ), 5, 10, by decide, by decide⟩
private theorem exists_426 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (426 : ℤ) := by
  refine ⟨(1 : ℤ), 4, 12, by decide, by decide⟩
private theorem exists_427 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (427 : ℤ) := by
  refine ⟨(6 : ℤ), 8, 3, by decide, by decide⟩
private theorem exists_428 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (428 : ℤ) := by
  refine ⟨(5 : ℤ), 6, 10, by decide, by decide⟩
private theorem exists_429 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (429 : ℤ) := by
  refine ⟨(6 : ℤ), 7, 8, by decide, by decide⟩
private theorem exists_430 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (430 : ℤ) := by
  refine ⟨(16 : ℤ), 1, 5, by decide, by decide⟩
private theorem exists_431 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (431 : ℤ) := by
  refine ⟨(2 : ℤ), 4, 12, by decide, by decide⟩
private theorem exists_432 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (432 : ℤ) := by
  refine ⟨(3 : ℤ), 7, 9, by decide, by decide⟩
private theorem exists_433 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (433 : ℤ) := by
  refine ⟨(6 : ℤ), 2, 12, by decide, by decide⟩
private theorem exists_434 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (434 : ℤ) := by
  refine ⟨(5 : ℤ), 3, 12, by decide, by decide⟩
private theorem exists_435 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (435 : ℤ) := by
  refine ⟨(5 : ℤ), 8, 5, by decide, by decide⟩
private theorem exists_436 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (436 : ℤ) := by
  refine ⟨(8 : ℤ), 7, 7, by decide, by decide⟩
private theorem exists_437 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (437 : ℤ) := by
  refine ⟨(6 : ℤ), 8, 4, by decide, by decide⟩
private theorem exists_438 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (438 : ℤ) := by
  refine ⟨(7 : ℤ), 8, 1, by decide, by decide⟩
private theorem exists_439 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (439 : ℤ) := by
  refine ⟨(3 : ℤ), 4, 12, by decide, by decide⟩
private theorem exists_440 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (440 : ℤ) := by
  refine ⟨(11 : ℤ), 7, 1, by decide, by decide⟩
private theorem exists_441 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (441 : ℤ) := by
  refine ⟨(7 : ℤ), 0, 12, by decide, by decide⟩
private theorem exists_442 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (442 : ℤ) := by
  refine ⟨(4 : ℤ), 8, 6, by decide, by decide⟩
private theorem exists_443 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (443 : ℤ) := by
  refine ⟨(4 : ℤ), 7, 9, by decide, by decide⟩
private theorem exists_444 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (444 : ℤ) := by
  refine ⟨(7 : ℤ), 1, 12, by decide, by decide⟩
private theorem exists_445 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (445 : ℤ) := by
  refine ⟨(6 : ℤ), 6, 10, by decide, by decide⟩
private theorem exists_446 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (446 : ℤ) := by
  refine ⟨(1 : ℤ), 8, 7, by decide, by decide⟩
private theorem exists_447 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (447 : ℤ) := by
  refine ⟨(7 : ℤ), 8, 3, by decide, by decide⟩
private theorem exists_448 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (448 : ℤ) := by
  refine ⟨(6 : ℤ), 5, 11, by decide, by decide⟩
private theorem exists_449 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (449 : ℤ) := by
  refine ⟨(7 : ℤ), 7, 8, by decide, by decide⟩
private theorem exists_450 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (450 : ℤ) := by
  refine ⟨(4 : ℤ), 4, 12, by decide, by decide⟩

private theorem exists_block_301_320 (n : ℕ) (hlo : 301 ≤ n) (hhi : n ≤ 320) (hpos : 0 < n) :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧ x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 + ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (n : ℤ) := by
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
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧ x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 + ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (n : ℤ) := by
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
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧ x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 + ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (n : ℤ) := by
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
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧ x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 + ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (n : ℤ) := by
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
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧ x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 + ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (n : ℤ) := by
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
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧ x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 + ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (n : ℤ) := by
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
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧ x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 + ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (n : ℤ) := by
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
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧ x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 + ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (n : ℤ) := by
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
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧ x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 + ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (n : ℤ) := by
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
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (n : ℤ)

def H2 : Prop :=
  ∀ n : ℕ, 450 < n → 0 < n →
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (n : ℤ)

theorem H1_holds : H1 := by
  intro n hn hN hpos
  exact exists_of_range n hn hN hpos

theorem main : H1 → H2 → OMA.R_oeis_a306790_R1.H2 := by
  intro h1 h2 n hn hpos
  rcases Nat.lt_or_ge 450 n with h | h
  · exact h2 n h hpos
  · exact h1 n hn h hpos

end OMA.R_oeis_a306790_R1_H2_R1

