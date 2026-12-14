import OMAReductions.R_oeis_a308662_R1
import Mathlib

/-
  Every n with 300 < n ≤ 450 is a square of a 2^a 5^b plus the integer forms
  c(3c+1) and d(3d+2). The leftover is the same claim for every n > 450.
-/

namespace OMA.R_oeis_a308662_R1_H2_R1

private theorem exists_301 :
    ∃ a b : ℕ, ∃ c d : ℤ, (301 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨1, 1, (8 : ℤ), (-1 : ℤ), by decide⟩
private theorem exists_302 :
    ∃ a b : ℕ, ∃ c d : ℤ, (302 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 0, (-7 : ℤ), (7 : ℤ), by decide⟩
private theorem exists_303 :
    ∃ a b : ℕ, ∃ c d : ℤ, (303 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 1, (-6 : ℤ), (-8 : ℤ), by decide⟩
private theorem exists_304 :
    ∃ a b : ℕ, ∃ c d : ℤ, (304 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨2, 0, (5 : ℤ), (8 : ℤ), by decide⟩
private theorem exists_305 :
    ∃ a b : ℕ, ∃ c d : ℤ, (305 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 0, (-8 : ℤ), (6 : ℤ), by decide⟩
private theorem exists_306 :
    ∃ a b : ℕ, ∃ c d : ℤ, (306 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 0, (-4 : ℤ), (9 : ℤ), by decide⟩
private theorem exists_307 :
    ∃ a b : ℕ, ∃ c d : ℤ, (307 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 0, (-10 : ℤ), (2 : ℤ), by decide⟩
private theorem exists_308 :
    ∃ a b : ℕ, ∃ c d : ℤ, (308 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨1, 0, (-8 : ℤ), (6 : ℤ), by decide⟩
private theorem exists_309 :
    ∃ a b : ℕ, ∃ c d : ℤ, (309 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 0, (9 : ℤ), (4 : ℤ), by decide⟩
private theorem exists_310 :
    ∃ a b : ℕ, ∃ c d : ℤ, (310 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 1, (-3 : ℤ), (9 : ℤ), by decide⟩
private theorem exists_311 :
    ∃ a b : ℕ, ∃ c d : ℤ, (311 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 0, (-6 : ℤ), (8 : ℤ), by decide⟩
private theorem exists_312 :
    ∃ a b : ℕ, ∃ c d : ℤ, (312 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 0, (-10 : ℤ), (-3 : ℤ), by decide⟩
private theorem exists_313 :
    ∃ a b : ℕ, ∃ c d : ℤ, (313 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 1, (5 : ℤ), (8 : ℤ), by decide⟩
private theorem exists_314 :
    ∃ a b : ℕ, ∃ c d : ℤ, (314 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 0, (4 : ℤ), (9 : ℤ), by decide⟩
private theorem exists_315 :
    ∃ a b : ℕ, ∃ c d : ℤ, (315 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 1, (-10 : ℤ), (0 : ℤ), by decide⟩
private theorem exists_316 :
    ∃ a b : ℕ, ∃ c d : ℤ, (316 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 0, (7 : ℤ), (7 : ℤ), by decide⟩
private theorem exists_317 :
    ∃ a b : ℕ, ∃ c d : ℤ, (317 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 0, (-7 : ℤ), (-8 : ℤ), by decide⟩
private theorem exists_318 :
    ∃ a b : ℕ, ∃ c d : ℤ, (318 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 0, (-8 : ℤ), (-7 : ℤ), by decide⟩
private theorem exists_319 :
    ∃ a b : ℕ, ∃ c d : ℤ, (319 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 0, (10 : ℤ), (-2 : ℤ), by decide⟩
private theorem exists_320 :
    ∃ a b : ℕ, ∃ c d : ℤ, (320 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 0, (-9 : ℤ), (5 : ℤ), by decide⟩
private theorem exists_321 :
    ∃ a b : ℕ, ∃ c d : ℤ, (321 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 0, (0 : ℤ), (10 : ℤ), by decide⟩
private theorem exists_322 :
    ∃ a b : ℕ, ∃ c d : ℤ, (322 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨1, 0, (10 : ℤ), (-2 : ℤ), by decide⟩
private theorem exists_323 :
    ∃ a b : ℕ, ∃ c d : ℤ, (323 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 0, (-1 : ℤ), (10 : ℤ), by decide⟩
private theorem exists_324 :
    ∃ a b : ℕ, ∃ c d : ℤ, (324 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 0, (-10 : ℤ), (3 : ℤ), by decide⟩
private theorem exists_325 :
    ∃ a b : ℕ, ∃ c d : ℤ, (325 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 0, (-4 : ℤ), (-10 : ℤ), by decide⟩
private theorem exists_326 :
    ∃ a b : ℕ, ∃ c d : ℤ, (326 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 1, (-7 : ℤ), (7 : ℤ), by decide⟩
private theorem exists_327 :
    ∃ a b : ℕ, ∃ c d : ℤ, (327 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 0, (10 : ℤ), (2 : ℤ), by decide⟩
private theorem exists_328 :
    ∃ a b : ℕ, ∃ c d : ℤ, (328 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 0, (-6 : ℤ), (-9 : ℤ), by decide⟩
private theorem exists_329 :
    ∃ a b : ℕ, ∃ c d : ℤ, (329 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 1, (-8 : ℤ), (6 : ℤ), by decide⟩
private theorem exists_330 :
    ∃ a b : ℕ, ∃ c d : ℤ, (330 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 1, (-4 : ℤ), (9 : ℤ), by decide⟩
private theorem exists_331 :
    ∃ a b : ℕ, ∃ c d : ℤ, (331 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 0, (-10 : ℤ), (-4 : ℤ), by decide⟩
private theorem exists_332 :
    ∃ a b : ℕ, ∃ c d : ℤ, (332 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 0, (-5 : ℤ), (9 : ℤ), by decide⟩
private theorem exists_333 :
    ∃ a b : ℕ, ∃ c d : ℤ, (333 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 0, (4 : ℤ), (-10 : ℤ), by decide⟩
private theorem exists_334 :
    ∃ a b : ℕ, ∃ c d : ℤ, (334 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 0, (8 : ℤ), (-7 : ℤ), by decide⟩
private theorem exists_335 :
    ∃ a b : ℕ, ∃ c d : ℤ, (335 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 0, (2 : ℤ), (10 : ℤ), by decide⟩
private theorem exists_336 :
    ∃ a b : ℕ, ∃ c d : ℤ, (336 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 1, (-10 : ℤ), (-3 : ℤ), by decide⟩
private theorem exists_337 :
    ∃ a b : ℕ, ∃ c d : ℤ, (337 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨1, 0, (8 : ℤ), (-7 : ℤ), by decide⟩
private theorem exists_338 :
    ∃ a b : ℕ, ∃ c d : ℤ, (338 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 0, (9 : ℤ), (5 : ℤ), by decide⟩
private theorem exists_339 :
    ∃ a b : ℕ, ∃ c d : ℤ, (339 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨1, 1, (-9 : ℤ), (1 : ℤ), by decide⟩
private theorem exists_340 :
    ∃ a b : ℕ, ∃ c d : ℤ, (340 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 0, (6 : ℤ), (-9 : ℤ), by decide⟩
private theorem exists_341 :
    ∃ a b : ℕ, ∃ c d : ℤ, (341 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 1, (-7 : ℤ), (-8 : ℤ), by decide⟩
private theorem exists_342 :
    ∃ a b : ℕ, ∃ c d : ℤ, (342 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 0, (0 : ℤ), (-11 : ℤ), by decide⟩
private theorem exists_343 :
    ∃ a b : ℕ, ∃ c d : ℤ, (343 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 1, (10 : ℤ), (-2 : ℤ), by decide⟩
private theorem exists_344 :
    ∃ a b : ℕ, ∃ c d : ℤ, (344 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 0, (-1 : ℤ), (-11 : ℤ), by decide⟩
private theorem exists_345 :
    ∃ a b : ℕ, ∃ c d : ℤ, (345 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 0, (-3 : ℤ), (10 : ℤ), by decide⟩
private theorem exists_346 :
    ∃ a b : ℕ, ∃ c d : ℤ, (346 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 0, (-8 : ℤ), (7 : ℤ), by decide⟩
private theorem exists_347 :
    ∃ a b : ℕ, ∃ c d : ℤ, (347 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 0, (-10 : ℤ), (4 : ℤ), by decide⟩
private theorem exists_348 :
    ∃ a b : ℕ, ∃ c d : ℤ, (348 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 1, (-10 : ℤ), (3 : ℤ), by decide⟩
private theorem exists_349 :
    ∃ a b : ℕ, ∃ c d : ℤ, (349 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 0, (-7 : ℤ), (8 : ℤ), by decide⟩
private theorem exists_350 :
    ∃ a b : ℕ, ∃ c d : ℤ, (350 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨1, 0, (-10 : ℤ), (4 : ℤ), by decide⟩
private theorem exists_351 :
    ∃ a b : ℕ, ∃ c d : ℤ, (351 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 0, (-5 : ℤ), (-10 : ℤ), by decide⟩
private theorem exists_352 :
    ∃ a b : ℕ, ∃ c d : ℤ, (352 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 0, (-2 : ℤ), (-11 : ℤ), by decide⟩
private theorem exists_353 :
    ∃ a b : ℕ, ∃ c d : ℤ, (353 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 0, (-11 : ℤ), (0 : ℤ), by decide⟩
private theorem exists_354 :
    ∃ a b : ℕ, ∃ c d : ℤ, (354 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 0, (-11 : ℤ), (-1 : ℤ), by decide⟩
private theorem exists_355 :
    ∃ a b : ℕ, ∃ c d : ℤ, (355 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 0, (-9 : ℤ), (6 : ℤ), by decide⟩
private theorem exists_356 :
    ∃ a b : ℕ, ∃ c d : ℤ, (356 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 0, (-10 : ℤ), (-5 : ℤ), by decide⟩
private theorem exists_357 :
    ∃ a b : ℕ, ∃ c d : ℤ, (357 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 1, (4 : ℤ), (-10 : ℤ), by decide⟩
private theorem exists_358 :
    ∃ a b : ℕ, ∃ c d : ℤ, (358 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 0, (-11 : ℤ), (1 : ℤ), by decide⟩
private theorem exists_359 :
    ∃ a b : ℕ, ∃ c d : ℤ, (359 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 1, (2 : ℤ), (10 : ℤ), by decide⟩
private theorem exists_360 :
    ∃ a b : ℕ, ∃ c d : ℤ, (360 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨1, 1, (-7 : ℤ), (6 : ℤ), by decide⟩
private theorem exists_361 :
    ∃ a b : ℕ, ∃ c d : ℤ, (361 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 0, (-11 : ℤ), (-2 : ℤ), by decide⟩
private theorem exists_362 :
    ∃ a b : ℕ, ∃ c d : ℤ, (362 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 0, (8 : ℤ), (7 : ℤ), by decide⟩
private theorem exists_363 :
    ∃ a b : ℕ, ∃ c d : ℤ, (363 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 0, (7 : ℤ), (8 : ℤ), by decide⟩
private theorem exists_364 :
    ∃ a b : ℕ, ∃ c d : ℤ, (364 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 0, (-6 : ℤ), (9 : ℤ), by decide⟩
private theorem exists_365 :
    ∃ a b : ℕ, ∃ c d : ℤ, (365 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 0, (-4 : ℤ), (10 : ℤ), by decide⟩
private theorem exists_366 :
    ∃ a b : ℕ, ∃ c d : ℤ, (366 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 0, (-7 : ℤ), (-9 : ℤ), by decide⟩
private theorem exists_367 :
    ∃ a b : ℕ, ∃ c d : ℤ, (367 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 0, (10 : ℤ), (4 : ℤ), by decide⟩
private theorem exists_368 :
    ∃ a b : ℕ, ∃ c d : ℤ, (368 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 0, (-9 : ℤ), (-7 : ℤ), by decide⟩
private theorem exists_369 :
    ∃ a b : ℕ, ∃ c d : ℤ, (369 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 0, (-11 : ℤ), (2 : ℤ), by decide⟩
private theorem exists_370 :
    ∃ a b : ℕ, ∃ c d : ℤ, (370 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 1, (-8 : ℤ), (7 : ℤ), by decide⟩
private theorem exists_371 :
    ∃ a b : ℕ, ∃ c d : ℤ, (371 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 1, (-10 : ℤ), (4 : ℤ), by decide⟩
private theorem exists_372 :
    ∃ a b : ℕ, ∃ c d : ℤ, (372 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 0, (3 : ℤ), (-11 : ℤ), by decide⟩
private theorem exists_373 :
    ∃ a b : ℕ, ∃ c d : ℤ, (373 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 0, (4 : ℤ), (10 : ℤ), by decide⟩
private theorem exists_374 :
    ∃ a b : ℕ, ∃ c d : ℤ, (374 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 0, (-11 : ℤ), (-3 : ℤ), by decide⟩
private theorem exists_375 :
    ∃ a b : ℕ, ∃ c d : ℤ, (375 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 0, (11 : ℤ), (0 : ℤ), by decide⟩
private theorem exists_376 :
    ∃ a b : ℕ, ∃ c d : ℤ, (376 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 0, (-10 : ℤ), (5 : ℤ), by decide⟩
private theorem exists_377 :
    ∃ a b : ℕ, ∃ c d : ℤ, (377 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 0, (8 : ℤ), (-8 : ℤ), by decide⟩
private theorem exists_378 :
    ∃ a b : ℕ, ∃ c d : ℤ, (378 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 1, (-11 : ℤ), (-1 : ℤ), by decide⟩
private theorem exists_379 :
    ∃ a b : ℕ, ∃ c d : ℤ, (379 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 1, (-9 : ℤ), (6 : ℤ), by decide⟩
private theorem exists_380 :
    ∃ a b : ℕ, ∃ c d : ℤ, (380 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 0, (7 : ℤ), (-9 : ℤ), by decide⟩
private theorem exists_381 :
    ∃ a b : ℕ, ∃ c d : ℤ, (381 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨2, 0, (-7 : ℤ), (-9 : ℤ), by decide⟩
private theorem exists_382 :
    ∃ a b : ℕ, ∃ c d : ℤ, (382 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 1, (-11 : ℤ), (1 : ℤ), by decide⟩
private theorem exists_383 :
    ∃ a b : ℕ, ∃ c d : ℤ, (383 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 0, (-6 : ℤ), (-10 : ℤ), by decide⟩
private theorem exists_384 :
    ∃ a b : ℕ, ∃ c d : ℤ, (384 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨1, 1, (1 : ℤ), (-10 : ℤ), by decide⟩
private theorem exists_385 :
    ∃ a b : ℕ, ∃ c d : ℤ, (385 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 1, (-11 : ℤ), (-2 : ℤ), by decide⟩
private theorem exists_386 :
    ∃ a b : ℕ, ∃ c d : ℤ, (386 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 0, (-11 : ℤ), (3 : ℤ), by decide⟩
private theorem exists_387 :
    ∃ a b : ℕ, ∃ c d : ℤ, (387 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 0, (-10 : ℤ), (-6 : ℤ), by decide⟩
private theorem exists_388 :
    ∃ a b : ℕ, ∃ c d : ℤ, (388 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 0, (-1 : ℤ), (11 : ℤ), by decide⟩
private theorem exists_389 :
    ∃ a b : ℕ, ∃ c d : ℤ, (389 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 1, (-4 : ℤ), (10 : ℤ), by decide⟩
private theorem exists_390 :
    ∃ a b : ℕ, ∃ c d : ℤ, (390 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 0, (1 : ℤ), (11 : ℤ), by decide⟩
private theorem exists_391 :
    ∃ a b : ℕ, ∃ c d : ℤ, (391 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 0, (-5 : ℤ), (10 : ℤ), by decide⟩
private theorem exists_392 :
    ∃ a b : ℕ, ∃ c d : ℤ, (392 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 1, (-9 : ℤ), (-7 : ℤ), by decide⟩
private theorem exists_393 :
    ∃ a b : ℕ, ∃ c d : ℤ, (393 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 0, (-11 : ℤ), (-4 : ℤ), by decide⟩
private theorem exists_394 :
    ∃ a b : ℕ, ∃ c d : ℤ, (394 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 0, (4 : ℤ), (-11 : ℤ), by decide⟩
private theorem exists_395 :
    ∃ a b : ℕ, ∃ c d : ℤ, (395 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 0, (6 : ℤ), (-10 : ℤ), by decide⟩
private theorem exists_396 :
    ∃ a b : ℕ, ∃ c d : ℤ, (396 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 0, (-9 : ℤ), (7 : ℤ), by decide⟩
private theorem exists_397 :
    ∃ a b : ℕ, ∃ c d : ℤ, (397 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 1, (4 : ℤ), (10 : ℤ), by decide⟩
private theorem exists_398 :
    ∃ a b : ℕ, ∃ c d : ℤ, (398 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 1, (-11 : ℤ), (-3 : ℤ), by decide⟩
private theorem exists_399 :
    ∃ a b : ℕ, ∃ c d : ℤ, (399 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 1, (11 : ℤ), (0 : ℤ), by decide⟩
private theorem exists_400 :
    ∃ a b : ℕ, ∃ c d : ℤ, (400 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 0, (2 : ℤ), (11 : ℤ), by decide⟩
private theorem exists_401 :
    ∃ a b : ℕ, ∃ c d : ℤ, (401 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 0, (5 : ℤ), (10 : ℤ), by decide⟩
private theorem exists_402 :
    ∃ a b : ℕ, ∃ c d : ℤ, (402 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 0, (-7 : ℤ), (9 : ℤ), by decide⟩
private theorem exists_403 :
    ∃ a b : ℕ, ∃ c d : ℤ, (403 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨1, 0, (2 : ℤ), (11 : ℤ), by decide⟩
private theorem exists_404 :
    ∃ a b : ℕ, ∃ c d : ℤ, (404 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 1, (7 : ℤ), (-9 : ℤ), by decide⟩
private theorem exists_405 :
    ∃ a b : ℕ, ∃ c d : ℤ, (405 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨1, 0, (-7 : ℤ), (9 : ℤ), by decide⟩
private theorem exists_406 :
    ∃ a b : ℕ, ∃ c d : ℤ, (406 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨1, 1, (-10 : ℤ), (2 : ℤ), by decide⟩
private theorem exists_407 :
    ∃ a b : ℕ, ∃ c d : ℤ, (407 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 0, (10 : ℤ), (-6 : ℤ), by decide⟩
private theorem exists_408 :
    ∃ a b : ℕ, ∃ c d : ℤ, (408 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 0, (11 : ℤ), (3 : ℤ), by decide⟩
private theorem exists_409 :
    ∃ a b : ℕ, ∃ c d : ℤ, (409 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 0, (-11 : ℤ), (4 : ℤ), by decide⟩
private theorem exists_410 :
    ∃ a b : ℕ, ∃ c d : ℤ, (410 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 0, (-8 : ℤ), (-9 : ℤ), by decide⟩
private theorem exists_411 :
    ∃ a b : ℕ, ∃ c d : ℤ, (411 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 0, (-10 : ℤ), (6 : ℤ), by decide⟩
private theorem exists_412 :
    ∃ a b : ℕ, ∃ c d : ℤ, (412 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 0, (-5 : ℤ), (-11 : ℤ), by decide⟩
private theorem exists_413 :
    ∃ a b : ℕ, ∃ c d : ℤ, (413 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 0, (1 : ℤ), (-12 : ℤ), by decide⟩
private theorem exists_414 :
    ∃ a b : ℕ, ∃ c d : ℤ, (414 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 0, (9 : ℤ), (7 : ℤ), by decide⟩
private theorem exists_415 :
    ∃ a b : ℕ, ∃ c d : ℤ, (415 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 0, (11 : ℤ), (-4 : ℤ), by decide⟩
private theorem exists_416 :
    ∃ a b : ℕ, ∃ c d : ℤ, (416 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 0, (3 : ℤ), (11 : ℤ), by decide⟩
private theorem exists_417 :
    ∃ a b : ℕ, ∃ c d : ℤ, (417 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 1, (-11 : ℤ), (-4 : ℤ), by decide⟩
private theorem exists_418 :
    ∃ a b : ℕ, ∃ c d : ℤ, (418 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 0, (-11 : ℤ), (-5 : ℤ), by decide⟩
private theorem exists_419 :
    ∃ a b : ℕ, ∃ c d : ℤ, (419 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 0, (-2 : ℤ), (-12 : ℤ), by decide⟩
private theorem exists_420 :
    ∃ a b : ℕ, ∃ c d : ℤ, (420 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 1, (-9 : ℤ), (7 : ℤ), by decide⟩
private theorem exists_421 :
    ∃ a b : ℕ, ∃ c d : ℤ, (421 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 0, (-12 : ℤ), (0 : ℤ), by decide⟩
private theorem exists_422 :
    ∃ a b : ℕ, ∃ c d : ℤ, (422 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 0, (-12 : ℤ), (-1 : ℤ), by decide⟩
private theorem exists_423 :
    ∃ a b : ℕ, ∃ c d : ℤ, (423 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 0, (-6 : ℤ), (10 : ℤ), by decide⟩
private theorem exists_424 :
    ∃ a b : ℕ, ∃ c d : ℤ, (424 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 0, (-10 : ℤ), (-7 : ℤ), by decide⟩
private theorem exists_425 :
    ∃ a b : ℕ, ∃ c d : ℤ, (425 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 1, (5 : ℤ), (10 : ℤ), by decide⟩
private theorem exists_426 :
    ∃ a b : ℕ, ∃ c d : ℤ, (426 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 0, (-12 : ℤ), (1 : ℤ), by decide⟩
private theorem exists_427 :
    ∃ a b : ℕ, ∃ c d : ℤ, (427 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨1, 0, (-10 : ℤ), (-7 : ℤ), by decide⟩
private theorem exists_428 :
    ∃ a b : ℕ, ∃ c d : ℤ, (428 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨2, 0, (1 : ℤ), (-12 : ℤ), by decide⟩
private theorem exists_429 :
    ∃ a b : ℕ, ∃ c d : ℤ, (429 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 0, (-12 : ℤ), (-2 : ℤ), by decide⟩
private theorem exists_430 :
    ∃ a b : ℕ, ∃ c d : ℤ, (430 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 0, (-4 : ℤ), (11 : ℤ), by decide⟩
private theorem exists_431 :
    ∃ a b : ℕ, ∃ c d : ℤ, (431 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 0, (10 : ℤ), (6 : ℤ), by decide⟩
private theorem exists_432 :
    ∃ a b : ℕ, ∃ c d : ℤ, (432 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 1, (11 : ℤ), (3 : ℤ), by decide⟩
private theorem exists_433 :
    ∃ a b : ℕ, ∃ c d : ℤ, (433 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 0, (-3 : ℤ), (-12 : ℤ), by decide⟩
private theorem exists_434 :
    ∃ a b : ℕ, ∃ c d : ℤ, (434 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 1, (-8 : ℤ), (-9 : ℤ), by decide⟩
private theorem exists_435 :
    ∃ a b : ℕ, ∃ c d : ℤ, (435 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 0, (6 : ℤ), (10 : ℤ), by decide⟩
private theorem exists_436 :
    ∃ a b : ℕ, ∃ c d : ℤ, (436 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 1, (-5 : ℤ), (-11 : ℤ), by decide⟩
private theorem exists_437 :
    ∃ a b : ℕ, ∃ c d : ℤ, (437 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 0, (-12 : ℤ), (2 : ℤ), by decide⟩
private theorem exists_438 :
    ∃ a b : ℕ, ∃ c d : ℤ, (438 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 0, (-11 : ℤ), (5 : ℤ), by decide⟩
private theorem exists_439 :
    ∃ a b : ℕ, ∃ c d : ℤ, (439 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 0, (3 : ℤ), (-12 : ℤ), by decide⟩
private theorem exists_440 :
    ∃ a b : ℕ, ∃ c d : ℤ, (440 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 0, (11 : ℤ), (-5 : ℤ), by decide⟩
private theorem exists_441 :
    ∃ a b : ℕ, ∃ c d : ℤ, (441 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨1, 0, (-11 : ℤ), (5 : ℤ), by decide⟩
private theorem exists_442 :
    ∃ a b : ℕ, ∃ c d : ℤ, (442 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 0, (-12 : ℤ), (-3 : ℤ), by decide⟩
private theorem exists_443 :
    ∃ a b : ℕ, ∃ c d : ℤ, (443 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 0, (-9 : ℤ), (8 : ℤ), by decide⟩
private theorem exists_444 :
    ∃ a b : ℕ, ∃ c d : ℤ, (444 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 0, (-6 : ℤ), (-11 : ℤ), by decide⟩
private theorem exists_445 :
    ∃ a b : ℕ, ∃ c d : ℤ, (445 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 0, (12 : ℤ), (0 : ℤ), by decide⟩
private theorem exists_446 :
    ∃ a b : ℕ, ∃ c d : ℤ, (446 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 0, (-8 : ℤ), (9 : ℤ), by decide⟩
private theorem exists_447 :
    ∃ a b : ℕ, ∃ c d : ℤ, (447 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 1, (-6 : ℤ), (10 : ℤ), by decide⟩
private theorem exists_448 :
    ∃ a b : ℕ, ∃ c d : ℤ, (448 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 1, (-10 : ℤ), (-7 : ℤ), by decide⟩
private theorem exists_449 :
    ∃ a b : ℕ, ∃ c d : ℤ, (449 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 0, (-11 : ℤ), (-6 : ℤ), by decide⟩
private theorem exists_450 :
    ∃ a b : ℕ, ∃ c d : ℤ, (450 : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  refine ⟨0, 0, (12 : ℤ), (1 : ℤ), by decide⟩

private theorem exists_block_301_320 (n : ℕ) (hlo : 301 ≤ n) (hhi : n ≤ 320) (hpos : 0 < n) :
    ∃ a b : ℕ, ∃ c d : ℤ, (n : ℤ) = ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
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
    ∃ a b : ℕ, ∃ c d : ℤ, (n : ℤ) = ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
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
    ∃ a b : ℕ, ∃ c d : ℤ, (n : ℤ) = ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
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
    ∃ a b : ℕ, ∃ c d : ℤ, (n : ℤ) = ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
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
    ∃ a b : ℕ, ∃ c d : ℤ, (n : ℤ) = ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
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
    ∃ a b : ℕ, ∃ c d : ℤ, (n : ℤ) = ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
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
    ∃ a b : ℕ, ∃ c d : ℤ, (n : ℤ) = ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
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
    ∃ a b : ℕ, ∃ c d : ℤ, (n : ℤ) = ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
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
    ∃ a b : ℕ, ∃ c d : ℤ, (n : ℤ) = ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2) := by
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
    ∃ a b : ℕ, ∃ c d : ℤ, (n : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2)

def H2 : Prop :=
  ∀ n : ℕ, 450 < n → 0 < n →
    ∃ a b : ℕ, ∃ c d : ℤ, (n : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2)

theorem H1_holds : H1 := by
  intro n hn hN hpos
  exact exists_of_range n hn hN hpos

theorem main : H1 → H2 → OMA.R_oeis_a308662_R1.H2 := by
  intro h1 h2 n hn hpos
  rcases Nat.lt_or_ge 450 n with h | h
  · exact h2 n h hpos
  · exact h1 n hn h hpos

end OMA.R_oeis_a308662_R1_H2_R1

