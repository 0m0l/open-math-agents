import OMAReductions.R_oeis_a262956_R1
import Mathlib

/-
  Every n with 300 < n ≤ 450 is, or is one less than, a sum of a fourth power, a
  square and a positive triangular number. The leftover is the same claim for every n > 450.
-/

namespace OMA.R_oeis_a262956_R1_H2_R1

private theorem exists_301 :
    ∃ x w y : ℕ, 0 < y ∧ (301 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      301 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨0, 1, 24, by decide, Or.inl (by decide)⟩
private theorem exists_302 :
    ∃ x w y : ℕ, 0 < y ∧ (302 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      302 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨0, 7, 22, by decide, Or.inl (by decide)⟩
private theorem exists_303 :
    ∃ x w y : ℕ, 0 < y ∧ (303 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      303 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨0, 15, 12, by decide, Or.inl (by decide)⟩
private theorem exists_304 :
    ∃ x w y : ℕ, 0 < y ∧ (304 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      304 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨0, 2, 24, by decide, Or.inl (by decide)⟩
private theorem exists_305 :
    ∃ x w y : ℕ, 0 < y ∧ (305 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      305 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨0, 13, 16, by decide, Or.inl (by decide)⟩
private theorem exists_306 :
    ∃ x w y : ℕ, 0 < y ∧ (306 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      306 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨1, 13, 16, by decide, Or.inl (by decide)⟩
private theorem exists_307 :
    ∃ x w y : ℕ, 0 < y ∧ (307 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      307 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨2, 9, 20, by decide, Or.inl (by decide)⟩
private theorem exists_308 :
    ∃ x w y : ℕ, 0 < y ∧ (308 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      308 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨2, 4, 23, by decide, Or.inl (by decide)⟩
private theorem exists_309 :
    ∃ x w y : ℕ, 0 < y ∧ (309 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      309 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨0, 3, 24, by decide, Or.inl (by decide)⟩
private theorem exists_310 :
    ∃ x w y : ℕ, 0 < y ∧ (310 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      310 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨0, 10, 20, by decide, Or.inl (by decide)⟩
private theorem exists_311 :
    ∃ x w y : ℕ, 0 < y ∧ (311 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      311 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨0, 11, 19, by decide, Or.inl (by decide)⟩
private theorem exists_312 :
    ∃ x w y : ℕ, 0 < y ∧ (312 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      312 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨0, 6, 23, by decide, Or.inl (by decide)⟩
private theorem exists_313 :
    ∃ x w y : ℕ, 0 < y ∧ (313 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      313 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨1, 6, 23, by decide, Or.inl (by decide)⟩
private theorem exists_314 :
    ∃ x w y : ℕ, 0 < y ∧ (314 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      314 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨0, 12, 18, by decide, Or.inr (by decide)⟩
private theorem exists_315 :
    ∃ x w y : ℕ, 0 < y ∧ (315 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      315 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨0, 12, 18, by decide, Or.inl (by decide)⟩
private theorem exists_316 :
    ∃ x w y : ℕ, 0 < y ∧ (316 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      316 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨0, 4, 24, by decide, Or.inl (by decide)⟩
private theorem exists_317 :
    ∃ x w y : ℕ, 0 < y ∧ (317 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      317 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨0, 8, 22, by decide, Or.inl (by decide)⟩
private theorem exists_318 :
    ∃ x w y : ℕ, 0 < y ∧ (318 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      318 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨1, 8, 22, by decide, Or.inl (by decide)⟩
private theorem exists_319 :
    ∃ x w y : ℕ, 0 < y ∧ (319 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      319 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨2, 15, 12, by decide, Or.inl (by decide)⟩
private theorem exists_320 :
    ∃ x w y : ℕ, 0 < y ∧ (320 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      320 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨2, 2, 24, by decide, Or.inl (by decide)⟩
private theorem exists_321 :
    ∃ x w y : ℕ, 0 < y ∧ (321 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      321 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨2, 13, 16, by decide, Or.inl (by decide)⟩
private theorem exists_322 :
    ∃ x w y : ℕ, 0 < y ∧ (322 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      322 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨0, 13, 17, by decide, Or.inl (by decide)⟩
private theorem exists_323 :
    ∃ x w y : ℕ, 0 < y ∧ (323 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      323 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨1, 13, 17, by decide, Or.inl (by decide)⟩
private theorem exists_324 :
    ∃ x w y : ℕ, 0 < y ∧ (324 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      324 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨0, 0, 25, by decide, Or.inr (by decide)⟩
private theorem exists_325 :
    ∃ x w y : ℕ, 0 < y ∧ (325 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      325 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨0, 0, 25, by decide, Or.inl (by decide)⟩
private theorem exists_326 :
    ∃ x w y : ℕ, 0 < y ∧ (326 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      326 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨0, 1, 25, by decide, Or.inl (by decide)⟩
private theorem exists_327 :
    ∃ x w y : ℕ, 0 < y ∧ (327 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      327 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨0, 18, 2, by decide, Or.inl (by decide)⟩
private theorem exists_328 :
    ∃ x w y : ℕ, 0 < y ∧ (328 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      328 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨1, 18, 2, by decide, Or.inl (by decide)⟩
private theorem exists_329 :
    ∃ x w y : ℕ, 0 < y ∧ (329 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      329 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨0, 2, 25, by decide, Or.inl (by decide)⟩
private theorem exists_330 :
    ∃ x w y : ℕ, 0 < y ∧ (330 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      330 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨0, 15, 14, by decide, Or.inl (by decide)⟩
private theorem exists_331 :
    ∃ x w y : ℕ, 0 < y ∧ (331 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      331 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨0, 10, 21, by decide, Or.inl (by decide)⟩
private theorem exists_332 :
    ∃ x w y : ℕ, 0 < y ∧ (332 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      332 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨0, 14, 16, by decide, Or.inl (by decide)⟩
private theorem exists_333 :
    ∃ x w y : ℕ, 0 < y ∧ (333 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      333 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨1, 14, 16, by decide, Or.inl (by decide)⟩
private theorem exists_334 :
    ∃ x w y : ℕ, 0 < y ∧ (334 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      334 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨0, 3, 25, by decide, Or.inl (by decide)⟩
private theorem exists_335 :
    ∃ x w y : ℕ, 0 < y ∧ (335 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      335 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨1, 3, 25, by decide, Or.inl (by decide)⟩
private theorem exists_336 :
    ∃ x w y : ℕ, 0 < y ∧ (336 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      336 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨0, 6, 24, by decide, Or.inl (by decide)⟩
private theorem exists_337 :
    ∃ x w y : ℕ, 0 < y ∧ (337 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      337 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨1, 6, 24, by decide, Or.inl (by decide)⟩
private theorem exists_338 :
    ∃ x w y : ℕ, 0 < y ∧ (338 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      338 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨2, 13, 17, by decide, Or.inl (by decide)⟩
private theorem exists_339 :
    ∃ x w y : ℕ, 0 < y ∧ (339 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      339 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨0, 18, 5, by decide, Or.inl (by decide)⟩
private theorem exists_340 :
    ∃ x w y : ℕ, 0 < y ∧ (340 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      340 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨0, 8, 23, by decide, Or.inl (by decide)⟩
private theorem exists_341 :
    ∃ x w y : ℕ, 0 < y ∧ (341 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      341 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨0, 4, 25, by decide, Or.inl (by decide)⟩
private theorem exists_342 :
    ∃ x w y : ℕ, 0 < y ∧ (342 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      342 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨1, 4, 25, by decide, Or.inl (by decide)⟩
private theorem exists_343 :
    ∃ x w y : ℕ, 0 < y ∧ (343 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      343 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨2, 18, 2, by decide, Or.inl (by decide)⟩
private theorem exists_344 :
    ∃ x w y : ℕ, 0 < y ∧ (344 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      344 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨0, 17, 10, by decide, Or.inl (by decide)⟩
private theorem exists_345 :
    ∃ x w y : ℕ, 0 < y ∧ (345 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      345 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨0, 15, 15, by decide, Or.inl (by decide)⟩
private theorem exists_346 :
    ∃ x w y : ℕ, 0 < y ∧ (346 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      346 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨1, 15, 15, by decide, Or.inl (by decide)⟩
private theorem exists_347 :
    ∃ x w y : ℕ, 0 < y ∧ (347 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      347 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨0, 16, 13, by decide, Or.inl (by decide)⟩
private theorem exists_348 :
    ∃ x w y : ℕ, 0 < y ∧ (348 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      348 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨1, 16, 13, by decide, Or.inl (by decide)⟩
private theorem exists_349 :
    ∃ x w y : ℕ, 0 < y ∧ (349 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      349 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨0, 7, 24, by decide, Or.inl (by decide)⟩
private theorem exists_350 :
    ∃ x w y : ℕ, 0 < y ∧ (350 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      350 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨0, 5, 25, by decide, Or.inl (by decide)⟩
private theorem exists_351 :
    ∃ x w y : ℕ, 0 < y ∧ (351 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      351 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨0, 0, 26, by decide, Or.inl (by decide)⟩
private theorem exists_352 :
    ∃ x w y : ℕ, 0 < y ∧ (352 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      352 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨0, 1, 26, by decide, Or.inl (by decide)⟩
private theorem exists_353 :
    ∃ x w y : ℕ, 0 < y ∧ (353 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      353 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨0, 10, 22, by decide, Or.inl (by decide)⟩
private theorem exists_354 :
    ∃ x w y : ℕ, 0 < y ∧ (354 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      354 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨0, 12, 20, by decide, Or.inl (by decide)⟩
private theorem exists_355 :
    ∃ x w y : ℕ, 0 < y ∧ (355 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      355 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨0, 2, 26, by decide, Or.inl (by decide)⟩
private theorem exists_356 :
    ∃ x w y : ℕ, 0 < y ∧ (356 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      356 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨1, 2, 26, by decide, Or.inl (by decide)⟩
private theorem exists_357 :
    ∃ x w y : ℕ, 0 < y ∧ (357 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      357 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨0, 9, 23, by decide, Or.inl (by decide)⟩
private theorem exists_358 :
    ∃ x w y : ℕ, 0 < y ∧ (358 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      358 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨1, 9, 23, by decide, Or.inl (by decide)⟩
private theorem exists_359 :
    ∃ x w y : ℕ, 0 < y ∧ (359 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      359 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨0, 13, 19, by decide, Or.inl (by decide)⟩
private theorem exists_360 :
    ∃ x w y : ℕ, 0 < y ∧ (360 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      360 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨0, 3, 26, by decide, Or.inl (by decide)⟩
private theorem exists_361 :
    ∃ x w y : ℕ, 0 < y ∧ (361 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      361 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨0, 6, 25, by decide, Or.inl (by decide)⟩
private theorem exists_362 :
    ∃ x w y : ℕ, 0 < y ∧ (362 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      362 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨0, 19, 1, by decide, Or.inl (by decide)⟩
private theorem exists_363 :
    ∃ x w y : ℕ, 0 < y ∧ (363 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      363 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨1, 19, 1, by decide, Or.inl (by decide)⟩
private theorem exists_364 :
    ∃ x w y : ℕ, 0 < y ∧ (364 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      364 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨0, 8, 24, by decide, Or.inl (by decide)⟩
private theorem exists_365 :
    ∃ x w y : ℕ, 0 < y ∧ (365 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      365 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨1, 8, 24, by decide, Or.inl (by decide)⟩
private theorem exists_366 :
    ∃ x w y : ℕ, 0 < y ∧ (366 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      366 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨2, 5, 25, by decide, Or.inl (by decide)⟩
private theorem exists_367 :
    ∃ x w y : ℕ, 0 < y ∧ (367 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      367 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨0, 4, 26, by decide, Or.inl (by decide)⟩
private theorem exists_368 :
    ∃ x w y : ℕ, 0 < y ∧ (368 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      368 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨1, 4, 26, by decide, Or.inl (by decide)⟩
private theorem exists_369 :
    ∃ x w y : ℕ, 0 < y ∧ (369 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      369 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨0, 18, 9, by decide, Or.inl (by decide)⟩
private theorem exists_370 :
    ∃ x w y : ℕ, 0 < y ∧ (370 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      370 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨1, 18, 9, by decide, Or.inl (by decide)⟩
private theorem exists_371 :
    ∃ x w y : ℕ, 0 < y ∧ (371 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      371 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨0, 19, 4, by decide, Or.inl (by decide)⟩
private theorem exists_372 :
    ∃ x w y : ℕ, 0 < y ∧ (372 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      372 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨1, 19, 4, by decide, Or.inl (by decide)⟩
private theorem exists_373 :
    ∃ x w y : ℕ, 0 < y ∧ (373 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      373 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨2, 9, 23, by decide, Or.inl (by decide)⟩
private theorem exists_374 :
    ∃ x w y : ℕ, 0 < y ∧ (374 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      374 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨0, 7, 25, by decide, Or.inl (by decide)⟩
private theorem exists_375 :
    ∃ x w y : ℕ, 0 < y ∧ (375 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      375 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨0, 12, 21, by decide, Or.inl (by decide)⟩
private theorem exists_376 :
    ∃ x w y : ℕ, 0 < y ∧ (376 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      376 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨0, 5, 26, by decide, Or.inl (by decide)⟩
private theorem exists_377 :
    ∃ x w y : ℕ, 0 < y ∧ (377 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      377 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨1, 5, 26, by decide, Or.inl (by decide)⟩
private theorem exists_378 :
    ∃ x w y : ℕ, 0 < y ∧ (378 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      378 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨0, 0, 27, by decide, Or.inl (by decide)⟩
private theorem exists_379 :
    ∃ x w y : ℕ, 0 < y ∧ (379 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      379 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨0, 1, 27, by decide, Or.inl (by decide)⟩
private theorem exists_380 :
    ∃ x w y : ℕ, 0 < y ∧ (380 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      380 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨0, 17, 13, by decide, Or.inl (by decide)⟩
private theorem exists_381 :
    ∃ x w y : ℕ, 0 < y ∧ (381 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      381 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨0, 9, 24, by decide, Or.inl (by decide)⟩
private theorem exists_382 :
    ∃ x w y : ℕ, 0 < y ∧ (382 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      382 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨0, 2, 27, by decide, Or.inl (by decide)⟩
private theorem exists_383 :
    ∃ x w y : ℕ, 0 < y ∧ (383 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      383 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨1, 2, 27, by decide, Or.inl (by decide)⟩
private theorem exists_384 :
    ∃ x w y : ℕ, 0 < y ∧ (384 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      384 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨3, 15, 12, by decide, Or.inl (by decide)⟩
private theorem exists_385 :
    ∃ x w y : ℕ, 0 < y ∧ (385 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      385 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨2, 18, 9, by decide, Or.inl (by decide)⟩
private theorem exists_386 :
    ∃ x w y : ℕ, 0 < y ∧ (386 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      386 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨0, 14, 19, by decide, Or.inl (by decide)⟩
private theorem exists_387 :
    ∃ x w y : ℕ, 0 < y ∧ (387 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      387 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨0, 3, 27, by decide, Or.inl (by decide)⟩
private theorem exists_388 :
    ∃ x w y : ℕ, 0 < y ∧ (388 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      388 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨1, 3, 27, by decide, Or.inl (by decide)⟩
private theorem exists_389 :
    ∃ x w y : ℕ, 0 < y ∧ (389 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      389 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨0, 8, 25, by decide, Or.inl (by decide)⟩
private theorem exists_390 :
    ∃ x w y : ℕ, 0 < y ∧ (390 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      390 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨0, 18, 11, by decide, Or.inl (by decide)⟩
private theorem exists_391 :
    ∃ x w y : ℕ, 0 < y ∧ (391 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      391 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨1, 18, 11, by decide, Or.inl (by decide)⟩
private theorem exists_392 :
    ∃ x w y : ℕ, 0 < y ∧ (392 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      392 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨0, 16, 16, by decide, Or.inl (by decide)⟩
private theorem exists_393 :
    ∃ x w y : ℕ, 0 < y ∧ (393 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      393 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨1, 16, 16, by decide, Or.inl (by decide)⟩
private theorem exists_394 :
    ∃ x w y : ℕ, 0 < y ∧ (394 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      394 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨0, 4, 27, by decide, Or.inl (by decide)⟩
private theorem exists_395 :
    ∃ x w y : ℕ, 0 < y ∧ (395 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      395 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨1, 4, 27, by decide, Or.inl (by decide)⟩
private theorem exists_396 :
    ∃ x w y : ℕ, 0 < y ∧ (396 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      396 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨0, 15, 18, by decide, Or.inl (by decide)⟩
private theorem exists_397 :
    ∃ x w y : ℕ, 0 < y ∧ (397 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      397 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨0, 11, 23, by decide, Or.inl (by decide)⟩
private theorem exists_398 :
    ∃ x w y : ℕ, 0 < y ∧ (398 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      398 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨1, 11, 23, by decide, Or.inl (by decide)⟩
private theorem exists_399 :
    ∃ x w y : ℕ, 0 < y ∧ (399 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      399 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨0, 7, 26, by decide, Or.inr (by decide)⟩
private theorem exists_400 :
    ∃ x w y : ℕ, 0 < y ∧ (400 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      400 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨0, 7, 26, by decide, Or.inl (by decide)⟩
private theorem exists_401 :
    ∃ x w y : ℕ, 0 < y ∧ (401 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      401 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨0, 20, 1, by decide, Or.inl (by decide)⟩
private theorem exists_402 :
    ∃ x w y : ℕ, 0 < y ∧ (402 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      402 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨0, 18, 12, by decide, Or.inl (by decide)⟩
private theorem exists_403 :
    ∃ x w y : ℕ, 0 < y ∧ (403 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      403 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨0, 5, 27, by decide, Or.inl (by decide)⟩
private theorem exists_404 :
    ∃ x w y : ℕ, 0 < y ∧ (404 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      404 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨1, 5, 27, by decide, Or.inl (by decide)⟩
private theorem exists_405 :
    ∃ x w y : ℕ, 0 < y ∧ (405 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      405 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨2, 8, 25, by decide, Or.inl (by decide)⟩
private theorem exists_406 :
    ∃ x w y : ℕ, 0 < y ∧ (406 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      406 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨0, 0, 28, by decide, Or.inl (by decide)⟩
private theorem exists_407 :
    ∃ x w y : ℕ, 0 < y ∧ (407 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      407 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨0, 1, 28, by decide, Or.inl (by decide)⟩
private theorem exists_408 :
    ∃ x w y : ℕ, 0 < y ∧ (408 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      408 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨1, 1, 28, by decide, Or.inl (by decide)⟩
private theorem exists_409 :
    ∃ x w y : ℕ, 0 < y ∧ (409 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      409 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨0, 16, 17, by decide, Or.inl (by decide)⟩
private theorem exists_410 :
    ∃ x w y : ℕ, 0 < y ∧ (410 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      410 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨0, 2, 28, by decide, Or.inl (by decide)⟩
private theorem exists_411 :
    ∃ x w y : ℕ, 0 < y ∧ (411 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      411 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨1, 2, 28, by decide, Or.inl (by decide)⟩
private theorem exists_412 :
    ∃ x w y : ℕ, 0 < y ∧ (412 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      412 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨2, 15, 18, by decide, Or.inl (by decide)⟩
private theorem exists_413 :
    ∃ x w y : ℕ, 0 < y ∧ (413 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      413 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨2, 11, 23, by decide, Or.inl (by decide)⟩
private theorem exists_414 :
    ∃ x w y : ℕ, 0 < y ∧ (414 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      414 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨0, 6, 27, by decide, Or.inl (by decide)⟩
private theorem exists_415 :
    ∃ x w y : ℕ, 0 < y ∧ (415 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      415 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨0, 3, 28, by decide, Or.inl (by decide)⟩
private theorem exists_416 :
    ∃ x w y : ℕ, 0 < y ∧ (416 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      416 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨0, 19, 10, by decide, Or.inl (by decide)⟩
private theorem exists_417 :
    ∃ x w y : ℕ, 0 < y ∧ (417 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      417 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨1, 19, 10, by decide, Or.inl (by decide)⟩
private theorem exists_418 :
    ∃ x w y : ℕ, 0 < y ∧ (418 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      418 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨2, 18, 12, by decide, Or.inl (by decide)⟩
private theorem exists_419 :
    ∃ x w y : ℕ, 0 < y ∧ (419 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      419 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨2, 5, 27, by decide, Or.inl (by decide)⟩
private theorem exists_420 :
    ∃ x w y : ℕ, 0 < y ∧ (420 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      420 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨0, 12, 23, by decide, Or.inl (by decide)⟩
private theorem exists_421 :
    ∃ x w y : ℕ, 0 < y ∧ (421 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      421 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨0, 11, 24, by decide, Or.inl (by decide)⟩
private theorem exists_422 :
    ∃ x w y : ℕ, 0 < y ∧ (422 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      422 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨0, 4, 28, by decide, Or.inl (by decide)⟩
private theorem exists_423 :
    ∃ x w y : ℕ, 0 < y ∧ (423 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      423 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨1, 4, 28, by decide, Or.inl (by decide)⟩
private theorem exists_424 :
    ∃ x w y : ℕ, 0 < y ∧ (424 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      424 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨0, 10, 25, by decide, Or.inr (by decide)⟩
private theorem exists_425 :
    ∃ x w y : ℕ, 0 < y ∧ (425 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      425 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨0, 10, 25, by decide, Or.inl (by decide)⟩
private theorem exists_426 :
    ∃ x w y : ℕ, 0 < y ∧ (426 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      426 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨1, 10, 25, by decide, Or.inl (by decide)⟩
private theorem exists_427 :
    ∃ x w y : ℕ, 0 < y ∧ (427 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      427 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨0, 7, 27, by decide, Or.inl (by decide)⟩
private theorem exists_428 :
    ∃ x w y : ℕ, 0 < y ∧ (428 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      428 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨0, 20, 7, by decide, Or.inl (by decide)⟩
private theorem exists_429 :
    ∃ x w y : ℕ, 0 < y ∧ (429 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      429 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨0, 18, 14, by decide, Or.inl (by decide)⟩
private theorem exists_430 :
    ∃ x w y : ℕ, 0 < y ∧ (430 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      430 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨1, 18, 14, by decide, Or.inl (by decide)⟩
private theorem exists_431 :
    ∃ x w y : ℕ, 0 < y ∧ (431 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      431 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨0, 5, 28, by decide, Or.inl (by decide)⟩
private theorem exists_432 :
    ∃ x w y : ℕ, 0 < y ∧ (432 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      432 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨0, 9, 26, by decide, Or.inl (by decide)⟩
private theorem exists_433 :
    ∃ x w y : ℕ, 0 < y ∧ (433 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      433 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨1, 9, 26, by decide, Or.inl (by decide)⟩
private theorem exists_434 :
    ∃ x w y : ℕ, 0 < y ∧ (434 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      434 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨3, 10, 22, by decide, Or.inl (by decide)⟩
private theorem exists_435 :
    ∃ x w y : ℕ, 0 < y ∧ (435 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      435 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨0, 0, 29, by decide, Or.inl (by decide)⟩
private theorem exists_436 :
    ∃ x w y : ℕ, 0 < y ∧ (436 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      436 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨0, 1, 29, by decide, Or.inl (by decide)⟩
private theorem exists_437 :
    ∃ x w y : ℕ, 0 < y ∧ (437 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      437 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨1, 1, 29, by decide, Or.inl (by decide)⟩
private theorem exists_438 :
    ∃ x w y : ℕ, 0 < y ∧ (438 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      438 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨2, 4, 28, by decide, Or.inl (by decide)⟩
private theorem exists_439 :
    ∃ x w y : ℕ, 0 < y ∧ (439 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      439 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨0, 2, 29, by decide, Or.inl (by decide)⟩
private theorem exists_440 :
    ∃ x w y : ℕ, 0 < y ∧ (440 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      440 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨1, 2, 29, by decide, Or.inl (by decide)⟩
private theorem exists_441 :
    ∃ x w y : ℕ, 0 < y ∧ (441 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      441 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨2, 10, 25, by decide, Or.inl (by decide)⟩
private theorem exists_442 :
    ∃ x w y : ℕ, 0 < y ∧ (442 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      442 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨0, 6, 28, by decide, Or.inl (by decide)⟩
private theorem exists_443 :
    ∃ x w y : ℕ, 0 < y ∧ (443 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      443 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨1, 6, 28, by decide, Or.inl (by decide)⟩
private theorem exists_444 :
    ∃ x w y : ℕ, 0 < y ∧ (444 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      444 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨0, 3, 29, by decide, Or.inl (by decide)⟩
private theorem exists_445 :
    ∃ x w y : ℕ, 0 < y ∧ (445 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      445 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨0, 13, 23, by decide, Or.inl (by decide)⟩
private theorem exists_446 :
    ∃ x w y : ℕ, 0 < y ∧ (446 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      446 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨0, 11, 25, by decide, Or.inl (by decide)⟩
private theorem exists_447 :
    ∃ x w y : ℕ, 0 < y ∧ (447 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      447 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨0, 21, 3, by decide, Or.inl (by decide)⟩
private theorem exists_448 :
    ∃ x w y : ℕ, 0 < y ∧ (448 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      448 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨1, 21, 3, by decide, Or.inl (by decide)⟩
private theorem exists_449 :
    ∃ x w y : ℕ, 0 < y ∧ (449 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      449 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨0, 14, 22, by decide, Or.inl (by decide)⟩
private theorem exists_450 :
    ∃ x w y : ℕ, 0 < y ∧ (450 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      450 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨1, 14, 22, by decide, Or.inl (by decide)⟩

private theorem exists_block_301_320 (n : ℕ) (hlo : 301 ≤ n) (hhi : n ≤ 320) (hpos : 0 < n) :
    ∃ x w y : ℕ, 0 < y ∧ (n = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ n + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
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
    ∃ x w y : ℕ, 0 < y ∧ (n = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ n + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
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
    ∃ x w y : ℕ, 0 < y ∧ (n = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ n + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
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
    ∃ x w y : ℕ, 0 < y ∧ (n = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ n + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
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
    ∃ x w y : ℕ, 0 < y ∧ (n = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ n + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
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
    ∃ x w y : ℕ, 0 < y ∧ (n = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ n + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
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
    ∃ x w y : ℕ, 0 < y ∧ (n = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ n + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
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
    ∃ x w y : ℕ, 0 < y ∧ (n = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ n + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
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
    ∃ x w y : ℕ, 0 < y ∧ (n = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ n + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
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
    ∃ x w y : ℕ, 0 < y ∧ (n = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      n + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2)

def H2 : Prop :=
  ∀ n : ℕ, 450 < n → 0 < n →
    ∃ x w y : ℕ, 0 < y ∧ (n = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      n + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2)

theorem H1_holds : H1 := by
  intro n hn hN hpos
  exact exists_of_range n hn hN hpos

theorem main : H1 → H2 → OMA.R_oeis_a262956_R1.H2 := by
  intro h1 h2 n hn hpos
  rcases Nat.lt_or_ge 450 n with h | h
  · exact h2 n h hpos
  · exact h1 n hn h hpos

end OMA.R_oeis_a262956_R1_H2_R1

