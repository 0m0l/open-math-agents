import OMAReductions.R_oeis_a131280_R1
import Mathlib

/-
  Every n with 300 < n ≤ 450 is an explicit sum of seven terms of the form
  k (2 k ^ 2 + 1) / 3. The leftover is the same claim for every n > 450.
-/

namespace OMA.R_oeis_a131280_R1_H2_R1

private theorem exists_301 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 301 := by
  refine ⟨(![0, 0, 1, 2, 3, 4, 7] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_302 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 302 := by
  refine ⟨(![0, 0, 4, 4, 4, 5, 5] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_303 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 303 := by
  refine ⟨(![0, 1, 4, 4, 4, 5, 5] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_304 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 304 := by
  refine ⟨(![0, 0, 0, 2, 2, 6, 6] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_305 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 305 := by
  refine ⟨(![0, 0, 1, 2, 2, 6, 6] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_306 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 306 := by
  refine ⟨(![0, 0, 2, 2, 3, 4, 7] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_307 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 307 := by
  refine ⟨(![0, 0, 3, 3, 3, 3, 7] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_308 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 308 := by
  refine ⟨(![0, 1, 3, 3, 3, 3, 7] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_309 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 309 := by
  refine ⟨(![1, 1, 3, 3, 3, 3, 7] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_310 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 310 := by
  refine ⟨(![0, 0, 2, 2, 2, 6, 6] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_311 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 311 := by
  refine ⟨(![0, 0, 0, 0, 3, 6, 6] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_312 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 312 := by
  refine ⟨(![0, 0, 0, 1, 3, 6, 6] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_313 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 313 := by
  refine ⟨(![0, 0, 0, 3, 3, 4, 7] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_314 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 314 := by
  refine ⟨(![0, 0, 1, 3, 3, 4, 7] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_315 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 315 := by
  refine ⟨(![0, 1, 1, 3, 3, 4, 7] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_316 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 316 := by
  refine ⟨(![0, 0, 0, 0, 0, 5, 7] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_317 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 317 := by
  refine ⟨(![0, 0, 0, 0, 1, 5, 7] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_318 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 318 := by
  refine ⟨(![0, 0, 0, 1, 1, 5, 7] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_319 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 319 := by
  refine ⟨(![0, 0, 0, 0, 4, 4, 7] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_320 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 320 := by
  refine ⟨(![0, 0, 0, 1, 4, 4, 7] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_321 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 321 := by
  refine ⟨(![0, 0, 1, 1, 4, 4, 7] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_322 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 322 := by
  refine ⟨(![0, 0, 0, 0, 2, 5, 7] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_323 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 323 := by
  refine ⟨(![0, 0, 0, 1, 2, 5, 7] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_324 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 324 := by
  refine ⟨(![0, 0, 1, 1, 2, 5, 7] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_325 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 325 := by
  refine ⟨(![0, 0, 0, 2, 4, 4, 7] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_326 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 326 := by
  refine ⟨(![0, 0, 1, 2, 4, 4, 7] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_327 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 327 := by
  refine ⟨(![0, 1, 1, 2, 4, 4, 7] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_328 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 328 := by
  refine ⟨(![0, 0, 0, 2, 2, 5, 7] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_329 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 329 := by
  refine ⟨(![0, 0, 1, 2, 2, 5, 7] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_330 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 330 := by
  refine ⟨(![0, 0, 0, 3, 3, 6, 6] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_331 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 331 := by
  refine ⟨(![0, 0, 1, 3, 3, 6, 6] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_332 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 332 := by
  refine ⟨(![0, 0, 3, 3, 3, 4, 7] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_333 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 333 := by
  refine ⟨(![0, 1, 3, 3, 3, 4, 7] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_334 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 334 := by
  refine ⟨(![0, 0, 2, 2, 2, 5, 7] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_335 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 335 := by
  refine ⟨(![0, 0, 0, 0, 3, 5, 7] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_336 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 336 := by
  refine ⟨(![0, 0, 0, 0, 4, 6, 6] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_337 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 337 := by
  refine ⟨(![0, 0, 0, 1, 4, 6, 6] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_338 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 338 := by
  refine ⟨(![0, 0, 0, 3, 4, 4, 7] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_339 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 339 := by
  refine ⟨(![0, 0, 1, 3, 4, 4, 7] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_340 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 340 := by
  refine ⟨(![0, 0, 0, 5, 5, 5, 5] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_341 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 341 := by
  refine ⟨(![0, 0, 0, 2, 3, 5, 7] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_342 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 342 := by
  refine ⟨(![0, 0, 0, 2, 4, 6, 6] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_343 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 343 := by
  refine ⟨(![0, 0, 1, 2, 4, 6, 6] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_344 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 344 := by
  refine ⟨(![0, 0, 0, 0, 0, 0, 8] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_345 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 345 := by
  refine ⟨(![0, 0, 0, 0, 0, 1, 8] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_346 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 346 := by
  refine ⟨(![0, 0, 0, 0, 1, 1, 8] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_347 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 347 := by
  refine ⟨(![0, 0, 0, 1, 1, 1, 8] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_348 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 348 := by
  refine ⟨(![0, 0, 1, 1, 1, 1, 8] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_349 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 349 := by
  refine ⟨(![0, 0, 3, 3, 3, 6, 6] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_350 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 350 := by
  refine ⟨(![0, 0, 0, 0, 0, 2, 8] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_351 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 351 := by
  refine ⟨(![0, 0, 0, 0, 1, 2, 8] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_352 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 352 := by
  refine ⟨(![0, 0, 0, 1, 1, 2, 8] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_353 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 353 := by
  refine ⟨(![0, 0, 1, 1, 1, 2, 8] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_354 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 354 := by
  refine ⟨(![0, 0, 0, 3, 3, 5, 7] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_355 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 355 := by
  refine ⟨(![0, 0, 0, 3, 4, 6, 6] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_356 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 356 := by
  refine ⟨(![0, 0, 0, 0, 2, 2, 8] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_357 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 357 := by
  refine ⟨(![0, 0, 0, 1, 2, 2, 8] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_358 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 358 := by
  refine ⟨(![0, 0, 1, 1, 2, 2, 8] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_359 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 359 := by
  refine ⟨(![0, 0, 3, 5, 5, 5, 5] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_360 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 360 := by
  refine ⟨(![0, 0, 0, 0, 4, 5, 7] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_361 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 361 := by
  refine ⟨(![0, 0, 0, 1, 4, 5, 7] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_362 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 362 := by
  refine ⟨(![0, 0, 0, 2, 2, 2, 8] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_363 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 363 := by
  refine ⟨(![0, 0, 0, 0, 0, 3, 8] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_364 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 364 := by
  refine ⟨(![0, 0, 0, 0, 1, 3, 8] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_365 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 365 := by
  refine ⟨(![0, 0, 0, 1, 1, 3, 8] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_366 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 366 := by
  refine ⟨(![0, 0, 0, 2, 4, 5, 7] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_367 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 367 := by
  refine ⟨(![0, 0, 1, 2, 4, 5, 7] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_368 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 368 := by
  refine ⟨(![0, 0, 2, 2, 2, 2, 8] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_369 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 369 := by
  refine ⟨(![0, 0, 0, 0, 2, 3, 8] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_370 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 370 := by
  refine ⟨(![0, 0, 0, 1, 2, 3, 8] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_371 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 371 := by
  refine ⟨(![0, 0, 1, 1, 2, 3, 8] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_372 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 372 := by
  refine ⟨(![0, 0, 2, 2, 4, 5, 7] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_373 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 373 := by
  refine ⟨(![0, 0, 3, 3, 3, 5, 7] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_374 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 374 := by
  refine ⟨(![0, 0, 3, 3, 4, 6, 6] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_375 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 375 := by
  refine ⟨(![0, 0, 0, 2, 2, 3, 8] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_376 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 376 := by
  refine ⟨(![0, 0, 1, 2, 2, 3, 8] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_377 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 377 := by
  refine ⟨(![0, 0, 0, 0, 0, 6, 7] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_378 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 378 := by
  refine ⟨(![0, 0, 0, 0, 1, 6, 7] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_379 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 379 := by
  refine ⟨(![0, 0, 0, 1, 1, 6, 7] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_380 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 380 := by
  refine ⟨(![0, 0, 0, 4, 4, 6, 6] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_381 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 381 := by
  refine ⟨(![0, 0, 1, 4, 4, 6, 6] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_382 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 382 := by
  refine ⟨(![0, 0, 0, 0, 3, 3, 8] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_383 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 383 := by
  refine ⟨(![0, 0, 0, 0, 2, 6, 7] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_384 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 384 := by
  refine ⟨(![0, 0, 0, 1, 2, 6, 7] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_385 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 385 := by
  refine ⟨(![0, 0, 1, 1, 2, 6, 7] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_386 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 386 := by
  refine ⟨(![0, 0, 2, 4, 4, 6, 6] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_387 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 387 := by
  refine ⟨(![0, 1, 2, 4, 4, 6, 6] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_388 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 388 := by
  refine ⟨(![0, 0, 0, 0, 0, 4, 8] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_389 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 389 := by
  refine ⟨(![0, 0, 0, 0, 1, 4, 8] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_390 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 390 := by
  refine ⟨(![0, 0, 0, 1, 1, 4, 8] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_391 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 391 := by
  refine ⟨(![0, 0, 1, 1, 1, 4, 8] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_392 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 392 := by
  refine ⟨(![0, 1, 1, 1, 1, 4, 8] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_393 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 393 := by
  refine ⟨(![0, 3, 3, 3, 4, 6, 6] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_394 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 394 := by
  refine ⟨(![0, 0, 0, 0, 2, 4, 8] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_395 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 395 := by
  refine ⟨(![0, 0, 0, 1, 2, 4, 8] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_396 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 396 := by
  refine ⟨(![0, 0, 0, 0, 3, 6, 7] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_397 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 397 := by
  refine ⟨(![0, 0, 0, 1, 3, 6, 7] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_398 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 398 := by
  refine ⟨(![0, 0, 1, 1, 3, 6, 7] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_399 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 399 := by
  refine ⟨(![0, 0, 3, 4, 4, 6, 6] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_400 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 400 := by
  refine ⟨(![0, 0, 0, 2, 2, 4, 8] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_401 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 401 := by
  refine ⟨(![0, 0, 0, 0, 5, 5, 7] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_402 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 402 := by
  refine ⟨(![0, 0, 0, 1, 5, 5, 7] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_403 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 403 := by
  refine ⟨(![0, 0, 1, 1, 5, 5, 7] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_404 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 404 := by
  refine ⟨(![0, 0, 0, 4, 4, 5, 7] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_405 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 405 := by
  refine ⟨(![0, 0, 1, 4, 4, 5, 7] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_406 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 406 := by
  refine ⟨(![0, 0, 2, 2, 2, 4, 8] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_407 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 407 := by
  refine ⟨(![0, 0, 0, 0, 3, 4, 8] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_408 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 408 := by
  refine ⟨(![0, 0, 0, 1, 3, 4, 8] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_409 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 409 := by
  refine ⟨(![0, 0, 1, 1, 3, 4, 8] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_410 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 410 := by
  refine ⟨(![0, 0, 2, 4, 4, 5, 7] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_411 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 411 := by
  refine ⟨(![0, 1, 2, 4, 4, 5, 7] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_412 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 412 := by
  refine ⟨(![0, 2, 2, 2, 2, 4, 8] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_413 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 413 := by
  refine ⟨(![0, 0, 0, 2, 3, 4, 8] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_414 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 414 := by
  refine ⟨(![0, 0, 1, 2, 3, 4, 8] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_415 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 415 := by
  refine ⟨(![0, 0, 0, 3, 3, 6, 7] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_416 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 416 := by
  refine ⟨(![0, 0, 1, 3, 3, 6, 7] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_417 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 417 := by
  refine ⟨(![0, 1, 1, 3, 3, 6, 7] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_418 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 418 := by
  refine ⟨(![0, 3, 3, 4, 4, 6, 6] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_419 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 419 := by
  refine ⟨(![0, 0, 2, 2, 3, 4, 8] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_420 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 420 := by
  refine ⟨(![0, 0, 0, 3, 5, 5, 7] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_421 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 421 := by
  refine ⟨(![0, 0, 0, 0, 4, 6, 7] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_422 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 422 := by
  refine ⟨(![0, 0, 0, 1, 4, 6, 7] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_423 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 423 := by
  refine ⟨(![0, 0, 1, 1, 4, 6, 7] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_424 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 424 := by
  refine ⟨(![0, 0, 4, 4, 4, 6, 6] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_425 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 425 := by
  refine ⟨(![0, 0, 5, 5, 5, 5, 5] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_426 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 426 := by
  refine ⟨(![0, 0, 0, 3, 3, 4, 8] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_427 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 427 := by
  refine ⟨(![0, 0, 0, 2, 4, 6, 7] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_428 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 428 := by
  refine ⟨(![0, 0, 1, 2, 4, 6, 7] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_429 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 429 := by
  refine ⟨(![0, 0, 0, 0, 0, 5, 8] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_430 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 430 := by
  refine ⟨(![0, 0, 0, 0, 1, 5, 8] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_431 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 431 := by
  refine ⟨(![0, 0, 0, 1, 1, 5, 8] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_432 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 432 := by
  refine ⟨(![0, 0, 0, 0, 4, 4, 8] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_433 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 433 := by
  refine ⟨(![0, 0, 0, 1, 4, 4, 8] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_434 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 434 := by
  refine ⟨(![0, 0, 1, 1, 4, 4, 8] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_435 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 435 := by
  refine ⟨(![0, 0, 0, 0, 2, 5, 8] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_436 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 436 := by
  refine ⟨(![0, 0, 0, 1, 2, 5, 8] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_437 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 437 := by
  refine ⟨(![0, 0, 1, 1, 2, 5, 8] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_438 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 438 := by
  refine ⟨(![0, 0, 0, 0, 6, 6, 6] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_439 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 439 := by
  refine ⟨(![0, 0, 0, 1, 6, 6, 6] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_440 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 440 := by
  refine ⟨(![0, 0, 0, 3, 4, 6, 7] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_441 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 441 := by
  refine ⟨(![0, 0, 0, 2, 2, 5, 8] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_442 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 442 := by
  refine ⟨(![0, 0, 1, 2, 2, 5, 8] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_443 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 443 := by
  refine ⟨(![0, 1, 1, 2, 2, 5, 8] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_444 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 444 := by
  refine ⟨(![0, 0, 0, 2, 6, 6, 6] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_445 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 445 := by
  refine ⟨(![0, 0, 0, 4, 5, 5, 7] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_446 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 446 := by
  refine ⟨(![0, 0, 1, 4, 5, 5, 7] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_447 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 447 := by
  refine ⟨(![0, 0, 2, 2, 2, 5, 8] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_448 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 448 := by
  refine ⟨(![0, 0, 0, 0, 3, 5, 8] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_449 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 449 := by
  refine ⟨(![0, 0, 0, 1, 3, 5, 8] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num
private theorem exists_450 :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = 450 := by
  refine ⟨(![0, 0, 1, 1, 3, 5, 8] : Fin 7 → ℕ), ?_⟩
  simp [Fin.sum_univ_seven]
  try norm_num

private theorem exists_block_301_320 (n : ℕ) (hlo : 301 ≤ n) (hhi : n ≤ 320) :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = n := by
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
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = n := by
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
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = n := by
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
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = n := by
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
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = n := by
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
private theorem exists_block_401_420 (n : ℕ) (hlo : 401 ≤ n) (hhi : n ≤ 420) :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = n := by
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
private theorem exists_block_421_440 (n : ℕ) (hlo : 421 ≤ n) (hhi : n ≤ 440) :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = n := by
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
private theorem exists_block_441_450 (n : ℕ) (hlo : 441 ≤ n) (hhi : n ≤ 450) :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = n := by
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

private theorem exists_of_range (n : ℕ) (hn : 300 < n) (hN : n ≤ 450) :
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = n := by
  have hlo : 301 ≤ n := Nat.succ_le_of_lt hn
  have hhi : n ≤ 450 := hN
  rcases Nat.lt_or_ge n 321 with hcut321 | hcut321
  · exact exists_block_301_320 n hlo (Nat.lt_succ_iff.mp hcut321)
  rcases Nat.lt_or_ge n 341 with hcut341 | hcut341
  · exact exists_block_321_340 n hcut321 (Nat.lt_succ_iff.mp hcut341)
  rcases Nat.lt_or_ge n 361 with hcut361 | hcut361
  · exact exists_block_341_360 n hcut341 (Nat.lt_succ_iff.mp hcut361)
  rcases Nat.lt_or_ge n 381 with hcut381 | hcut381
  · exact exists_block_361_380 n hcut361 (Nat.lt_succ_iff.mp hcut381)
  rcases Nat.lt_or_ge n 401 with hcut401 | hcut401
  · exact exists_block_381_400 n hcut381 (Nat.lt_succ_iff.mp hcut401)
  rcases Nat.lt_or_ge n 421 with hcut421 | hcut421
  · exact exists_block_401_420 n hcut401 (Nat.lt_succ_iff.mp hcut421)
  rcases Nat.lt_or_ge n 441 with hcut441 | hcut441
  · exact exists_block_421_440 n hcut421 (Nat.lt_succ_iff.mp hcut441)
  exact exists_block_441_450 n hcut441 hhi

def H1 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 450 →
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = n

def H2 : Prop :=
  ∀ n : ℕ, 450 < n →
    ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = n

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a131280_R1.H2 := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 450 n with h | h
  · exact h2 n h
  · exact h1 n hn h

end OMA.R_oeis_a131280_R1_H2_R1
